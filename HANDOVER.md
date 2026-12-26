# Hand-over: unified source, javaSemantics re-verification

Date: 2026-12-24 (for continuation after the token reset on Sat 2026-12-26)

## Branches

| branch | what | trust |
|---|---|---|
| `unify-src` | verified state: every commit was full-replayed in a clean worktree with no regressions | PR #4 (draft) |
| `unify-src-wip` | `unify-src` + the Permute work: `values.length <= Buffers.MAX_LEN` added along the Sorter → Partition → Permute chain. Partition::partition and Sorter::partition are NOT yet re-proved for it (they fail replay there) | **not** merged; finish the re-proofs, full-replay, then merge |

## Current state (2026-12-26, `unify-src-next` @ `571937b`, PR #6)

- All proofs were consolidated into the single `src/main/key` tree (commit
  `daca81e`); `src/main/key-overflow/{functional,overflow}` was removed and
  `src/main/key-overflow` retains only `project.key` / `project-constr.key`.
  The unique closed overflow proofs were moved into `src/main/key`, duplicate
  bracket-name proofs were removed/renamed, and the five
  `java.lang.Object::\$inv()` proofs were renamed to the canonical filename
  (`java.lang.Object___inv()). ...`) so `CheckerKt` finds them.
- Saved-proof replay of the 344 proof files in `src/main/key` is 344/344
  `REPLAY closed 0`. The remaining genuinely open non-ignored obligations are
  `Permute::permute`, `Permute::swap_block`, and the `BucketPointers`
  constructor.
- Proof interaction tooling: `ProofReplayDump` was migrated to KeY PR #4038
  (`weigl/key-cli`, commits `97c7b0290a` and `e89317d2e6`) with formats
  `--format script|json`, `--steps all|interactive`, and `--output FILE`
  (stdout by default). The script format emits executable KeY proof-script
  `rule`/`cut` commands with formula/term matchers and term instantiations;
  `--steps interactive` emits only `userinteraction` nodes as a fragment.
- **Newer ruleset caveat:** the replay 344/344 figure is NOT a fresh-proof
  gate. The updated `AGENT-KEY` ruleset requires fresh proof closure decided
  by `key-cli`/`key-citool`, no user-defined taclets/axioms in load files, and
  no `ensures_free`/`requires_free`. Currently all four load files still
  contain the pre-existing `intSelectInInt` axiom and `Buffers.blockAligned`,
  `Constants.log2`, and `Tree::classify_all` still use `ensures_free`; the
  Makefile `check` target uses replay. Removing these and adding the
  fresh-proof gate (canonical obligation list, per-row settings/status/time/
  open-goal count, saved closed/partial `.proof.gz`, stats, own
  `-Djava.io.tmpdir`, `-XX:-UsePerfData`, per-row heap, parallel prover) is
  the next work item before claiming closure under the updated ruleset.

Status table (per contract, regenerated from a full replay): wiki page
[Contract-Status](https://github.com/KeYProject/ips4o-verify/wiki/Contract-Status).
Summary and spec changes: PR #4 description and `docs/unification-report.md` §6.

## Goal / acceptance

The project counts as proven iff every contract generated from `src/main/java/de/wiesler/` has a closed
KeY proof under `intRules:intRules:javaSemantics` (constructors also `finalFields:onHeap`). Proofs under
IgnoringOF/CheckingOF or legacy compat taclets do not count.

User rules (from the session):
- (0) Only prove what `main` proved (`tools/proof-hints/TODO.md` = in-scope open list). New helper lemmas are fine.
- (1) No-overflow preconditions (`(\bigint)` bounds, `values.length <= Buffers.MAX_LEN`) are allowed. They are preferred over hassle.
- (2) Mine `main`'s user interactions: `tools/proof-hints/<tree>/<proof>.txt` (cuts, instantiations, contract applications in branch order).
- No `assume`, no `_free`. The executable Java must stay identical (ghost/JML only; check with `javap` when adding helper methods).
- One project axiom is approved: `intSelectInInt` (int heap reads are in int range), inline in all four load files.
  **Superseded (2026-12-26)** by the updated `AGENT-KEY` ruleset: no user-defined taclets/axioms in load files, no
  JML `assume`, no `ensures_free`/`requires_free`, and closure must be decided by fresh proof runs. The existing
  `intSelectInInt` axiom and `ensures_free` clauses are still present and must be removed as follow-up work.
- Don't ask for confirmation; spawn parallel agents; commit/push only verified work.

## How to verify and commit (the procedure that has worked)

1. `git worktree add --detach <scratch>/wtNN HEAD`, apply the agent's diff, and copy its proof files (fix `\javaSource`:
   `../../java` in `src/main/key/<Class>/`, `../java` for files directly in `src/main/key/`; constructor
   proofs use `java-constr[-overflow]`). All proofs live in the single `src/main/key` proof tree.
2. `JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 ./gradlew compileJava`, `make unpack-proofs`, then create the
   `java-constr` and `java-constr-overflow` copies (Makefile recipe: `cp -r src/main/java ...` plus a `sed` that removes `no_state` from
   `bucketStart`/`bucketSize`).
3. Full replay, parallel (128 cores, use `-P24..32`):
   `java -Djava.io.tmpdir=<scratch>/jtmp -Dkey.contractOrder=$PWD/contract-order.txt -jar tools/key-cli-3.1.0-dev.jar replay <proof>`.
   Pass `-Djava.io.tmpdir`, because the `/tmp` quota caused failures.
4. Compare the replay against the previous replay log (nothing that closed before may fail). Commit and push only then.
5. Regenerate the wiki table with the generator script (`gen_wiki2.py`, kept in the scratchpad), clone the wiki with
   `git -c credential.helper= -c "credential.helper=!$GH auth git-credential" clone https://github.com/KeYProject/ips4o-verify.wiki.git`.
   `GH=/home/local/weigl/gh_2.107.0_linux_386/bin/gh`.

## KeY facts learned (important)

- **Query in a postcondition makes KeY expand the body.** A contract whose postcondition contains `this.m(x)` (the method's own query) fires `Query_axiom` and expands the body instead of using the contract.
  Fix (used for `Tree::classify` and `Classifier::classify`): contract.0 = behaviour; an `also` contract.1 = `ensures \result == this.m(x)`,
  proved separately; then prove callers with `QUERYAXIOM_OFF` (the setting is saved in the proof header, and replay accepts it).
- **Contract order.** `contract-order.txt` groups are blank-line separated; a proof may only use contracts from earlier groups.
  Same-group helpers are inlined/forbidden. Replay does **not** enforce the order, proving does.
- **`$inv` naming.** The invariant accessible clauses are named `java.lang.Object::$inv()`, not `<inv>`. Both are now listed.
- **Script commands.** `dependency on="..." heap="..."` needs `heap=`, and it silently does nothing if the rule is not applicable.
  The script parser rejects `addJint` and Skolem heap constants in `on=`. `auto steps=N` is a global cap, so use per-goal budgets.
  The agents' drivers handle this: `tools/proof-scripts/sorter/partition/P.java` (HIDE/KEEP, AUTOSUB, RULEIN), `tools/proof-scripts/classifier/Repl3.java`, `tools/proof-scripts/bucketpointers/*.py`.
- **Arithmetic.** `1 << lb` on heap fields leaves `lb % 32` terms; pass `lb` as a parameter and use `\dl_pow`. KeY has no `binaryAnd` theory,
  so `Buffers.blockAligned`'s `ensures_free` can't be proved (only its int range, `BucketPointers.blockAlignedInRange`).
- **Large proofs.** Proofs over 100 MB are stored as `.proof.gz` (`Sorter::partition`, `SampleParameters` constructor). `make unpack-proofs` restores them. `key-cli` can't read `.gz`.

## Open work (in scope), suggested order

1. **Permute** (`swap_block`, `place_block`, `permute`). It needs `requires values.length <= Buffers.MAX_LEN` along the chain
   `Sorter.sort(values,begin,end,storage)` → `sample_sort` → `sample_sort_recurse_on` → `Sorter.partition` → `Partition.partition` → Permute
   (on `unify-src-wip`, partly re-proved; `Sorter::partition` must be re-proved with `tools/proof-scripts/sorter/partition/partition.cmds`).
   `disjointBucketsAreaLemma` requires `0 <= begin && (\bigint) begin + bucketStart(num_buckets) <= MAX_INT`; that follows from it.
   `main` needed 740 interactions for `swap_block`. Go goal by goal: name the lemma contracts and dependency contracts explicitly, and cap auto per goal.
2. **Tree::build** (on `unify-src-wip`: helpers `powSum`, `shiftEq`, `buildLevel`, `buildIdx`, `powCases`, `linCase1..128`, `linDispatch`, `buildInner`).
   The last state: auto does not converge on the inner loop (4 goals). Then the **Tree constructor** (java-constr, `project-constr.key`).
3. **Classifier:** `from_sorted_samples`, `finish_batch` (227 interactions on `main`; split it with ghost helpers as in `classify_all`), the constructor,
   and the legacy-rule lemma proofs `classOfClassifiedBlockFromFirst`, `countClassOfSliceEqLemma`, `isClassOfSliceCopy`, `isClassifiedBlocksRangeSplit`, `allElementsCounted` (accessible clause).
4. **BucketPointers:** `elementsToReadCountClassEq` and the SplitBucket lemmas (partly on `unify-src-wip`), `bucketStart`/`bucketSize` (java-constr), `initialReadAreas*` (induction), the constructor, and several accessible clauses.
5. **Accessible clauses** in Sorter (6), Buffers (`isClassifiedWith`), Cleanup (`cleanedUpSlice`). Also `Buffers.push`, `Functions.copy_unique`, `Functions.copy_nonoverlapping`.
6. **Remaining `ensures_free`:** `Tree::classify_all` (link via `classify` contract.1), `Constants.log2`, and `Buffers.blockAligned` (unprovable here, see above).

Unproved dependency to keep in mind: the `Tree::classify` accessible clause (out of scope; `main` never proved it) is used by the Classifier proofs.

## Scratch locations (may be wiped on reboot)

`/home/tmp/claude-5720/s/220923667373/scratchpad`: `rp.sh` (replay helper), `*_replay.log` (latest: `sub_replay.log` = `unify-src` 657d97e, `wip_replay.log` = the WIP branch),
`gen_wiki2.py`, and the agents' old worktrees `wt`, `wtSP`, `wtBP2`, `wtCL2` (all of their content is now on `unify-src-wip`).

## SOUNDNESS ISSUE found 2026-12-26: `JavaCard:on` (read this first)

- The load files and every proof use the choice `JavaCard:on` (as on `main`). It enables the
  KeY taclet `arrayLengthIsAShort` (every array length <= 32767).
- The Buffers invariant states `buffer.length == BUFFER_SIZE * MAX_BUCKETS == 131072`, so any
  sequent containing the expanded Buffers invariant is contradictory: such proofs may be vacuous.
  The Classifier agent's `finish_batch` proof closed 25 branches by that contradiction and was
  NOT installed.
- Experiment (all proofs replayed at 1f5df1a with `JavaCard:off` in load files and headers):
  315 -> 191 closed; 124 proofs no longer replay (list: rerun the experiment, recipe below).
  Replay failure only means the proof applied the rule, not that it depends on the contradiction.
- Recommended: switch the project to `JavaCard:off` and re-prove the 124 (try
  `tools/proof-scripts/driver/Drv8.java`: load the old proof as far as it replays, then auto).
  Recipe: fresh worktree; `sed -i 's/"JavaCard" : "JavaCard:on"/"JavaCard" : "JavaCard:off"/'`
  on all `*.proof`; `sed -i 's/JavaCard-JavaCard\\\\:on/JavaCard-JavaCard\\\\:off/'` on all
  `project*.key`; full replay.

## Status at 7efce2c (end of 2026-12-26 session)
- Committed since 86d3745: f2b5959 (9 accessible/Buffers), 7c2d91c (copy_nonoverlapping),
  1f5df1a (Tree::build, classify_all ensures_free -> ensures), 6784446 (9 Classifier),
  7efce2c (8 BucketPointers). Full replay (JavaCard:on): 324/421 at 6784446, plus 8 at 7efce2c.
- Open: finish_batch (15 goals under JavaCard:off), BucketPointers constructor, the two
  writtenElementsOfBucket* and elementsToReadOfBucketBlockClassified accessible clauses (false
  without a `0 <= begin && begin + bucketStart(num_buckets) <= MAX_INT` precondition),
  copy_unique (patch in old scratchpad, may be gone), Permute chain (branch unify-src-wip; the
  Permute agent was stopped mid-work, its worktree was scratchpad/wtP, unreviewed).
