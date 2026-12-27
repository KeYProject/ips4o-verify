# Hand-over: unified source, javaSemantics + JavaCard:off re-verification

Date: 2026-12-26 (updated after merging `unify-src-jcoff` into `unify-src` at 36ece23)

## Branches

| branch | what | trust |
|---|---|---|
| `unify-src` | verified state. Every commit was full-replayed in a clean worktree with no regressions. Since 36ece23 all load files and proof headers use `JavaCard:off` | PR #4 (draft) |
| `unify-src-jcoff` | the branch the `JavaCard:off` switch was done on; identical to `unify-src` at 36ece23 | merged |
| `unify-src-wip` | old `unify-src` (86d3745, `JavaCard:on`) + the Permute work (`values.length <= Buffers.MAX_LEN` along Sorter → Partition → Permute). Partition::partition and Sorter::partition not re-proved for it | **not** merged; rebase onto `unify-src` and redo under `JavaCard:off` |
| `unify-src-next` (PR #6) | OpenCode session's consolidation, built on `JavaCard:on`. See `HANDOVER-OPENCODE.md` (untracked in the main checkout) | its proofs don't count; re-apply on top of `unify-src` and re-prove under `JavaCard:off` |

Status table (per contract, regenerated from a full replay): wiki page
[Contract-Status](https://github.com/KeYProject/ips4o-verify/wiki/Contract-Status).
Summary and spec changes: PR #4 description and `docs/unification-report.md` §6.

## Goal / acceptance

The project counts as proven iff every contract generated from `src/main/java/de/wiesler/` has a closed
KeY proof under `intRules:javaSemantics` **and `JavaCard:off`** (constructors also `finalFields:onHeap`).
Proofs under IgnoringOF/CheckingOF, legacy compat taclets, or `JavaCard:on` do not count.

Why `JavaCard:off` (user confirmed 2026-12-26): `JavaCard:on` enables taclet `arrayLengthIsAShort`
(every array length <= 32767). That contradicts the Buffers invariant `buffer.length == 256 * 512 == 131072`,
so every proof that assumes a valid `Buffers` closes vacuously, and all other results only cover short arrays.
It hid real spec bugs: `Buffers::push`'s block contract lost `value`; `Classifier.countElement`'s
`ensures \result >= 0` is false under int wrap (2^31-1 equal elements give -2). `main` has the same problem.

User rules (from the session):
- (0) Only prove what `main` proved (`tools/proof-hints/TODO.md` = in-scope open list). New helper lemmas are fine.
- (1) No-overflow preconditions (`(\bigint)` bounds, `values.length <= Buffers.MAX_LEN`) are allowed and preferred over hassle.
- (2) Mine `main`'s user interactions: `tools/proof-hints/<tree>/<proof>.txt`.
- No `assume`, no `_free`. The executable Java must stay identical (ghost/JML only; check with `javap`).
- One project axiom is approved: `intSelectInInt` (int heap reads are in int range), inline in all four load files.
  The user confirmed it ("a missing gap in KeY") although their AGENT-KEY guide forbids user taclets.
- **Every deviation from the soundness rules must be listed in the PR #4 description** (section
  "Deviations from the soundness rules"): add or remove an item whenever a deviation changes.
- Don't ask for confirmation; spawn parallel agents; commit/push only verified work.

## How to verify and commit (the procedure that has worked)

1. `git worktree add --detach <scratch>/wtNN origin/unify-src`, apply the agent's diff or copy its files.
   `\javaSource` must be RELATIVE: `../../java` in `src/main/key/<Class>/`, `../java` directly in `src/main/key/`,
   `../../../java` in `key-overflow/{functional,overflow}/<Class>/`; constructor proofs use `java-constr[-overflow]`.
   KeY drivers that save proofs write ABSOLUTE paths: fix them (`relsrc.py` in the scratchpad did this).
2. `JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 ./gradlew compileJava`, `make unpack-proofs` (only needed for `key-cli replay`), then create the
   `java-constr` and `java-constr-overflow` copies (`cp -r src/main/java ...` plus a `sed` removing `no_state` from
   `bucketStart`/`bucketSize`).
3. Full replay, parallel (128 cores / 1 TB, `-P24..32`):
   `java -Djava.io.tmpdir=<scratch>/jtmp -Dkey.contractOrder=$PWD/contract-order.txt -jar tools/key-cli-3.1.0-dev.jar replay <proof>`.
4. Compare against the previous full-replay log (nothing that closed before may fail). Commit and push only then.
   Proof-only changes: replaying the changed files is enough.
5. Wiki table: generator `gen_wiki3.py` (scratchpad; counts only `javaSemantics` + `JavaCard:off` headers). Clone the wiki with
   `git -c credential.helper= -c "credential.helper=!$GH auth git-credential" clone https://github.com/KeYProject/ips4o-verify.wiki.git`,
   `GH=/home/local/weigl/gh_2.107.0_linux_386/bin/gh`.

## KeY facts learned (important)

- **Query in a postcondition makes KeY expand the body.** Fix: contract.0 = behaviour; an `also` contract.1 =
  `ensures \result == this.m(x)`, proved separately; prove callers with `QUERYAXIOM_OFF` (saved in the proof header).
- **Contract order.** `contract-order.txt` groups are blank-line separated; a proof may only use contracts from earlier groups.
  Replay does **not** enforce the order, proving does.
- **`$inv` naming.** Invariant accessible clauses are named `java.lang.Object::$inv()`.
- **Under JavaCard:off, auto misses definitions.** Most repairs were explicit `Definition_axiom_for_*` /
  `Contract_axiom_for_*` applications (proofs run with CLASS_AXIOM_OFF), `X/4294967296 = v` cuts (Drv12 DIVFIX),
  inRangeInt cuts, bsum bounds (`bsum_upper_bound` with explicit `j` + the Buffers invariant), fresh-array aliasing
  via `!elementOf((X,$created), freshLocs(heap))`, block-alignment lemmas `Buffers.isBlockAlignedSub/Add`.
- **KeY bug:** `Contract_axiom_for_isSortedSliceTransitive` can throw IndexOutOfBoundsException (stale origin label);
  workaround `eqSymm` twice (Drv12 FIXCA). Hits `Sorter::insertion_sort`.
- **Script commands.** `dependency on=... heap=...` needs `heap=` and silently does nothing if not applicable.
  The parser rejects `addJint`, Skolem heap constants, some model-method terms in `on=` (use `occ=`).
- **Arithmetic.** KeY has no `binaryAnd` theory: the `ensures_free` of `Buffers.blockAligned` and `Constants.log2` can't be proved.
- **Large proofs.** Large proofs are stored as `.proof.gz`. KeY and the `make check` checker (key-citool) read `.gz` directly; only `key-cli replay` can't, so `make unpack-proofs` unpacks them for it.
  When changing proof headers, change the `.gz` too (the `JavaCard:off` sed missed them).
- **Drivers.** `tools/proof-scripts/driver/Drv7` (fresh proof, auto rounds), `Drv8` (load saved/partial proof, SCRIPT, AUTO, dump, save),
  `Drv12` (Drv8 + PRUNE, HIDES, DIVFIX, FIXCA, STRATR ...). See `tools/proof-scripts/README.md`.

## Status at 36ece23

Full replay: 332 of 423 proof files close (89 fail replay, 2 fail to load). Per contract (wiki):
162 of the 188 non-block contracts of `main`'s `contracts/all.txt` close under javaSemantics + JavaCard:off;
2 close only under JavaCard:on (the two `.gz` proofs below); 24 open.

## Open work, suggested order

1. **`.gz` proofs still `JavaCard:on`:** `SampleParameters` constructor (auto repair was started) and `Sorter::partition`.
2. **Classifier:** `calculate_bucket_starts`, `classify_locally` (must establish `countElement`'s new `\bigint` precondition),
   `classify_locally_batched`, `from_sorted_samples`, `isClassifiedUntil` accessible clause, `finish_batch` (15 goals; never install a JavaCard:on proof of it).
3. **Sorter/Partition:** `allBucketsPartitionedLemma`, `sample`, `sample_sort`, `sample_sort_recurse_on`, both `Partition::partition`, `Sorter::partition`, `insertion_sort`.
4. **Cleanup::cleanup:** old proof was vacuous; `main` needed ~412 interactions. WIP (pinning asserts + `postDistributeLemma` ghost lemma, partial proofs) in `tools/proof-scripts/cleanup/`, see its README.
5. **Permute** (`swap_block`, `place_block`, `permute`) with the `values.length <= MAX_LEN` chain from `unify-src-wip`.
6. **BucketPointers:** constructor; the `writtenElementsOfBucket*` and `elementsToReadOfBucketBlockClassified`
   accessible clauses are false without `0 <= begin && (\bigint) begin + bucketStart(num_buckets) <= MAX_INT`.
7. `Functions.copy_unique` (contract false under int wrap; needs `\bigint` preconditions like `copy_nonoverlapping`).
8. Re-apply PR #6 (`unify-src-next`) on top and re-prove its changed proofs under `JavaCard:off`.

Unproved dependency to keep in mind: the `Tree::classify` accessible clause (out of scope; `main` never proved it).

## Scratch locations (may be wiped on reboot)

`/home/tmp/claude-5720/s/220923667373/scratchpad`: `rp.sh` (replay helper), `fix.sh` (Drv8 load + auto + replay + install),
`relsrc.py`, `gen_wiki3.py`, `wt42_replay.log` (full replay of 36ece23), agents' worktrees `wjK` (Classifier),
`wjQ` (Sorter/Partition), `wjU` (Cleanup), branch worktree `wtJ2`.
