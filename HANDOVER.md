# Hand-over: unified source, javaSemantics + JavaCard:off re-verification

Date: 2026-12-27. All agents are stopped and all their results are merged; nothing is running.

## Where things stand

**181 of the 188 contracts that need a proof are closed. 5 are open in scope, 2 are out of scope.** The project is NOT fully
proven yet. Last full replay: 362 of 430 proof files close, no regressions. (The 179 quoted before was too low: the
table generator mis-encoded file names containing `\seq`. `tools/replay/gen_wiki.py` is fixed.)

| place | content |
|---|---|
| `unify-src` / [PR #4](https://github.com/KeYProject/ips4o-verify/pull/4) (draft) | everything, including all partial proofs |
| [wiki: Contract-Status](https://github.com/KeYProject/ips4o-verify/wiki/Contract-Status) | status per contract, from the last full replay |
| `unify-src-next` / PR #6 | OpenCode session's work, built on `JavaCard:on`: its proofs don't count. Re-apply on top of `unify-src` and re-prove |
| `unify-src-jcoff`, `unify-src-wip` | superseded; `-wip` is not merged, its Permute precondition chain was redone on `unify-src` |

## Open work: 5 contracts

| contract | open goals | continue from | next step |
|---|---:|---|---|
| `Cleanup::cleanup` | 25 of 82 | `tools/proof-scripts/cleanup/` (README, `v2/cleanup-partial-25open.proof.gz`) | the goals after `distribute`, then the sort block |
| `Permute::swap_block` | 35 of 62 | `tools/proof-scripts/permute/swap_block/` (README, 35-open partial) | `solr.arsolve` on the ~11 arithmetic goals; then a ghost lemma "moving one block updates the counts" |
| `Permute::permute` | 24 of 38, **partial is stale** | `tools/proof-scripts/permute/permute-partial-24open.proof.gz` | it no longer loads since `countBucketElementsEverywhere` returns `\bigint` (a108840): port it with `DiffReplay` first |
| `Sorter::sample_sort` | 35 | `tools/proof-scripts/sorter/partial/` (README, 35-open partial) | run the recipe that closed `sample` (in the README); it was started, not finished |
| `Sorter::partition` | 31 | same folder, 31-open partial | 3 of the 31 are whole block proofs (297 goals were pruned back into them): use `main`'s hints, plain auto case-splits on `classOf` |

`swap_block`, `permute` and `cleanup` are used by `Partition::partition` and `place_block`, which are closed relative to
their contracts. The contracts of `swap_block` and `cleanup` have already turned out false under int wrap once (fixed
since), so a further spec fix could still reopen a closed caller.

Everything can be worked on in parallel: one agent and one git worktree per contract. `main`'s manual steps for each are in
`tools/proof-hints/<tree>/<proof>.txt`.

Smaller items:
- 68 proof files don't replay. 62 of them are stale duplicates: the same contract closes from the other tree
  (6 of these sit in `src/main/key`, 56 in `key-overflow`). `make check` fails on them. Delete them or replace them by the
  closing twin. The other 6: 4 old proofs of open contracts, plus stale `treeSearchInvariantLemma` and Buffers
  constructor files in `key-overflow/functional` (check these two against `src/main/key` first).
- The `ensures_free` clauses of `Buffers.blockAligned` and `Constants.log2` stay assumed (KeY has no `binaryAnd` theory).
- Out of scope: the `Tree::classify` accessible clause (`main` has no proof either, but Classifier proofs use it!) and
  `Tree::build(int,[I,int,int)` (no longer exists; its replacement `Tree::build([I)` is proved).

## Goal / acceptance

The project counts as proven iff every contract generated from `src/main/java/de/wiesler/` has a closed
KeY proof under `intRules:javaSemantics` **and `JavaCard:off`** (constructors also `finalFields:onHeap`).
Proofs under IgnoringOF/CheckingOF, legacy compat taclets, or `JavaCard:on` do not count.

Why `JavaCard:off`: `JavaCard:on` (used on `main`) enables `arrayLengthIsAShort` (every array length <= 32767). That
contradicts the Buffers invariant `buffer.length == 131072`, so every proof that assumes a valid `Buffers` closes vacuously.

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

## How to verify and commit

1. `git worktree add --detach <dir> origin/unify-src`, apply the change there. `\javaSource` must be RELATIVE
   (`tools/replay/relsrc.py <worktree>` fixes absolute paths; KeY drivers write absolute ones).
2. Compile (`JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 ./gradlew compileJava`) and check that `javap -c -p` is unchanged.
3. Proof-only change: `tools/replay/replay.sh <proof>` on the changed proofs must print `REPLAY closed 0`.
   JML or `contract-order.txt` change: `tools/replay/replay-all.sh <log> 32` (the machine easily takes 32 parallel proofs),
   then `tools/replay/compare.py <old log> <new log>`. There must be no regressions. Last log: `tools/replay/last-full-replay.txt`.
4. Commit, push, and then **always update all three**: the wiki table (`tools/replay/gen_wiki.py <log> <out.md>`), the PR #4
   description (counts, spec changes, "Deviations from the soundness rules", "Still open"), and this file.
   Wiki: `git -c credential.helper= -c "credential.helper=!$GH auth git-credential" clone https://github.com/KeYProject/ips4o-verify.wiki.git`
   with `GH=/home/local/weigl/gh_2.107.0_linux_386/bin/gh`.

`key-cli replay` can't read `.proof.gz` (`make unpack-proofs`, done by `replay-all.sh`). `make check` can.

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
  When changing proof headers, change the `.gz` too. Store proofs over ~50 MB as `.proof.gz` and list the unpacked name in `.gitignore`.
- **Drivers.** `tools/proof-scripts/driver/Drv7` (fresh proof, auto rounds), `Drv8` (load saved/partial proof, SCRIPT, AUTO, dump, save),
  `Drv12` (Drv8 + PRUNE, HIDES, DIVFIX, FIXCA, STRATR ...), `Drv13` (plan-driven, the current one),
  `DiffReplay` (ports an old proof to a changed spec by formula text; `SPLITAND=1 NOLAB=1 FUZZY=0.9`). See `tools/proof-scripts/README.md`.
- **KeY bug:** `div_axiom` on a division that already has a `= quotient_N` equation throws IndexOutOfBounds and ruins the
  proof. Step the strategy and skip those applications (`safeauto` in `tools/proof-scripts/cleanup/lib.py`).
- **Nested block contracts:** KeY 3.1 does not apply a block contract inside the validity branch of another one; the inner
  block is executed inline and duplicated. Replace the outer one by an `assert` (done in `Cleanup::cleanup`).
- **Strategy settings:** `STRAT` changes don't reach existing goals; set them in the load file or proof header before loading.
- **Small goals that loop:** `arrayLengthIsAnInt` / `arrayLengthNotNegative` loop once other formulas are hidden; remove them.
- **Always hide before arithmetic cuts** (DIVFIX/MODFIX); on full sequents they run for 30+ minutes or fail.
- Ideas for better tooling: `docs/key-cli-requirements.md`.

