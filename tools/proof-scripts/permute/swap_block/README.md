# Permute::swap_block (WIP)

Spec: `countBucketElementsEverywhere` returns `\bigint` (patch `countBucketElementsEverywhere-bigint.patch`,
already applied on `unify-src`).

Partial proof: `swap_block-partial-35open-bigint.proof.gz` (35 open goals; `\javaSource` is relative to this
folder). It supersedes the 44-open proof. Load it with Repl5 (`Repl5-forms.java`, adds `FORMS`), driven by
`go.py`/`go2.py` + `lib2.py` (paths in the scripts point at a scratch dir and need adapting).

## What closed the 9 goals since the 44-open proof

- 8 goals (Pre classify, exceptional post of classify, and the `$inv`/`lastReadOf`/`nextWriteOf` frame asserts after
  `copy_nonoverlapping`): `w6.py`. For each leaf (`simp-upd` + `andRight` split): auto 8000; else auto 20000 with
  `DEP_OPTIONS_KEY=DEP_ON`; else `gsolve` (dependency contracts at query terms). Merged with `merge.py`.
- Goal "Normal Execution (increment != null) / Validity" (assert after `increment_write`: `isBlockAligned(position)`,
  `begin <= write <= end`): `solr.py` recipe. Use the `Contract_axiom_for_nextWriteOf` at the loop heap and at
  `heapAfter_increment_write`, plus `Contract_axiom_for_blockAligned`. Then `expand_subJint` and `mfix2` (moduloIntFixpointInline,
  then prove the inRangeInt side by arithmetic) for every `moduloInt`, then auto. Key fact: `blockAligned(v) - v < 256`, so
  `position + 256 <= bucketStart(num) = blockAligned(end - begin)` gives `write < end`.

## Open (35)

Leaf targets after `simp-upd` + split + auto + DEP_ON + gsolve are listed per goal in the worker logs (format of `w6.py`):
- Range and arithmetic asserts after `increment_write` (11 leaves: bucketStart/nextWriteOf/lastReadOf bounds, addJint == +):
  `solr.arsolve` should close these. It closed `0 <= bucketStart(target_bucket)` and was stopped while running on the rest.
- `isBlockAlignedSub`/`isBlockAligned(lastRead - nextWrite)`, `elementsTo*SplitBucket` lemma asserts (occupied branch).
- `disjointBucketsAreaLemma` (two heaps), `isClassifiedBlocksRange(Split)`, `classOfClassifiedBlockFromFirst`,
  `countClassOfSliceEqLemma`, `elementsToReadOfBucketBlockClassified`, Index out of bounds for `values[write]`.
- `isClassOfSliceCopy`/`isClassOfSliceSplit`/`writtenElementsCountElementSplitBucket` after the copies.
- The core count asserts (`\forall b` elementsToReadCountClassEq/writtenCountOfBucket update, `\forall element` count update)
  in all three branches, and the final postcondition/loop-invariant goals ("Usage" leaves). These need the
  interactions from main (`tools/proof-hints/key/...swap_block...txt`): the `*SplitBucket` definition axioms instantiated
  with the bucket/element Skolem, `countClassOfSliceEqLemma`, dependency contracts for `elementsToReadOfBucketCountClassEq`,
  `countClassOfSliceEq`, `writtenCountOfBucket`, `countElement`, plus `equal_bsum1`.

Next steps: run `solr.arsolve` on all arithmetic leaves in parallel workers (`worker.sh`, one goal per worker), then
script the count asserts after main's hint sequence. A ghost lemma in an earlier contract-order group could state the
per-bucket count update for one moved block. That would replace the bsum reasoning inside swap_block.
