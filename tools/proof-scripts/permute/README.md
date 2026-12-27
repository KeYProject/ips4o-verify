# Permute

- `place_block`: proved. Scripts used: `pb_all.py`, `lib.py`.
- `swap_block`: see `swap_block/README.md`.
- `permute`: proved (`REPLAY closed 0`). Scripts used: `permute/`. The 24-open partial was ported with `../driver/DiffReplay.java`,
  split into 35 leaf goals, and each leaf closed by the function `s<goal serial>` in `g2.py`/`g4.py` (dictionary `SOL`);
  `merge2.py` merges closed subtrees from parallel sessions.
  - The `src/main/key` copies of `BucketPointers::hasRemainingRead`, `toReadCountOfBucket`, `nextWriteOf` and
    `writtenCountOfBucket` (which it uses) are stale; their closing proofs are in `src/main/key-overflow/functional`.
  - It relies on the `ensures_free` of `Buffers.blockAligned` (needed to bound `bucketStart(num_buckets)`).
- The scripts contain scratch paths that need adapting.
