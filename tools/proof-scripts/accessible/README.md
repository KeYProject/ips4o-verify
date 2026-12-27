Driver used for the Sorter/Cleanup accessible clauses and the Buffers flush/distribute repairs
(paths are hard-coded to the scratch dir `mx` and worktree `wtMX`; adapt them).

- `Repl3.java`: REPL over a FIFO (compile with `javac -cp tools/key-cli-3.1.0-dev.jar`). Extra command
  `STRAT <key> <value>` sets a strategy property (e.g. `CLASS_AXIOM_OPTIONS_KEY CLASS_AXIOM_OFF`,
  `DEP_OPTIONS_KEY DEP_ON`); the script `set` command did not accept these keys.
- `acc3.py <tag> <name> <out> "<cut>"`: bucket-range accessible clauses (allBucketsPartitioned,
  allBucketsInRangeSorted, equalityBucketsInRange): expand the definition on both heaps, expand
  isValidBucketStarts/isSortedSliceTransitive, equivAllRight + allRight, hide the leftover quantified
  equivalence, cut the bucket bounds `lo <= b_0 & b_0 < hi -> 0 <= bs[b_0] <= bs[b_0+1] <= end-begin`,
  then auto without class axioms and with dependency contracts.
- `cus.py`: cleanedUpSlice accessible clause.
- `repair.py`: load a stale proof (partial replay) and run auto on the open goals.
