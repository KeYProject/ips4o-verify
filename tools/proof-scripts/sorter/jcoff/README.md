Repairs of Sorter proofs after the switch to JavaCard:off (driver: ../../driver/Drv12.java).

- Sorter::sort((I) (key and key-overflow/overflow): load the old proof (90 open goals; they had
  closed via the contradictory short-array-length fact on Storage.buffers_buffer.length == 131072).
  `fresh.py <dumpdir> <map> <kpsprefix>` writes per goal a script that cuts
  `!elementOf((X, $created), freshLocs(heap))` for the fresh Storage array X equal to `values`
  (X.* \subset freshLocs(heap) and X.$created = TRUE give a contradiction); run with
  `SMAP=<map> AUTO=5000,20000`. The two remaining seqPerm goals: `SCRIPT=sort_seqdef.kps SEL=all
  AUTO=5000,20000` (heapAfter_Storage does not change values).
- allBucketsInRangeSorted accessible clause: `PRUNE=39` (the old bucket-bound cut), then
  `SCRIPT=allBucketsInRangeSorted_acc.kps SEL=all HIDES='^(inRangeInt\(|0 <= bucket_starts\[b_0\])|||R|||<->' AUTO=5000,20000`.
- nonEmptyBucketsLemma, equalityBucketsLemma (key and key-overflow/functional): load old proof,
  `DIVFIX=15000 STRATR="CLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;" AUTO=3000,20000`.
