#!/bin/bash
# Full parallel replay: tools/replay/replay-all.sh <log> [jobs=32]
# Run from the root of a CLEAN worktree. Unpacks .proof.gz, creates the java-constr copies, starts the largest proofs first.
# Compare two logs with tools/replay/compare.py <old log> <new log>.
set -e
log="$1"; jobs="${2:-32}"
make unpack-proofs >/dev/null
for d in java-constr java-constr-overflow; do
  mkdir -p "src/main/$d"; cp -r src/main/java/. "src/main/$d/"
  sed -i 's/no_state int bucketStart/int bucketStart/;s/no_state int bucketSize/int bucketSize/' "src/main/$d/de/wiesler/BucketPointers.java"
done
find src/main -name '*.proof' -printf '%s\t%p\0' | sort -z -rn | cut -z -f2- \
  | xargs -0 -P"$jobs" -I{} tools/replay/replay.sh {} > "$log"
grep -c 'closed 0' "$log"
