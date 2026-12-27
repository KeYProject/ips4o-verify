# Permute

- `place_block`: proved. Scripts used: `pb_all.py`, `lib.py`.
- `swap_block`: see `swap_block/README.md`.
- `permute`: `permute-partial-24open.proof.gz` had 24 of 38 goals open, but **no longer replays**: it was made before
  `countBucketElementsEverywhere` returned `\bigint` (a108840). Port it first with `../driver/DiffReplay.java`
  (`SPLITAND=1 NOLAB=1 FUZZY=0.9`), which worked for `place_block` after the same change.
- The scripts contain scratch paths that need adapting.
