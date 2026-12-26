# Scripted-proof tooling

`key-cli prove` and `key-cli script` can neither run JML `\by` scripts nor save
proofs. `driver/Drv.java` loads a contract, runs a KeY proof script (`.kps`)
through the KeY API and saves the result with `ProofSaver`.

`tree/` holds the scripts used for the `Tree` contracts (`pi*`, `binarySearchInvariantLemma`,
`treeSearchInvariantLemma`, `build`). The `*.sh` wrappers hard-code scratch
paths and need adapting. Scripts for `build` and `treeSearchInvariantLemma*`
are incomplete: those proofs are still open.

After saving a proof, rewrite its `\javaSource` line to the path relative to the
proof file (e.g. `"../../java"`), then check it with `key-cli replay`.

`tree/treeSearchInvariantLemma-bounds.patch` holds extra preconditions
(`log_buckets <= LOG_MAX_BUCKETS`, `2 <= d_bin <= num_buckets`, `1 <= b < num_buckets`,
`0 <= b_bin < num_buckets`) for `treeSearchInvariantLemma(Impl)`. They are not applied: the
proofs still leave about 13 open goals, and the callers `classify`/`classify_all` are unproved.
Use `tree/dt.sh` (not `d.sh`) as the driver wrapper.

`driver/Drv7.java` creates a proof for a contract and runs auto in rounds with a per-goal step
budget (`Drv7 <load.key> "<contract name>" 5000,5000,10000 <out.proof>`; env `SCRIPT=<kps>`
`FLT=<text>` runs a script on the remaining goals, `DUMP=1` prints the open goals per round).
`driver/Drv8.java` loads a saved (possibly partial or only partly replayable) proof, optionally runs
a script (`SCRIPT`, `SEL=<serials>|all`) and auto rounds (`AUTO=20000,50000`), dumps the open goals
(`PATHS=1` prints branch labels) and saves it (`Drv8 <in.proof> <out.proof> <dumpdir>`). Both need
`-cp tools/key-cli-3.1.0-dev.jar` and `-Dkey.contractOrder=contract-order.txt`.
Used for `Tree::build` and its helpers (`powSum`: `rule powAdd`; `buildIdx`: `rule logSqueeze`),
`Tree::classify_all` (settings QUERYAXIOM_OFF, CLASS_AXIOM_OFF, DEP_ON) and
`Classifier::classify_all` (old proof loaded with Drv8 up to the changed `Tree::classify_all`
contract application, then `AUTO=20000,50000`).
