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

`driver/Drv12.java` extends Drv8 (same arguments `<in.proof> <out.proof> <dumpdir>`; compile with
`javac -cp tools/key-cli-3.1.0-dev.jar`). Extra environment variables, applied in this order:
`PRUNE=<serials>` prunes the loaded proof back to these nodes; `NOTACLET0=<taclet>` removes a taclet
from the open goals' rule index before the script; `SCRIPT`/`SEL` or `SMAP=<file>` (lines
`<serial> <kps>`, one script per goal); `HIDES=<showRegex>|||L|R|||<hideRegex>;;...` hides top-level
formulas matching hideRegex in goals whose succedent has a formula matching showRegex (used to drop
the main goal from the show branch of a cut); `DIVFIX=<steps>` (for every ground term
`X / 4294967296`, cut `X / 4294967296 = v` for v in 0,-1,1 and keep the first cut whose show branch
auto closes within `steps`; this removes the `moduloInt` expansions of in-range Java int arithmetic
under `intRules:javaSemantics`); `PLAN=A<steps>,D<steps>,S<key>=<value>,N<taclet>,F<fun>:<taclet>`
(auto round, DIVFIX, strategy property, remove taclet, eqSymm twice + taclet on antecedent formulas
mentioning `fun`); `STRATR=<k=v,...>;<k=v>;...` sets strategy properties per `AUTO` round;
`AUTO=<steps,...>`. `PATHS=1` prints branch labels with node serials, `LAST=n` the last n rules.
`F` works around a KeY bug: `Contract_axiom_for_isSortedSliceTransitive` throws
`IndexOutOfBoundsException` in `Semisequent.insert` when the find formula carries a stale origin
label on a subterm; `eqSymm` twice rebuilds the formula and the taclet then applies.
Used for the Sorter proofs after the switch to `JavaCard:off`: `Sorter::sort((I)` (cut
`elementOf((X, $created), freshLocs(heap))` for the fresh Storage array X that aliases `values`,
see `sorter/jcoff/README.md`), `allBucketsInRangeSorted` accessible clause (inRangeInt cuts),
`nonEmptyBucketsLemma`/`equalityBucketsLemma` (`DIVFIX=15000 STRATR=CLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF AUTO=3000,20000`).

`driver/Drv13.java` runs one `PLAN` (steps separated by `PLANSEP`, e.g. `PLANSEP=$'\n' PLAN="$(cat f.plan)"`).
Steps act on the open goals selected by the last `W<regex>` (matched against the succedent; prefix `L:`
antecedent, `A:` whole sequent, `!` negates). The steps used for `sample_sort_recurse_on` are:
`A<n>` auto, `S<key>=<value>`, `N`/`Y<taclet>` remove/re-add a taclet, `D<n>`/`M<n>` DIVFIX/MODFIX,
`J<n>@@<formula>` cut, `K[!]<n>[~<keepRegex>]@@<formula>` cut whose show branch auto must close,
`T<regex>@@<term>` allLeft on the first antecedent quantifier matching regex (`%k_` = newest skolem
`k_<n>`, `%*iv_` = each), `G<taclet>@@<assumesRegex>@@sv=term;...` no-find taclet such as
`seqPermForall`, `H<taclet>@@[S:]<formulaRegex>[@@<subtermRegex>]` taclet at a formula or its first
matching subterm, `Z<keepRegex>` hide every formula not matching keepRegex.
`sorter/recurse_on/1-base.plan` and `2-tail.plan` close the last open goals of
`Sorter::sample_sort_recurse_on`. In `2-tail.plan` the `Z` steps keep `wellFormed` and `values = null`:
`narrowSelectArrayType` needs both to turn `(int)select<any>(h, values, arr(i))`, which
`seqPermForall` produces from `\dl_seq_def_workaround`, into `select<int>(h, values, arr(i))`.
