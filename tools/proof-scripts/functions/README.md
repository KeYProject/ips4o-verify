Scripts for `Functions::countElementShift` (helper lemma) and `Functions::copy_nonoverlapping`.
They use the REPL driver in `tools/proof-scripts/accessible/` (lib.py, run.sh, Repl3 with `STRAT`);
paths are hard-coded to the scratch dir `mx2` and worktree `wtCN`.

- countElementShift: expand countElement on both sides, `equal_bsum5`, discharge "Equal length" by auto,
  then allRight, hide the bsum equation, impRight, instantiate the pointwise precondition at
  `i_0 - destPos`, auto.
- copy_nonoverlapping: `symbex`; on the goal that carries the ghost `assert countElementShift(...)`
  apply its `Contract_axiom`, on the post goal its `Definition_axiom` (both with class axioms off,
  so countElement is not expanded); auto (15000 steps) on every other goal, then one more round of
  auto (20000 steps) per leftover goal.
