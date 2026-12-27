# Cleanup::cleanup — work in progress (not proved)

State at `debea8d`, from the agent session of 2026-12-27.

- `cleanup-lemma-wip.patch` (JML only; `javap -c -p` of Cleanup.class unchanged; applies to `debea8d`):
  - 17 pinning asserts (`start == (\bigint) begin + relative_start`, ...) so KeY gets
    `moduloInt(x) = x` facts instead of nested modulo terms;
  - a new ghost lemma `postDistributeLemma(...)` (contract-order group 44) that bundles the
    post-`distribute` facts (`isClassOfSlice(values, start, stop, bucket)` and the three-way
    `countElement` split), called from `cleanup` in place of the old split/copy asserts.
- `postDistributeLemma-partial-6open.proof.gz`: partial lemma proof (CLASS_AXIOM_OFF), 6 goals
  open (a `countElement` modulo-sum goal and the `isClassOfSlice` branches). Its `\javaSource`
  is an absolute scratch path: fix it before loading.
- Without the lemma, a partial `cleanup` proof with only the pinning asserts left 74 of 105 goals open.
- Tools: `lib.py` (helpers `arithfocus`, `focus2`, `trycut3`, `lemma_close`, `expand`, `safeauto`
  avoiding the `div_axiom` crash), `lemA*.py` (lemma scripts), `merge.py` / `worker.sh`
  (merge closed subtrees of parallel workers started from the same base proof).

Next steps: tighter hiding for the lemma's `isClassOfSlice` goal (keep the instantiated copy
equalities, hide `classifier.tree` / `$inv`); possibly restate the copy conditions as
`values[i] == buffer[offset + (i - start)]`; then a second lemma for the final postcondition;
then the frame steps across `distribute` in `cleanup` itself. `main` needed ~410 manual steps here.
