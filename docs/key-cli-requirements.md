# key-cli: requirements and improvement plan

What we learned from re-verifying IPS4o (`ips4o-verify`, branch `unify-src`, Dec 2026)

Status: draft for the KeY developers. Written 2026-12-27 from the repository state at `93341a7`.

**Evidence tags.** Each claim carries one of these tags:

- **[V]** I checked it in files, logs or CLI output while writing this report.
- **[R]** Reported in the project's hand-over notes, commit messages or the task brief, but I did not reproduce it. I ran no proofs while writing this report.
- **[K]** My background knowledge of KeY or other tools. It was not checked against the current KeY sources and may be out of date.

---

## 1. Summary

Over about seven days (2026-12-20 to 12-27, about 100 commits), `key-cli` 3.1.0-dev and a crowd of ad-hoc drivers took IPS4o from a 2022-era KeY proof set to a new standard: `intRules:javaSemantics` plus `JavaCard:off`. The project has 424 proof files, and the largest unpacked proofs are 114–121 MB. The CLI was good enough for batch replay as a regression gate. It was not good enough for anything else. Most of the real work happened in about 14 Java drivers and REPLs (`Drv*.java`, `Repl3–5.java`, `DiffReplay.java`) and a few thousand lines of Python glue. All of these call KeY's internal API and contain hard-coded scratch paths (96 tracked files under `tools/` reference `/home/tmp/claude-…`) [V].

The three most important findings:

1. **Soundness auditing is missing, and this hurt.** Under `JavaCard:on`, the taclet `arrayLengthIsAShort` contradicts the `Buffers` invariant `buffer.length == 131072`. Every proof that assumed a valid `Buffers` could therefore close vacuously. 142 proofs that were "closed" stopped replaying once the setting was fixed (commit `856655b`). Nothing in `key-cli` or `key-citool` flagged this. A one-line satisfiability check of the invariant ("can auto prove `inv ==> false`?") would have caught it in seconds. Replay also does not enforce `contract-order.txt` [R, HANDOVER.md].
2. **Old proofs are brittle, and there is no recovery path.** Old proofs die on renamed or removed taclets (`expandInRangeInt`, `legacyTranslateJava*Int`, `mod_axiom`, `inEqSimp_commuteLeq`), on changed settings, and on formula drift (`andLeft`, `notLeft` and `closeTrue` are "not available" at shifted positions). `key-cli replay` then only says `incompatible`. It discards the replayable prefix, which `KeYEnvironment.load` actually keeps. The project had to invent prefix repair (`Drv8`: load as far as possible, then auto), tree transplanting by formula text (`DiffReplay.java`) and mining of user interactions from old proofs (`tools/proof-hints`, 4,881 interactions from 213 proofs).
3. **The scripting layer is too weak for large goals.** Goals have about 150 formulas and proofs have millions of nodes. The proof-script language and the `script` subcommand cannot select goals or formulas by pattern, cannot apply a rule at all matches, cannot change strategy settings for existing goals, and cannot save the proof. Every agent therefore rebuilt the same operations: prune, hide-by-regex, apply-at-subterm, DIVFIX/MODFIX cuts, per-goal strategies, parallel workers plus subtree merge.

The recommended plan (section 6) has three stages:

- **Quick wins, about 2 weeks.** `.gz` I/O, relative paths, a `--contract-order` flag that is enforced in replay, `--json` reports, `--keep-partial` on replay, and a working `-V`.
- **Medium, about 6–8 weeks.** An `audit` command (dependencies, settings diff, vacuity check), a persistent JSON-RPC session mode exposing the driver operations, tolerant replay with a rule-migration table, and parallel goal work with merge.
- **Large, a quarter or more.** `key-cli recover`: a DiffReplay-style transplant of old subtrees by sequent similarity, with hint-script fallback, slicing and a compact proof format.

---

## 2. How key-cli was used in this project

### 2.1 Artifacts and scale

| item | number | source |
|---|---|---|
| proof files under `src/main` | 424 (422 tracked `.proof`, 7 tracked `.proof.gz`, some duplicated between `key` and `key-overflow`) | [V] `git ls-files`, `find` |
| largest unpacked proofs | `SampleParameters` ctor 121 MB, `Sorter::partition` 114 MB, `Tree::classify_all` 47 MB, `Classifier::finish_batch` 38 MB, `BucketPointers` ctor 28 MB | [V] `ls -la` |
| gzip ratio | 121 MB → 3.5 MB; 114 MB → 3.8 MB (about 30×) | [V] |
| total size of proof directories | `src/main/key` 645 MB, `src/main/key-overflow` 177 MB (unpacked) | [V] `du` |
| proof headers | 422 `JavaCard:off`, 2 `JavaCard:on`; 412 `javaSemantics`, 10 `IgnoringOF`, 2 `CheckingOF` | [V] grep |
| KeY versions recorded in `keyLog` | 5 different `keyVersion` hashes in `src/main/key` proofs | [V] |
| contract-order groups | 105 blank-line separators in `contract-order.txt` | [V] |
| contracts in scope | 188 non-block contracts from `main`'s `contracts/all.txt`; 162 closed at `36ece23` | [R] HANDOVER.md |
| full replays | 332/423 closed at `36ece23` (`wt42_replay.log`), 356 closed / 72 incompatible at `wt53` (2026-12-27 07:30) | [V] scratch logs |
| proofs broken by `JavaCard:on → off` | 142; 65 repaired in the first pass | [V] commit `856655b` |
| mined user interactions from `main` | 4,881 interactions from 213 proofs (top: `Permute::swap_block` 740, `Cleanup::cleanup` 410) | [V] `INDEX.md`, commit `7130dd3` |
| ad-hoc driver code | `Drv13.java` 837 lines, `lib.py` 500–775 lines (two copies), `Repl5.java` 244, `DiffReplay.java` 202, `Drv12.java` 166, plus about 290 other tool files | [V] `wc -l` |
| hard-coded scratch paths in tracked tools | 96 files | [V] `git grep` |
| machine | 128 cores and 1 TB RAM; replay runs with `-P24..32` and a 2,400 s timeout per proof (`rp.sh`) | [R]/[V] HANDOVER.md, `rp.sh` |

### 2.2 Workflows

**W1. Batch prove (fresh proof attempts).** The command was `key-cli prove --choose-contract <c> --timeout … --proof out.proof project-big.key`. The step cap can only be changed by editing `MaximumNumberOfAutomaticApplications` in a copy of the load file (`sed … > project-big.key`): there is no `--max-steps` flag [V, unification-report §5, `prove --help`]. Many contracts that looked "open" were only hitting the 10,000-step default. For example, `isValidBucketStarts` closes in 15 s with 1,000,000 steps [R]. `--strategy-option` accepts only taclet-option categories (`intRules`, …), not strategy properties such as `CLASS_AXIOM_OPTIONS_KEY` [R, unification-report §5].

**W2. Replay as a regression gate.** For every commit the procedure was the same [V, HANDOVER.md "How to verify"]:

1. Create a clean worktree.
2. Run `gradlew compileJava`.
3. Run `make unpack-proofs` (only because `key-cli replay` cannot read `.gz`).
4. Generate the `java-constr` copies with `sed`.
5. Run a parallel replay of all 423 files: `java -Dkey.contractOrder=… -jar key-cli replay <proof>`.
6. Diff against the previous full-replay log.

The output is one line per proof (`REPLAY closed 0 | unclosed n | incompatible <reason>`), and the helper truncated it with `cut -c1-30` [V, `rp.sh`]. The truncation is why most stored logs only say `incompatible proof repl`. A separate gate, `make check`, uses `key-citool-1.7.0-mini` (`CheckerKt --no-auto-mode`), which *can* read `.gz`. The project therefore has two checkers with different capabilities.

**W3. Scripted repair of stale proofs.**

1. `Drv8 in.proof out.proof dumpdir` loads a stale proof. The API keeps the replayable prefix and leaves open goals where replay failed.
2. It optionally runs a `.kps` script on goals selected by serial number (`SEL=`), runs auto rounds (`AUTO=20000,50000`), dumps open goals to text and saves.
3. `Drv12`/`Drv13` add more operations on top of that (appendix A).
4. The proof's `\javaSource` is fixed (relativized by `relsrc.py`), then replayed with `key-cli`.

This repaired most of the 142 JavaCard-off breakages (commits `856655b`, `1cbab0c`, `6b7219a`, `765752c`, `2387c0d`, `eaff141`) [V].

**W4. Interactive and agent-driven work on big proofs.** `Repl3`/`Repl4`/`Repl5` are REPLs over a FIFO, used to avoid reloading a 100 MB proof per command. A Python client (`lib.py`: `relfocus`, `focus2`, `cutfacts`, `trycut*`, `normod`, `eqcuts`, `inst_all`, `depuse`, `safeauto`, …) drives them [V]. This is how `Cleanup::cleanup` went from 82 symbolic-execution goals to 45 open, and how `Partition::partition` went down to 5 open goals and was then closed (commits `413cbb4`, `d410c33`, `501eaf0`, `481e9e3`) [V].

**W5. Parallel goal work.** `worker.sh tag k n base.proof out.proof` starts one REPL per worker. Worker *k* takes the goals with `index % n == k`, and every worker saves its own proof. `merge.py base out w1 w2 …` then splices, for each open goal of the base (identified by branch path), the first *closed* subtree from any worker into the base proof at the text level [V]. This is effective, but it works by text surgery on the proof file.

**W6. Proof recovery from older KeY / settings.** There were three approaches:

- (a) Prefix plus auto (Drv8).
- (b) `DiffReplay old.proof empty.proof out.proof`. It replays the old proof tree onto a fresh obligation. Formula numbers are remapped by hashed formula text with `@ line N` normalised away and labels optionally stripped. It can fall back to fuzzy matching (prefix/suffix plus token overlap, default threshold 0.8) and an `andLeft` repair (`SPLITAND`). Steps that cannot be applied are skipped on linear segments or leave a branch open [V].
- (c) Mining `(userinteraction)` steps from `main`'s proofs into per-proof hint files that humans and agents re-script (`tools/proof-hints`) [V].

---

## 3. Problems and missing features

Each item lists evidence, impact and a proposed feature. IDs (P1…) are referenced in the roadmap.

### 3.1 I/O and file formats

**P1 — `replay` cannot read `.proof.gz`.**

- **Evidence:** Makefile target `unpack-proofs` and its comment ("Only `key-cli replay` cannot read .gz") [V]; HANDOVER.md [V]. The error text "Input length = 1" (a `MalformedInputException` from decoding gzip bytes as UTF-8) is [V]: reproduced on 2026-12-27 by `key-cli replay` on the `copy_unique` `.proof.gz`, while key-citool replayed the same file to "Proof closed".
- **Impact:** Every verification needs an unpack step, and the unpacked files must be kept in sync. The `JavaCard:off` `sed` missed the `.gz` copies [R, HANDOVER.md]. The two checkers also behave differently.
- **Proposal:**
  - Sniff the content (gzip magic `1f 8b`, optionally zstd) in every reader: `replay`, `prove --resume`, `audit`.
  - `--proof out.proof.gz` writes compressed output.
  - Add `key-cli convert in.proof[.gz] out.proof[.gz|.zst]`.

**P2 — Absolute `\javaSource` in saved proofs.**

- **Evidence:** Commit `1cbab0c` says the 65 proofs repaired in `856655b` "had absolute \javaSource paths into a scratch worktree". The relativizer is `relsrc.py`. The README instruction "rewrite its `\javaSource` line" is [V]. Today all headers are relative (7 distinct relative forms) [V].
- **Impact:** Proofs saved by any API-based tool are not portable and break CI. A silent wrong path can also load *another* worktree's sources. That is a soundness-of-process risk: you may be checking the wrong code.
- **Proposal:**
  - `ProofSaver` writes paths relative to the proof file by default, with `--absolute-paths` to opt out.
  - `replay --source-root DIR` overrides the path.
  - `key-cli rebase-paths --to-relative <files>` fixes existing proofs.
  - Replay prints the *resolved* source directory and a hash of the sources in its JSON report (P14).

**P3 — Two settings syntaxes, and settings come from three places.**

- **Evidence:** Repaired proofs carry a JSON `\settings {"Choice": …}` block [V]. `cleanup/v2/project-off.key` still uses the legacy `#Proof-Settings-Config-File` property string [V].
- **Impact:** It is hard to tell which `JavaCard`/`intRules`/`CLASS_AXIOM` value a proof was made under. Strategy properties live in the proof header, the load file, `~/.key/proof-settings.props` (written by `make proofSettings`) and system properties.
- **Proposal:** Add `key-cli settings show <file>` (effective settings with the source of each key) and `key-cli settings diff <proof> <load.key>` (see §5.4).

**P4 — Contract order is a system property, not a CLI flag.**

- **Evidence:** `-Dkey.contractOrder=…` is used in every command [V, Makefile, HANDOVER.md]. It does not appear in any `--help` output [V].
- **Impact:** Forgetting the property silently disables the check.
- **Proposal:** `--contract-order FILE` on `prove`, `replay`, `script` and `audit`. Add `--require-contract-order` so the run fails if no order is configured.

### 3.2 Replay robustness

**P5 — Replay throws away the replayable prefix.**

- **Evidence:** `key-cli replay` prints only `REPLAY incompatible <reason>` (exit 3) [V, `--help`]. The same proof loaded via `KeYEnvironment.load` (Drv8) yields a partial proof with open goals where replay failed [V, Drv8 and README "loads a saved (possibly partial or only partly replayable) proof"].
- **Impact:** Every repair began with writing or compiling a driver.
- **Proposal:**
  - `replay --keep-partial out.proof[.gz]` saves the partially replayed proof, with open goals at failure points.
  - `--print-open-goals` exists on `prove`; add it to `replay` as well.
  - Report the failing step (line, node serial, branch path, rule, reason class: `rule-unknown`, `not-applicable`, `exception`, `formula-missing`).

**P6 — Proofs break on renamed or removed rules and changed settings.**

- **Evidence:** Aggregated over the scratch logs, the "rule … not available" failures are [V]:

  | count | rule |
  |---:|---|
  | 61 | `andLeft` |
  | 30 | `notLeft` |
  | 20 | `closeTrue` |
  | 14 | `expandInRangeInt` |
  | 9 | `legacyTranslateJavaSubInt` |
  | 8 | `legacyTranslateJavaAddInt` |
  | 8 | `legacyExpandInRangeInt` |
  | 7 | `arrayLengthIsAShort` |
  | 4 | `disjointDefinition` |
  | 3 | `applyEq` |
  | 2 | `mod_axiom` |
  | 2 | `inEqSimp_commuteLeq` |
  | 2 | `expand_subJint` |
  | 1 | `legacyTranslateJavaDivInt` |
  | 2 | `Definition_axiom_for_{count,bufferElement}_in_…` |

  The OpenCode session found more (`polySimp_elimSub`, `JML assert`) [V, HANDOVER-OPENCODE.md].
- **Analysis:** These fall into three classes:
  - *Rule removed or renamed:* `expandInRangeInt`, `legacy*`, `mod_axiom`. These are fixable by aliasing.
  - *Rule disabled by a settings change:* `arrayLengthIsAShort` under `JavaCard:off`. This should not be "fixed"; the step must be repaired.
  - *Formula drift:* `andLeft`, `notLeft`, `closeTrue`, `applyEq` at a formula number that now denotes something else. These need sequent-based matching.
- **Impact:** The whole project had to be re-proved twice (KeY 3.1 migration, then JavaCard:off).
- **Proposal:** Tolerant replay with a migration table (§4.2) and a reason class per failure (P5).

**P7 — Serial numbers are not stable addresses.**

- **Evidence:** All drivers address goals by node serial (`SEL=`, `PRUNE=`, `SMAP` lines `<serial> <kps>`, Repl `SHOW n`, `PRUNE n`) [V]. That serials change when a proof is reloaded is [R]. The drivers print branch-label paths (`PATHS=1`) to cope [V].
- **Impact:** A goal map such as `SMAP` or the plans is valid only for one load of one file.
- **Proposal:** Stable goal IDs = branch path (child indices plus branch labels, e.g. `0/2:"Post"/1`) plus an optional sequent fingerprint. Accept them everywhere a goal is selected (`--goal`, script `select goal=…`). `merge.py` already uses the branch path as its key [V].

**P8 — No check that a proof matches the current source.**

- **Evidence:** In the OpenCode merge, four proofs that were *byte-identical* to proofs that replay on base failed against the merged sources ("formula drift versus the newer base proofs") [V, HANDOVER-OPENCODE.md].
- **Impact:** You only learn about drift through a replay failure deep in the tree.
- **Proposal:**
  - `replay` / `audit` record and compare a fingerprint of the proof obligation: a hash of the PO term after loading, and the hashes of all contracts it uses.
  - `key-cli diff-po old.proof` shows which conjuncts of the PO changed. This tells the user up front whether a proof needs `recover` (§4).

### 3.3 Soundness auditing (details in §5)

**P9 — Vacuous closures go unnoticed.**

- **Evidence:** With `JavaCard:on`, `arrayLengthIsAShort` contradicts `buffer.length == 131072`. 142 proofs closed vacuously or only covered short arrays, and real spec bugs were hidden [V, HANDOVER.md, commit `856655b`]:
  - `Buffers::push`'s block contract lost `value`.
  - `Classifier.countElement`'s `ensures \result >= 0` is false under int wrap.
  - The `Sorter::sort((I)` proof had 90 open goals that "had closed via the contradictory short-array-length fact" [V, sorter/jcoff/README.md].
- **Proposal:** `key-cli audit --vacuity` (§5.2).

**P10 — Replay does not enforce contract order.**

- **Evidence:** HANDOVER.md: "Replay does **not** enforce the order, proving does" [R].
- **Impact:** A replayed proof could use a contract from a later group, which allows circular reasoning.
- **Proposal:** Enforce the order in replay. Report every contract application whose group is not earlier than the proof's own group, as a JSON list with node path (§5.3).

**P11 — Assumed clauses are invisible in the proof status.**

- **Evidence:** `ensures_free` remains on `Buffers.blockAligned` and `Constants.log2` (no `binaryAnd` theory). The project axiom `intSelectInInt` lives in all four load files. The user requires *every deviation* to be listed by hand in the PR description [V, HANDOVER.md, unification-report §3.2 and the axiom section].
- **Proposal:** `audit` lists per proof every `_free` clause, `assume` statement, user or project taclet (with source file and line) and unproved dependency that the proof relies on. Add `--forbid-taclet NAME`, `--forbid-free`, and an aggregated "trusted base" report per project.

**P12 — Scripted and API steps are not marked as user interactions.**

- **Evidence:** Only 11 of 259 proofs in `src/main/key` contain any `(userinteraction)` mark [V]. The `main` proofs yielded 4,881 [V]. Steps applied through `Goal.apply`/`ProofScriptEngine` by the drivers are saved like auto steps.
- **Impact:** The next migration cannot mine these proofs for hints the way `tools/proof-hints` mined `main`. The project's own recovery technique stops working after one generation.
- **Proposal:** Record provenance on each node: `interactive | script:<file>:<line> | driver:<op> | auto`. Allow embedding the originating script text in the proof file (a `\proofScript` section next to `\proof`).

### 3.4 Scripting and interaction

**P13 — The proof-script language is not expressive enough.** Verified evidence:

- No goal or formula selection by pattern. Drv13 `W<regex>` selects goals by succedent regex, with `L:`/`A:`/`!` prefixes. Repl `HIDE`, `APPAT`, `INST` and `DEP` take formula regexes [V].
- Commands act on the first open goal only. Drv8/12 loop over `p.openGoals()` and run the script once per goal [V].
- No "apply at all matching subterms". Repl5 added `APPALL <goal> <taclet> ||| <subtermRegex> ||| <max>` [V].
- `dependency on=… heap=…` silently does nothing if not applicable, and the parser rejects `addJint`, Skolem heap constants and some model-method terms in `on=` [V, HANDOVER.md]. Drv13 `B`/`U` apply "Use Dependency Contract" at the first BFS-matching subterm [V].
- No-find taclets with `\assumes` (`seqPermForall`) needed a custom op (`G<taclet>@@<assumesRegex>@@sv=term`) [V, Drv13].
- Instantiation needs names of fresh Skolem constants (`%k_` = newest `k_<n>`) [V, Drv13 `T`].
- `STRAT` does not reach existing goals. The `script` `set` command did not accept `CLASS_AXIOM_OPTIONS_KEY`/`DEP_OPTIONS_KEY`. Settings had to go into the load file or the proof header [V, cleanup/README.md, accessible/README.md].
- `key-cli script` cannot save proofs [V, unification-report §5; `script --help` has no `--proof`]. It also cannot run JML `\by` scripts [V, proof-scripts/README.md].
- The help text refers to "§7.1 script" and "§5.2 settings" of a document that the CLI does not ship [V].
- Unverified: no `repeat`/loop construct [R]. KeY has `onAll`-style constructs in some versions [K, unverified for 3.1].

The full list of operations to build in is in the appendix. The key features are:

- **Goal selectors** usable in every command: `select goal=<path|serial|*> where succ~/re/ ant~/re/ label~/re/`.
- **Combinators**: `foreach goal <sel> { … }`, `repeat [max N] { … }`, `try { … }`, `first { a | b | c }`.
- **Positional selectors**: `on formula~/re/ [side=L|R] [subterm~/re/ [nth=k|all]]` for `rule`, `dependency`, `instantiate`, `hide`.
- Commands that fail when not applicable unless written as `try`. There should be no silent no-ops.
- Taclet-index control: `taclet disable NAME [on <sel>]`, `taclet enable NAME`.
- `strategy set K=V [on <sel>]` that updates the strategy of existing goals.
- `script … --proof out.proof[.gz] [--save-partial]`.

**P14 — No persistent session or REPL.** Repl3, Repl4 and Repl5 are FIFO REPLs with an ad-hoc text protocol. They exist because loading a 100 MB proof takes minutes (I did not time this; [R]). The `lib.py` clients then parse `LIST`/`SHOW` output [V].

- **Proposal:** `key-cli serve` with JSON-RPC over stdio or a socket, offering:
  - `load(path)`, `goals(filter)`, `show(goal, width)`, `apply(goal, op…)`, `auto(goal, budget, strategy)`, `prune(node)`, `save(path, partial)`, `fork(goals) → worker handles`.
  - Machine-readable sequents (formula list with stable formula IDs, top-level operator and printed text).

### 3.5 Strategy control

**P15 — Strategy knobs cannot be set from the CLI.**

- **Evidence:** `--strategy-option` is restricted to taclet-option categories, and there is no `--max-steps` [V, unification-report §5]. All strategy changes went through drivers (`STRATR=`, `PLAN S<key>=<value>`, Repl `STRAT`) [V].
- **Proposal:** `--strategy KEY=VALUE` for every `StrategyProperties` key, plus `--max-steps N`. Add `--auto-rounds 5000,20000` (round-robin per-goal budgets, as in `Drv7`/`Drv8` `AUTO=`), and `--strategy-plan FILE` for per-round settings (`STRATR=`).

**P16 — Strategy blow-up on large sequents.**

- **Evidence:** Goals with about 150 formulas [R]. `lib.py` has several "focus" heuristics (`relfocus`: keep only formulas sharing tokens with the target, capped by length; `arithfocus`; `focus2` with protected regexes; `tryclose` with a "heavy left" list) that hide formulas and then run auto [V]. Auto spent steps on quantifier instantiation and unrelated splits [R]. Drv12 `HIDES=` exists for the show branch of a cut [V]. Plans toggle `SPLITTING_OPTIONS_KEY` and `NON_LIN_ARITH_OPTIONS_KEY` around each auto call [V, `2-tail.plan`].
- **Proposal:**
  - `auto --focus relevance[:k]`: a symbol-overlap relevance filter, as in Sledgehammer's MePo [K]. It hides formulas temporarily, on a cloned goal, and replays only the closing steps onto the original goal, so the original sequent is untouched if it fails.
  - `auto --no-split`, `--no-quant`, and `--quant-budget N`.
  - A `--why-stuck` diagnostic that prints the top N rule applications by cost and the formulas they act on (Drv12 `PEEK` and Repl `STEPS` did a primitive version) [V].

**P17 — Arithmetic gaps forced manual cuts.**

- **Evidence:** DIVFIX (for each ground `X / 4294967296` cut `X/4294967296 = v` for v ∈ {0, −1, 1} and keep the first whose show branch auto closes) and MODFIX were needed to remove `moduloInt` expansions of in-range Java int arithmetic under `javaSemantics` [V, README]. Also needed were explicit `inRangeInt` cuts and the project axiom `intSelectInInt` (int-typed heap reads are in int range) [V]. There is no `binaryAnd` theory [V]. `moduloIntIsInRangeInt` is missing [R].
- **Proposal:**
  - KeY side, not CLI: a built-in `inInt(select<int>(…))` lemma. The approved axiom is a "missing gap in KeY" per the user [V, HANDOVER.md].
  - A simplifier that removes `moduloInt(x)` when `inRangeInt(x)` is provable cheaply.
  - A bit-vector theory or SMT delegation for `&`/`>>`.
  - CLI side: expose DIVFIX/MODFIX as tactics (`arith divfix [values=0,-1,1] [budget=N]`).

### 3.6 Parallelism

**P18 — No built-in goal-parallel proving.**

- **Evidence:** `worker.sh` (goals with `i % n == k`), `merge.py` (text-level splice of closed subtrees by branch path), and per-agent worktrees `wjB…wjU`, `wt14…wt55` [V].
- **Impact:** Correctness of the merge relies on an 86-line Python S-expression hack. There is no guarantee that a spliced subtree is valid in the base context. Global fresh-name counters for Skolem constants and the proof-wide namespaces may differ between workers; I did not check this [K]. A final full replay was the only safety net.
- **Proposal:**
  - `key-cli prove --resume in.proof --parallel-goals N --goal-budget 20000`. Each worker gets a set of disjoint goals, and the coordinator re-applies closed subtrees through the replayer, not as text. Every merged subtree is re-checked by replay.
  - `key-cli merge base.proof w1.proof … -o out.proof` does the same as a command.
  - `replay --jobs N files…` replays many files in one JVM pool and writes JSON lines.

### 3.7 Performance and size

**P19 — Proof files are huge.**

- **Evidence:** Proofs are 114–121 MB unpacked. They exceed GitHub's 100 MB limit and are stored as `.gz` (commit `93341a7`, "73 MB") [V]. About 820 MB of proof text sits in the working tree [V].
- **Proposal:**
  - Write `.gz` by default.
  - **Slice before saving** (`key-cli slice in.proof -o out.proof`): drop steps that do not contribute to closing [K, see §4.1].
  - A compact format that stores user steps plus "auto with strategy S and budget B" checkpoints, with an `--expand` flag that re-runs auto on replay. Such a proof is smaller but replays only as long as auto is deterministic. Keep the full trace as the default for CI.
- Replay time: the project used a 2,400 s timeout per proof [V, `rp.sh`]. `replay --json` should report wall time, node count and peak memory, so that slow proofs can be found.

### 3.8 Diagnostics and output

**P20 — Output is line-oriented and lossy.**

- **Evidence:**
  - `replay` prints exactly one line.
  - `rp.sh` truncated reasons to 30 characters, so 71 of 72 incompatible lines in `wt53_replay.log` read just `incompatible proof repl` [V].
  - `list` prints `<IDX> <target> <NAME>` only [V].
  - `key-cli -V` printed nothing, with exit 0 [V, run during this review], while proofs record five different `keyVersion` hashes [V].
  - The wiki status table needed a custom generator (`gen_wiki3.py`) [V].
- **Proposal:**
  - `--json` / `--jsonl` on all commands. The schema is sketched in §5.5.
  - `-V` prints version, git hash and build flags such as "combined 4132/4038 build".
  - `key-cli status --project project.key --proof-path src/main/key --contract-order … --json` produces, per contract: proof file, settings, replay result, open goals, time, trusted-base items and contract-order group. This replaces `gen_wiki*.py`.

**P21 — Load failures are cryptic.**

- **Evidence:** Constructor proofs need `java-constr` copies with `no_state` removed by `sed`. Without them, replay reports "Load failed", which was 14 of 16 load failures [V, unification-report §5].
- **Proposal:** A load failure reports the missing path or the parse error, plus a hint. Better still, support "source variants" in the load file, so that `no_state` stripping is not a copy-and-`sed` job.

### 3.9 KeY bugs found

These belong in KeY's issue tracker. The CLI should make them reproducible (`key-cli repro --goal … --rule …` dumps a minimal `.key` problem).

| ID | bug | evidence | workaround |
|---|---|---|---|
| B1 | `div_axiom` on a division that already has a quotient equation throws `IndexOutOfBoundsException` in `Semisequent.insertAndRemoveRedundancyHelper` (via `ImmutableSLList.skip`), and the proof is marked erroneous | [V] stack traces in `fs/x/fbsort.log`, `wjS-tmp/is7.log`, `wjS-tmp/au.log`; [V] Repl5 `STEPS` skips `div_axiom` when `X = quotient_…` exists ("STUCK") | detect and skip |
| B2 | `Contract_axiom_for_isSortedSliceTransitive` throws IOOBE when the find formula carries a stale origin label | [V] README Drv12 `F`/`FIXCA`; HANDOVER.md | `eqSymm` twice, then apply |
| B3 | `seqPermRefl` does not fire when the `seqDef` arguments differ only in bound-variable names | [V] Drv13 `X`/`refl` diagnostic code prints bound-variable identities and "REFL cand"; the claim is [R] | custom `permeq` op (`Q`) |
| B4 | Block contract nested in the validity branch of another block contract is not applied; it executes inline (105 instead of 82 goals) | [V] cleanup/README.md | spec rewritten to `assert` |
| B5 | A query in a postcondition makes KeY expand the body | [V] HANDOVER.md | split contracts, `QUERYAXIOM_OFF` |
| B6 | `dependency` script command silently no-ops when not applicable | [V] HANDOVER.md | Drv13 `B`/`U` |

---

## 4. Proof recovery and replay of old proofs

### 4.1 Techniques

| # | technique | what it does | status in this project | prior art |
|---|---|---|---|---|
| T1 | **Rule aliasing / migration table** | Map old rule names to new ones (`expandInRangeInt → ?`, `legacyTranslateJavaAddInt → translateJavaAddInt`?), possibly with argument rewriting. Also map settings: `intRules:arithmeticSemanticsIgnoringOF → javaSemantics` is not an alias but a semantic change | not used; failures went to manual repair | Lean/Mathlib deprecation aliases; Coq `Notation`/`#[deprecated]` [K]. Exact KeY rename pairs need checking against KeY's git history (I did not verify which new rule replaces each legacy one) |
| T2 | **Tolerant prefix replay** | Replay until the first failure per branch, keep the prefix, leave open goals there, then run auto or scripts on them | used heavily (Drv8 → AUTO); the workhorse of the `JavaCard:off` repair (65 + 22 + 10 + 19 + 7 + 8 proofs, commits `856655b`…`2387c0d`) [V] | KeY's GUI/API loader already keeps the prefix and reports errors [V by Drv8 behaviour]. Whether it continues on *sibling* branches after a failure in one branch I did not check [K: I believe it marks the failing node open and continues with other branches] |
| T3 | **Re-symbolic-execution plus subtree transplant by sequent similarity** | Build the new PO; walk old and new trees together; map each step's formula positions by normalised formula text, fuzzy-match if needed; skip non-applicable linear steps; repair structural drift (`andLeft` splits) | `DiffReplay.java` [V]. Reports `applied/skipped/leftOpen/mismatch/fuzzyApplied` and the rules that were skipped or left open | Why3 session "shapes" and goal pairing across spec changes (Bobot, Filliâtre, Marché, Paskevich, "Preserving user proofs across specification changes", VSTTE 2013) [K]. KeY 1.x "proof reuse" (Beckert, Klebanov, "Proof reuse for deductive program verification", SEFM 2004) used similarity-based matching of rule applications [K] |
| T4 | **Hint extraction plus re-scripting** | Extract only the *user* interactions (cuts, instantiations, contract or dependency applications, with positions and instantiation terms) as a hint list. Re-run as a script on the new proof with goal and formula positions resolved by pattern instead of number | hints mined (4,881) [V]; re-scripting was manual or by agents. Hints reference formula numbers (`formula=75`) and old Skolem names (`b_0`), so they cannot be replayed directly [V] | Isabelle Sledgehammer → `metis` reconstruction (store a *recipe*, not a trace) [K]. Tactic-level proof repair, e.g. Ringer et al., PUMPKIN PATCH [K] |
| T5 | **Proof slicing** | Compute which steps contribute to closing; drop the rest; shrink the proof before migration | not used | KeY has had a proof-slicing extension since about 2.12 (dependency analysis over the proof tree, removal of useless rule applications; Arne Keller's work) [K, unverified for 3.1 and for whether it is usable headless] |
| T6 | **Lemma caching / closed-goal caching** | Close a goal by reference to an identical (or subsumed) goal closed in another proof or branch | not used; the project often re-proved the same arithmetic facts per branch | KeY 2.12+ "proof caching" for closing goals by reference to equal goals in other loaded proofs [K, unverified for 3.1] |
| T7 | **Spec refactoring to stabilise proofs** | Pin values with ghost `assert`s, factor ghost lemmas, split contracts so changes touch fewer proofs | used: 17 pinning asserts and `postDistributeLemma` in Cleanup [V]; query/`also` contract split [V] | general practice |
| T8 | **Differential re-verification** | Only re-check proofs whose PO or used contracts changed | the procedure says "proof-only changes: replaying the changed files is enough"; dependency on changed contracts is tracked by humans [V, HANDOVER.md] | incremental verification in Dafny/Boogie (checksums) [K] |

Lessons from DiffReplay [V, code review of `DiffReplay.java`]:

- Exact text matching works when only labels or line numbers drift.
- Fuzzy matching must be restricted: same side, same top-level operator, candidate formula not already present in the old sequent. Rules that only remove things (`hide*`, `true_left`, `false_right`) should not be fuzzy-matched.
- Structural drift (a conjunction that used to be split) needs local repair rules (`andLeft`) before matching.
- One Step Simplification must be on during transplant.
- It relies on private KeY API: `IntermediateProofReplayer` constructor and `constructTacletApp`/`constructBuiltinApp` through reflection. That is a strong signal the API should be public.

### 4.2 Proposed `key-cli recover`

**Purpose.** Given an old proof that no longer replays, produce the most-closed new proof for the current sources and settings. The command also explains, step by step, what could not be carried over.

```
key-cli recover OLD.proof[.gz]
    [--load NEW.key | --contract NAME]       # obligation to recover into (default: OLD's PO with current sources)
    [--old-env OLD.key --old-jar key-old.jar] # optional: replay OLD fully in its original environment first
    [--migrations rules.migrate]              # rule/setting migration table (default: built-in table)
    [--mode prefix|transplant|hints|all]      # default: all (escalating)
    [--fuzzy 0.8] [--split-and] [--no-fuzzy-for hide*,true_left]
    [--auto-budget 5000,20000] [--strategy K=V ...] [--focus relevance]
    [--contract-order FILE]
    -o OUT.proof.gz  --report recover.json  [--hints-out hints.kps]
```

**Migration table** (`rules.migrate`, text, versioned with KeY):

```
# old-name              new-name / action
rule  expandInRangeInt               -> inRangeIntExpand?   # verify actual names in KeY history
rule  legacyTranslateJavaAddInt      -> translateJavaAddInt   when intRules:javaSemantics
rule  mod_axiom                      -> drop                  # re-derive by auto on the open goal
rule  arrayLengthIsAShort            -> forbid                # never migrate; leaves goal open, flagged
setting JavaCard:on                  -> JavaCard:off  (semantic: steps using JavaCard-only taclets become open)
```

The rename pairs above are placeholders that must be checked against KeY's history. `drop` and `forbid` are the important actions: `forbid` makes sure recovery never silently keeps a step that relies on a setting that is now considered unsound for the project.

**Algorithm**

1. **Load NEW.** Build the new proof obligation from the current sources and settings. Compute the PO fingerprint and a PO diff against OLD's header (P8).
2. **Stage A: prefix replay with aliasing.**
   - Replay OLD's intermediate tree onto NEW, applying the migration table per step.
   - On failure, classify the reason (`rule-unknown`, `not-applicable`, `formula-missing`, `exception`, `forbidden`).
   - Keep going on sibling branches; the failing node becomes an open goal tagged with the failure.
3. **Stage B: transplant (DiffReplay generalised).** For each failing node:
   - Map formula positions by normalised text: strip `@ line N`, origin labels and Skolem suffix numbers, using a Skolem renaming map built during the walk.
   - Then use fuzzy matching with the restrictions listed in §4.1.
   - Apply local structural repairs (`andLeft`, `notLeft`, `impRight` normalisation, OSS) bounded by k steps.
   - Skip non-applicable steps on linear segments. At a branching step whose children cannot be paired, pair old and new children by sequent similarity (Hungarian matching on a formula-multiset distance) instead of by index. Old children that remain unpaired are reported.
4. **Stage C: re-close by auto.** Run per-goal auto rounds (`--auto-budget`) on all open goals, optionally with relevance focus.
5. **Stage D: hint scripts.**
   - For still-open goals, extract the user interactions of the corresponding old subtree into a positional-free script: `cut`, `instantiate on formula~/…/ with …`, `rule X on …`, `dependency …`.
   - Skolem names are rewritten to `%k_`-style references.
   - Try the script, then auto again.
   - Write unsuccessful scripts to `--hints-out` for humans or agents (this is what `tools/proof-hints` did by hand).
6. **Verify.** Replay OUT from scratch with contract order enforced and run `audit` on it (§5). Recovery output is never trusted without a clean replay.

**Report** (`recover.json`, one object per proof):

```json
{
  "old": "…/X.proof.gz", "new_po_fingerprint": "sha256:…", "po_diff": ["pre: + values.length <= MAX_LEN"],
  "stages": {"prefix": {"applied": 81234, "failed_at": 17},
             "transplant": {"applied": 4120, "fuzzy": 96, "skipped": 311, "split_and": 12, "unpaired_children": 2},
             "auto": {"closed": 9, "budget": [5000, 20000]},
             "hints": {"tried": 6, "closed": 2}},
  "open_goals": [{"path": "0/3:\"Post\"/1", "old_step": {"rule": "expandInRangeInt", "reason": "rule-unknown"},
                  "sequent_file": "goals/0_3_1.txt", "hint_script": "hints/0_3_1.kps"}],
  "forbidden_steps": [{"rule": "arrayLengthIsAShort", "count": 7}],
  "skipped_rules": {"andLeft": 61, "notLeft": 30},
  "result": "partial", "open": 4, "replay_check": "unclosed 4"
}
```

**Failure reporting.** Exit 0 means OUT closed and its replay check is clean. Exit 1 means partial: OUT is saved and open goals are listed. Exit 3 means the PO could not be built. Exit 4 means a forbidden dependency was found. Every open goal comes with its sequent dump, old step, failure reason and an attempted hint script.

**Acceptance criteria.**

- On the 142 `JavaCard:off` breakages, `recover` closes at least as many proofs as the manual Drv8+auto pass did (65 in the first round), without any driver code.
- On the OpenCode 8-failure set it reports the source-drift cause (PO diff) for the four byte-identical proofs.

---

## 5. Soundness and audit features

### 5.1 `key-cli audit`

```
key-cli audit PROOF... [--contract-order FILE] [--project project.key]
   [--forbid-taclet arrayLengthIsAShort ...] [--require-setting JavaCard:off ...]
   [--vacuity [--budget 20000]] [--json]
```

For each proof, it reports:

- **Taclets used**, with origin (KeY built-in rule file and line; load-file `\rules`; user taclets), application counts, and a flag for taclets that exist only under a particular choice (`JavaCard:on`, `intRules:*`).
- **Contracts used** (operation, block, loop, dependency, `$inv` accessible clauses, `Contract_axiom_for_*`, `Definition_axiom_for_*`), each with its contract-order group, and whether that contract has a closed, audited proof (transitive closure → "proof tree of trust").
- **Free and assumed items**: `ensures_free`, `requires_free`, `assume`, `\dl_` axioms, `modelFields:treatAsAxiom`, project axioms such as `intSelectInInt`.
- **Settings**: effective choices and strategy, a diff against the project load file (§5.4), and violations of `--require-setting`.

The aggregated output is a *trusted base* for the project. It is exactly the "Deviations from the soundness rules" list that the user maintains by hand in the PR description [V, HANDOVER.md].

### 5.2 Vacuity detection

Three complementary checks:

1. **Assumption satisfiability probe (cheap, catches the `arrayLengthIsAShort` class).**
   - For each contract, build `pre ∧ inv(this) ∧ inv(params) ∧ wellFormed(heap) ⟹ false`.
   - Run auto with a budget, under the proof's settings.
   - If it closes, the contract is vacuous under those settings. That is reported as an error, and the closing proof shows which taclets produced the contradiction.
   - Run it per class invariant too (`\invariant_for(o) ⟹ false`).
   - On this project, `Buffers`' invariant under `JavaCard:on` should be refuted almost immediately (`buffer.length == 131072` plus `arrayLengthIsAShort`). I did not run this; it is the expected outcome [K].
2. **Closing-core analysis (per closed branch).**
   - Using slicing-style dependency tracking (T5), compute which formulas each closing rule ultimately depended on.
   - Flag branches whose closing core contains no formula derived from the succedent (the goal was closed by an antecedent contradiction alone).
   - Report the share of such branches per proof, and the taclets in their cores.
   - A high share is not necessarily wrong, because case splits produce infeasible branches legitimately. It becomes a warning when combined with a settings-sensitive taclet (any taclet guarded by a choice) or with the same core repeating across many branches.
3. **Settings-sensitive taclet audit.** List applications of taclets that exist only under a non-default or forbidden choice (`arrayLengthIsAShort` under `JavaCard:on`). With `--forbid-taclet` this turns into a hard failure. The replay logs show 7 such failures after the switch [V], so the information was there but only surfaced as a replay error after the settings were changed.

### 5.3 Contract order in replay

- Replay must apply the same `ProofCorrectnessMgt`-style check as proving. Every contract application must reference a contract from a strictly earlier group, or an allowed self-reference such as a recursive call with `measured_by`.
- Violations go into the JSON report with node path and exit code 4. They are not silently accepted.
- The order file should be a flag (P4). Its format should allow comments and named groups. The current file already uses `#` comments and blank-line groups [V].

### 5.4 Settings diff

`key-cli settings diff PROOF [--project project.key] [--json]` compares the proof header (choices, strategy properties, step cap, labels, SMT) with the project's load file and prints only differences, grading each one as `semantic` or `strategy-only`:

- `semantic`: choices such as `JavaCard`, `intRules`, `finalFields`, `runtimeExceptions`.
- `strategy-only`: `CLASS_AXIOM`, `QUERYAXIOM`, `DEP`, max steps.

A project policy file can fail CI on any semantic difference:

```toml
# key-policy.toml
require = ["JavaCard:off", "intRules:javaSemantics"]
require_for = { "*constr*" = ["finalFields:onHeap"] }
forbid_taclets = ["arrayLengthIsAShort"]
allowed_project_axioms = ["intSelectInInt"]
```

The project's acceptance rule has these components: `javaSemantics` + `JavaCard:off`, `finalFields:onHeap` for constructors, no IgnoringOF/CheckingOF and no legacy compat taclets [V, HANDOVER.md]. It was enforced only by `gen_wiki3.py` counting headers [V].

### 5.5 JSON output (shared schema, sketch)

```json
{"tool": "key-cli", "version": "3.1.0-dev+<git>", "command": "replay",
 "proof": "src/main/key/Sorter/…proof.gz", "contract": "de.wiesler.Sorter[…]",
 "result": "closed|unclosed|incompatible|load-failed|order-violation|forbidden",
 "open_goals": 0, "nodes": 812345, "time_ms": 412000, "peak_mem_mb": 9100,
 "sources": {"root": "src/main/java", "hash": "sha256:…"},
 "settings": {"JavaCard": "JavaCard:off", "intRules": "intRules:javaSemantics"},
 "failure": {"line": 928, "node_path": "0/1/…", "rule": "mod_axiom", "class": "rule-unknown", "message": "…"},
 "contracts_used": [{"name": "…", "group": 12, "ok": true}],
 "trusted_base": [{"kind": "project-taclet", "name": "intSelectInInt", "file": "project.key:42"}]}
```

---

## 6. Prioritized roadmap

The effort figures are rough estimates in person-days (pd) for one developer who knows KeY's code base.

### 6.1 Quick wins (about 2 weeks in total)

| # | feature | fixes | effort | acceptance criterion |
|---|---|---|---|---|
| Q1 | Read `.proof.gz` (magic sniffing) in `replay` and all loaders; write `.gz` when the path ends in `.gz` | P1, P19 | 1 pd | `make unpack-proofs` can be deleted; `key-cli replay X.proof.gz` gives the same result as unpacked |
| Q2 | Relative `\javaSource` on save; `replay --source-root` | P2 | 1–2 pd | a proof saved by any API path replays after moving the repository; `relsrc.py` is obsolete |
| Q3 | `--contract-order FILE` on all commands; enforced in `replay` | P4, P10 | 2–3 pd | a crafted proof using a later-group contract fails replay with exit 4 and names the node |
| Q4 | `replay --keep-partial OUT` and `--print-open-goals`; failure line, node path and reason class | P5 | 2 pd | Drv8's "load + dump + save" is reproducible with one CLI call |
| Q5 | `--json` for `replay`/`prove`/`list`; working `-V` with git hash | P20 | 2 pd | the wiki table can be generated from `replay --json` output with `jq` only |
| Q6 | `--max-steps`, `--strategy KEY=VALUE` for all strategy properties, `--auto-rounds` | P15 | 1–2 pd | `project-big.key` and Drv7 are no longer needed |
| Q7 | `script --proof OUT [--save-partial]` | P13 | 1 pd | `Drv.java` is obsolete |
| Q8 | Failing script commands fail by default (no silent `dependency` no-op) | B6, P13 | 0.5 pd | `dependency` on a non-applicable target exits non-zero with a message |

### 6.2 Medium (about 6–8 weeks)

| # | feature | fixes | effort | acceptance criterion |
|---|---|---|---|---|
| M1 | `key-cli audit` (taclets, contracts, free clauses, project axioms, settings diff, policy file) | P3, P11, §5 | 8–10 pd | produces the PR #4 "deviations" list automatically; flags all `JavaCard:on` proofs and every `ensures_free` dependency |
| M2 | Vacuity probe (`audit --vacuity`) | P9 | 4–5 pd | on `main`'s settings it reports `Buffers` invariant as contradictory under `JavaCard:on` (expected; to be confirmed) |
| M3 | `key-cli serve` (JSON-RPC session) with goal selectors and the appendix ops | P13, P14, P7 | 10–15 pd | Repl3/4/5 and `lib.py`'s `R` class can be replaced by a thin client; a 100 MB proof is loaded once per session |
| M4 | Stable goal paths and provenance on nodes (`script:`, `driver:`, `auto`) | P7, P12 | 4 pd | goal addresses survive reload; mining user or script steps works on newly saved proofs |
| M5 | Script-language extensions: `foreach`, `repeat`, `try`, positional selectors, `taclet disable`, `strategy set … on`, `arith divfix/modfix` | P13, P17 | 8–10 pd | `sorter/recurse_on/2-tail.plan` can be rewritten as a `.kps` file and closes the same goals |
| M6 | Tolerant replay with migration table (Stage A of `recover`) | P6 | 5 pd | on the scratch logs' rename failures (`expandInRangeInt`, `legacyTranslateJava*`) the prefix extends past the renamed rule |
| M7 | `prove --resume --parallel-goals N` and `key-cli merge` via the replayer | P18 | 8 pd | the Cleanup 82-goal workflow runs without `worker.sh`/`merge.py`; a merged proof replays clean |
| M8 | `key-cli status` (per-contract table) | P20 | 3 pd | reproduces the Contract-Status wiki page |

### 6.3 Large (a quarter or more)

| # | feature | fixes | effort | acceptance criterion |
|---|---|---|---|---|
| L1 | `key-cli recover` (all stages, §4.2) | P6, P8 | 25–40 pd | §4.2 acceptance criteria |
| L2 | Proof slicing and closing-core analysis, headless | P9, P19 | 15–20 pd (less if the existing slicing extension ports to 3.1 [K]) | Partition/Sorter proofs shrink measurably; closing-core report available in `audit` |
| L3 | Compact proof format (user steps + auto checkpoints) with full-trace fallback | P19 | 15 pd | 100 MB proofs stored in under 5 MB uncompressed and still replay with deterministic auto |
| L4 | Relevance-focused auto and stuck diagnostics | P16 | 10–15 pd | on a set of 150-formula goals from Cleanup/Partition, the number of goals closed within a fixed budget goes up compared with plain auto |
| L5 | Arithmetic theory work (KeY core): `inInt(select<int>)` built-in, `moduloInt` elimination under provable range, `binaryAnd`/shift theory or SMT delegation | P17 | KeY-core project | `intSelectInInt` and both `ensures_free` clauses can be removed from the project |

### 6.4 Bug fixes (KeY core, schedule alongside)

B1 (`div_axiom` IOOBE), B2 (stale origin label IOOBE), B3 (`seqPermRefl` modulo α-renaming), B4 (nested block contracts), B6 (silent `dependency`). Each needs a minimal `.key` reproducer; the stack traces in the scratch logs are a starting point.

---

## 7. Appendix: ad-hoc driver operations that should be built in

"Source" names the driver and the operation as it is written there [V]. "Proposed" is a script command (`.kps`), CLI flag, or `serve` RPC method.

| # | operation | source | proposed |
|---|---|---|---|
| 1 | Load saved/partial proof, keep replayable prefix | Drv8, Drv12/13, Repl3–5, `repair.py` | `replay --keep-partial`; `serve.load` |
| 2 | Auto in rounds with per-goal budgets | Drv7/8 `AUTO=5000,20000`; Drv13 `A<n>` | `--auto-rounds`; script `auto steps=N on <sel>` |
| 3 | Strategy property per round / per goal | Drv12 `STRATR=`, `PLAN S<k>=<v>`; Repl `STRAT` | `--strategy-plan`; script `strategy set K=V [on <sel>]` (affecting existing goals) |
| 4 | Run a script on selected goals; one script per goal | Drv8 `SCRIPT`+`SEL`; Drv12 `SMAP=<serial> <kps>` | script `foreach goal <sel> { … }`; `--goal-script PATH=FILE` |
| 5 | Prune to node / parent / last rule | Drv12 `PRUNE=`; Drv13 `P`; Repl `PRUNE`, `PRUNEPARENT` | script `prune to=<path>|parent|last`; `serve.prune` |
| 6 | Remove or re-add taclet in goals' index | Drv12 `NOTACLET0`/`NOTACLET`, `PLAN N`; Drv13 `N`/`Y`; Repl `NOTACLET` | script `taclet disable|enable NAME [on <sel>]` |
| 7 | Hide formulas by regex; keep-only by regex | Drv12 `HIDES=`; Drv13 `Z<keepRegex>`; Repl `HIDE`; `lib.py hide` | script `hide [L|R] formula~/re/`; `hide except formula~/re/` |
| 8 | Select goals by sequent regex | Drv13 `W<regex>` (`L:`, `A:`, `!`) | goal selector `where succ~/…/ ant~/…/` |
| 9 | Apply taclet at first matching formula/subterm | Drv13 `H<taclet>@@[S:]<fre>[@@<sre>]`; Repl `APPAT`; `lib.py appat` | script `rule NAME on formula~/…/ [subterm~/…/ nth=k]` |
| 10 | Apply taclet at all matching subterms | Repl5 `APPALL <goal> <taclet> ||| <re> ||| <max>`; `lib.py apply_where` | `rule NAME on … subterm~/…/ all [max=N]` |
| 11 | Use Dependency Contract at matching subterm, choose step | Drv13 `U`/`B`; Repl `DEP`; `lib.py dep`/`depuse` | script `dependency on formula~/…/ subterm~/…/ [step~/…/]` (fails loudly) |
| 12 | Instantiate quantifier by regex with term, newest Skolem references | Drv13 `T<re>@@<term>` (`%k_`, `%*iv_`); Repl `INST`; `lib.py inst`/`inst_all` | `instantiate formula~/…/ with "<term>"` with `$sk(k_)` / `$sk*(iv_)` references |
| 13 | No-find taclet with `\assumes` and SV instantiations | Drv13 `G<taclet>@@<assumesRe>@@sv=term;…` | `rule NAME assumes~/…/ inst sv=term,…` |
| 14 | Cut and require show branch to auto-close; keep regex | Drv13 `K[!]<n>[~keep]@@<f>`; `lib.py trycut*`, `cutfacts`, `cutlemma` | script `cut "<f>" close-show-by auto steps=N [keep~/…/]` |
| 15 | Plain cut on selected goals | Drv13 `J<n>@@<f>` | `cut "<f>" on <sel>` |
| 16 | DIVFIX / MODFIX (`X/2^32 = v` cuts for v ∈ {0,−1,1}) | Drv12 `DIVFIX=`; Drv13 `D`/`M`; `lib.py normod` | tactic `arith divfix|modfix [values=…] [budget=N]` (and fix the arithmetic, L5) |
| 17 | `eqSymm` twice then taclet (stale-label workaround) | Drv12/13 `FIXCA` / `F<fun>:<taclet>` | fix B2; meanwhile `relabel formula~/…/` |
| 18 | `seqPerm` reflexivity modulo bound-variable renaming | Drv13 `Q` (`permeq`), `X` (`refl`) | fix B3 |
| 19 | Case-split helpers (`andRight` splits, ite-splits, `anyint`) | Drv13 `R`, `F` (`itesplit`), `I`, `E`, `C` | `split and|ite [on <sel>] [max=N]` |
| 20 | Peek at next strategy step / run N steps with crash guard | Drv12/13 `PEEK`; Repl5 `STEPS` (skips `div_axiom` dup) | `auto --why-stuck`, `serve.step(n)`; fix B1 |
| 21 | Dump open goals, branch paths, last n rules, sequent at label | Drv8/12/13 `PATHS`, `LAST`, `LABEL`; Repl `LIST`/`SHOW`/`PATH` | `--print-open-goals --paths --last-rules N --json`; `serve.goals/show` |
| 22 | Disable origin labels | Drv12/13 `NOORIGIN` | `--no-origin-labels` |
| 23 | Relevance / arithmetic focus, then auto (temporary hide) | `lib.py relfocus`, `focus`, `focus2`, `arithfocus`, `tryclose` | `auto --focus relevance[:k]|arith` (on a cloned goal) |
| 24 | Expand definitions / contract axioms by name | `lib.py expand`; hint lists of `Definition_axiom_for_*`/`Contract_axiom_for_*` | `unfold NAME… [on <sel>] [max=N]` |
| 25 | Parallel workers on disjoint goals plus subtree merge | `worker.sh`, `worker2/3.sh`, `merge.py` | `prove --resume --parallel-goals N`; `key-cli merge` |
| 26 | Transplant old proof onto new PO by formula text (fuzzy, `andLeft` repair) | `DiffReplay.java` (`FUZZY`, `SPLITAND`, `NOLAB`) | `key-cli recover --mode transplant` |
| 27 | Mine user interactions into hint lists | scratch `hints.py` → `tools/proof-hints` | `key-cli hints OLD.proof --format kps|txt` (positional-free) |
| 28 | Relativise `\javaSource` | `relsrc.py` | default save behaviour; `key-cli rebase-paths` |
| 29 | Per-contract status table | `gen_wiki3.py` … `gen_wiki6.py` | `key-cli status --json|--markdown` |
| 30 | Save (partial) proof from a script run | Drv8/12/13, Repl `SAVE` | `script --proof OUT --save-partial`; `serve.save` |

---

### Notes on what was not verified

- I did not run any proof, replay or auto search for this report. All replay numbers come from logs and commit messages written by earlier sessions.
- The "serial numbers change on reload" behaviour, the contract-order non-enforcement in replay, `moduloIntIsInRangeInt` being missing, the ~150-formula goal size, and the claim that the script language has no `repeat` are taken from the brief or the hand-over notes. I did not reproduce them.
- The descriptions of KeY's proof-slicing and proof-caching extensions, KeY 1.x proof reuse, Why3 shapes, and the vacuity-probe outcome for `Buffers` are [K]. Check them against current KeY 3.1 sources and papers before relying on them.
- The rename targets in the example migration table are placeholders.
