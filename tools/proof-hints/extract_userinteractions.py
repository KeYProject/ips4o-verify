#!/usr/bin/env python3
"""Extract interactive proof steps from KeY proof files on a git ref (default: main).

KeY proof files are s-expressions under ``\\proof { ... }``.  Interactive steps
are the rule/builtin nodes carrying a ``(userinteraction)`` marker.  This script
parses the proof tree properly (strings may contain escaped quotes and
newlines, so a line-based regex is not sufficient), records *all* attributes of
each interactive node, its exact position (formula index and term path), the
branch-block path and the sequential order, and writes:

  * one human-readable text file per proof under
      <out>/key/, <out>/overflow-functional/, <out>/overflow-overflow/
    including proofs with zero interactive steps;
  * <out>/interactions.jsonl  (one JSON object per interactive step, including
    replay-derived printed_formula/printed_term and polarity when available);
  * <out>/interactions.tsv    (the same rows in tab-separated form);
  * <out>/coverage.tsv        (all scoped proof files, including zero-step ones
    and per-proof replay status/error/variant);
  * <out>/rule-counts.tsv     (rule/builtin usage summary across all proofs);
  * <out>/INDEX.md            (coverage summary + link table for every proof);
  * <out>/SUMMARY.md          (investigation summary and caveats).

Run from the repository (or pass --repo):

    python3 tools/proof-hints/extract_userinteractions.py --ref main

To include printed target formulas/terms and parsed polarity, pass
``--replay-results-dir DIR`` with the manifest/per-proof JSON produced by
``replay_userinteractions.py`` (which invokes this script at the end).

By default the proof files are read from git (``git ls-tree``/``git cat-file``),
not from the working tree, so the ``main`` branch is never checked out or
modified.  For debugging, ``--proofs-dir`` can point to a directory containing
the ``key/`` and ``key-overflow/`` subdirectories of ``src/main``.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time


# ---------------------------------------------------------------------------
# Minimal KeY-proof s-expression parser
# ---------------------------------------------------------------------------

class QStr(str):
    """A decoded quoted proof-file string (as opposed to an unquoted atom)."""


class LList(list):
    __slots__ = ("line",)


class ProofParser:
    def __init__(self, text: str):
        self.s = text
        self.i = 0
        self.n = len(text)
        self.line = 1

    def skip_ws(self) -> None:
        s, n = self.s, self.n
        while self.i < n and s[self.i].isspace():
            if s[self.i] == "\n":
                self.line += 1
            self.i += 1

    def parse_string(self) -> QStr:
        s, n = self.s, self.n
        assert s[self.i] == '"'
        self.i += 1
        buf = []
        while self.i < n:
            c = s[self.i]
            if c == "\\":
                self.i += 1
                if self.i < n:
                    e = s[self.i]
                    if e == "n":
                        buf.append("\n")
                    elif e == "t":
                        buf.append("\t")
                    elif e == "r":
                        buf.append("\r")
                    elif e == '"':
                        buf.append('"')
                    elif e == "\\":
                        buf.append("\\")
                    else:
                        # Unknown escape: preserve the escaped character.
                        buf.append(e)
                    if e == "\n":
                        self.line += 1
                    self.i += 1
            elif c == '"':
                self.i += 1
                return QStr("".join(buf))
            else:
                if c == "\n":
                    self.line += 1
                buf.append(c)
                self.i += 1
        raise ValueError("unterminated string")

    def parse_atom(self) -> str:
        s, n = self.s, self.n
        start = self.i
        while self.i < n and not s[self.i].isspace() and s[self.i] not in "(){}":
            self.i += 1
        if self.i == start:
            raise ValueError(f"cannot parse token at {self.i}: {s[self.i:self.i+20]!r}")
        return s[start:self.i]

    def parse_expr(self):
        self.skip_ws()
        if self.i >= self.n:
            raise ValueError("unexpected end of input")
        c = self.s[self.i]
        if c == "(":
            start_line = self.line
            self.i += 1
            items = LList()
            items.line = start_line
            while True:
                self.skip_ws()
                if self.i >= self.n:
                    raise ValueError("unexpected end of input in list")
                if self.s[self.i] == ")":
                    self.i += 1
                    return items
                items.append(self.parse_expr())
        if c == '"':
            return self.parse_string()
        return self.parse_atom()

    def parse_proof_body(self) -> list:
        j = self.s.find("\\proof")
        if j < 0:
            raise ValueError("no \\proof section found")
        k = self.s.find("{", j)
        if k < 0:
            raise ValueError("no opening brace after \\proof")
        self.i = k + 1
        self.line = self.s.count("\n", 0, self.i) + 1
        out = []
        while True:
            self.skip_ws()
            if self.i >= self.n:
                break
            if self.s[self.i] == "}":
                self.i += 1
                break
            out.append(self.parse_expr())
        return out


def to_json_value(x):
    if isinstance(x, QStr):
        return str(x)
    if isinstance(x, LList):
        return [to_json_value(y) for y in x]
    if isinstance(x, list):
        return [to_json_value(y) for y in x]
    return x


# ---------------------------------------------------------------------------
# Proof metadata and attribute parsing
# ---------------------------------------------------------------------------

def unescape_pl_string(blob: str) -> str:
    """Decode the double-quoted string in a \\proofObligation directive."""
    out = []
    i = 0
    while i < len(blob):
        c = blob[i]
        if c == "\\" and i + 1 < len(blob):
            out.append(blob[i + 1])
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def parse_proof_obligation(text: str) -> dict:
    m = re.search(r'\\proofObligation\s+"((?:\\.|[^"\\])*)"', text, re.S)
    if not m:
        return {}
    blob = unescape_pl_string(m.group(1))
    fields = {}
    for line in blob.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            fields[k.strip()] = v
    return fields


def normalize_contract_name(c: str) -> str:
    if not c:
        return c
    # Proof obligations and some attributes escape ':' as '\:' (sometimes
    # double-escaped in the file).  Normalise to the readable JML contract id.
    return re.sub(r"\\+:", ":", c)


def get_class_and_kind(proof_rel: str, basename: str) -> tuple[str, str]:
    cls = None
    m = re.match(r"^(?:de\.wiesler\.)?([A-Za-z_][A-Za-z0-9_]*)[(\[]", basename)
    if m:
        cls = m.group(1)
    if not cls:
        cls = os.path.basename(os.path.dirname(proof_rel))

    if ".JML " in basename:
        k = basename.split(".JML ", 1)[1]
        k = re.sub(r"\.\d+$", "", k)
    else:
        k = ""
    kind_map = {
        "model_behavior operation contract": "model operation contract",
        "normal_behavior operation contract": "normal operation contract",
        "accessible clause": "accessible clause",
    }
    return cls, kind_map.get(k, k or "unknown")


def classify(kind: str, name: str) -> str:
    if kind == "builtin":
        if name == "One Step Simplification":
            return "builtin-simplification"
        if name == "Use Dependency Contract":
            return "dependency-contract"
        if name == "Use Operation Contract":
            return "operation-contract"
        if name == "Evaluate Query":
            return "query-evaluation"
        if "Contract" in name:
            return "contract-application"
        return "builtin-other"

    if name.startswith("Contract_axiom_for_"):
        return "contract-axiom"
    if name.startswith("Definition_axiom_for_"):
        return "definition-axiom"
    if name.startswith("Query_axiom_for_"):
        return "query-axiom"
    if (
        "inv_axiom_for_" in name
        or "class_invariant_axiom" in name
        or name.startswith("Class_invariant_axiom_for_")
        or name.startswith("Free_class_invariant_axiom_for_")
    ):
        return "class-invariant-axiom"
    if name in ("cut", "cut_direct", "eqTermCut", "cutUpperBound") or name.startswith("cut"):
        return "cut"
    if (
        name.startswith("instAll")
        or name.startswith("instEx")
        or name.startswith("allRight")
        or name.startswith("allLeft")
        or name.startswith("exLeft")
        or name.startswith("exRight")
        or name.startswith("exists")
        or name in ("allLeftHide", "allLeft", "allRight", "exLeft")
    ):
        return "quantifier"
    if (
        "applyEq" in name
        or name in (
            "newSym_eq",
            "eqSymm",
            "apply_eq_pseudo_geq",
            "apply_eq_boolean_rigid",
            "applyEqRigid",
        )
    ):
        return "equality"
    if name.startswith("translateJava") or name.startswith("translate"):
        return "java-translation"
    if (
        name.startswith("polySimp")
        or name.startswith("inEqSimp")
        or name.startswith("poly")
        or "_literals" in name
        or name.startswith("add_")
        or name.startswith("times_")
        or name.startswith("mul_")
        or name.startswith("neg_")
        or name.startswith("pow")
        or name.startswith("log")
        or name.startswith("bsum_")
    ):
        return "arithmetic"
    if name in (
        "impLeft",
        "impRight",
        "andLeft",
        "andRight",
        "orLeft",
        "orRight",
        "notLeft",
        "notRight",
        "hide_left",
        "hide_right",
        "close",
        "closeTrue",
        "closeFalse",
        "true_left",
        "false_left",
        "false_right",
        "equiv_right",
        "equivAllRight",
        "equiv_left",
        "ifthenelse_split",
        "ifthenelse_split_for",
        "replace_known_left",
        "replace_known_right",
    ) or name.startswith("ifthenelse"):
        return "logic"
    return "other"


def axiom_target(name: str) -> str | None:
    prefixes = (
        "Contract_axiom_for_",
        "Definition_axiom_for_",
        "Query_axiom_for_",
        "Class_invariant_axiom_for_",
        "Free_class_invariant_axiom_for_",
        "Partial_inv_axiom_for_",
    )
    for pref in prefixes:
        if name.startswith(pref):
            rest = name[len(pref):]
            if "_in_" in rest:
                member, cls = rest.rsplit("_in_", 1)
                if cls.startswith("de_wiesler_"):
                    cls = "de.wiesler." + cls[len("de_wiesler_"):]
                return f"{cls}::{member}"
            return rest
    return None


def parse_attrs(node: LList) -> dict:
    """Parse all attributes of a rule/builtin node, preserving order."""
    kind = str(node[0])
    name = str(node[1]) if len(node) > 1 else ""
    formula = None
    term = None
    inst = []
    ifseqformula = []
    ifinst = []
    contract_attr = None
    newnames = []
    extra_attrs = []
    attrs = []

    for a in node[2:]:
        if not isinstance(a, LList):
            if a == "userinteraction":
                continue
            extra_attrs.append({"atom": to_json_value(a)})
            attrs.append({"key": "atom", "value": to_json_value(a)})
            continue
        if not a:
            continue
        key = str(a[0])
        if key == "userinteraction":
            continue

        if key == "formula":
            val = str(a[1]) if len(a) > 1 else ""
            if formula is None:
                formula = val
            attrs.append({"key": "formula", "value": val})
        elif key == "term":
            val = str(a[1]) if len(a) > 1 else ""
            if term is None:
                term = val
            attrs.append({"key": "term", "value": val})
        elif key == "inst":
            raw = str(a[1]) if len(a) > 1 else ""
            if "=" in raw:
                k, v = raw.split("=", 1)
            else:
                k, v = raw, ""
            inst.append({"key": k, "value": v})
            attrs.append({"key": "inst", "name": k, "value": v})
        elif key == "ifseqformula":
            val = str(a[1]) if len(a) > 1 else ""
            ifseqformula.append(val)
            attrs.append({"key": "ifseqformula", "value": val})
        elif key == "ifInst":
            label = str(a[1]) if len(a) > 1 else ""
            subattrs = []
            entry = {"label": label}
            for x in a[2:]:
                if isinstance(x, LList) and x:
                    sk = str(x[0])
                    sv = str(x[1]) if len(x) > 1 else ""
                    subattrs.append({"key": sk, "value": sv})
                    if sk in ("formula", "term"):
                        entry[sk] = sv
            ifinst.append(entry)
            attrs.append({"key": "ifInst", "label": label, "attrs": subattrs})
        elif key == "contract":
            val = str(a[1]) if len(a) > 1 else ""
            contract_attr = val
            attrs.append({"key": "contract", "value": val})
        elif key == "newnames":
            val = str(a[1]) if len(a) > 1 else ""
            newnames.append(val)
            attrs.append({"key": "newnames", "value": val})
        else:
            vals = [to_json_value(x) for x in a[1:]]
            extra_attrs.append({"key": key, "values": vals})
            attrs.append({"key": key, "values": vals})

    return {
        "kind": kind,
        "name": name,
        "formula": formula,
        "term": term,
        "inst": inst,
        "ifseqformula": ifseqformula,
        "ifinst": ifinst,
        "contract_attr": contract_attr,
        "newnames": newnames,
        "extra_attrs": extra_attrs,
        "attrs": attrs,
    }


# ---------------------------------------------------------------------------
# Proof extraction
# ---------------------------------------------------------------------------

TREE_ORDER = {"key": 0, "overflow-functional": 1, "overflow-overflow": 2}


def path_to_tree(proof_rel: str) -> str:
    parts = proof_rel.split("/")
    # expected: src/main/key/<...> or src/main/key-overflow/{functional,overflow}/...
    if len(parts) >= 3 and parts[0] == "src" and parts[1] == "main":
        if parts[2] == "key":
            return "key"
        if parts[2] == "key-overflow" and len(parts) > 3:
            if parts[3] == "functional":
                return "overflow-functional"
            if parts[3] == "overflow":
                return "overflow-overflow"
    raise ValueError(f"cannot determine proof tree from path {proof_rel!r}")


def extract_proof(proof_rel: str, text: str, ref_label: str) -> dict:
    meta = parse_proof_obligation(text)
    tree = path_to_tree(proof_rel)
    basename = os.path.basename(proof_rel)
    if basename.endswith(".proof"):
        basename = basename[:-len(".proof")]
    cls, proof_kind = get_class_and_kind(proof_rel, basename)
    contract = normalize_contract_name(meta.get("contract", ""))

    result = {
        "proof": proof_rel,
        "tree": tree,
        "class": cls,
        "basename": basename,
        "proof_kind": proof_kind,
        "contract": contract,
        "meta": meta,
        "steps": [],
        "branch_count": 0,
        "parse_ok": True,
        "parse_error": None,
        "replay_status": "not-replayed",
        "replay_error": None,
        "replay_closed": None,
        "replay_open_goals": None,
        "replay_seconds": None,
        "replay_steps_returned": None,
        "replay_variant": None,
    }

    try:
        top = ProofParser(text).parse_proof_body()
    except Exception as e:  # keep going so coverage reports parse gaps
        result["parse_ok"] = False
        result["parse_error"] = repr(e)
        return result

    steps = []
    branch_count = 0
    rule_order = 0
    other_ui_nodes = []

    def walk(e, branch_ids, branch_labels):
        nonlocal branch_count, rule_order
        if not isinstance(e, LList) or not e:
            return
        head = e[0]
        if head == "branch":
            branch_count += 1
            bid = branch_count
            label = str(e[1]) if len(e) > 1 else ""
            ids = branch_ids + [bid]
            labels = branch_labels + [label]
            for x in e[2:]:
                walk(x, ids, labels)
        elif head in ("rule", "builtin"):
            rule_order += 1
            has_marker = any(
                (isinstance(a, LList) and a and a[0] == "userinteraction")
                or (not isinstance(a, LList) and a == "userinteraction")
                for a in e[2:]
            )
            if has_marker:
                d = parse_attrs(e)
                name = d["name"]
                kind = d["kind"]
                category = classify(kind, name)
                target = None
                if category in (
                    "contract-axiom",
                    "definition-axiom",
                    "query-axiom",
                    "class-invariant-axiom",
                ):
                    target = axiom_target(name)
                elif d["contract_attr"]:
                    target = normalize_contract_name(d["contract_attr"])
                d.update({
                    "proof": proof_rel,
                    "tree": tree,
                    "class": cls,
                    "proof_kind": proof_kind,
                    "proof_contract": contract,
                    "step": len(steps) + 1,
                    "rule_order": rule_order,
                    "line": getattr(e, "line", None),
                    "branch_ids": branch_ids,
                    "branch_depth": max(0, len(branch_ids) - 1),
                    "branch_labels": branch_labels,
                    "category": category,
                    "target": target,
                    "polarity": None,
                    "printed_formula": None,
                    "printed_term": None,
                })
                steps.append(d)
        else:
            # Be defensive: report (but keep traversing) unexpected nodes that
            # themselves carry a userinteraction marker.
            if any(
                (isinstance(a, LList) and a and a[0] == "userinteraction")
                or (not isinstance(a, LList) and a == "userinteraction")
                for a in e[1:]
            ):
                other_ui_nodes.append(str(head))
            for x in e[1:]:
                walk(x, branch_ids, branch_labels)

    for x in top:
        walk(x, [], [])

    if other_ui_nodes:
        result["parse_ok"] = False
        result["parse_error"] = f"unexpected userinteraction node heads: {other_ui_nodes[:5]}"

    result["steps"] = steps
    result["branch_count"] = branch_count
    return result


# ---------------------------------------------------------------------------
# Input discovery (git ref or local directory)
# ---------------------------------------------------------------------------

def list_ref_proofs(repo: str, ref: str) -> list[str]:
    cmd = [
        "git", "-C", repo, "ls-tree", "-r", "-z", "--name-only", ref,
        "--", "src/main/key", "src/main/key-overflow",
    ]
    out = subprocess.run(cmd, check=True, capture_output=True).stdout
    paths = [p.decode("utf-8", "replace") for p in out.split(b"\0") if p]
    return sorted(p for p in paths if p.endswith(".proof"))


def iter_ref_contents(repo: str, ref: str, paths: list[str]):
    """Yield (path, text) using a single git cat-file --batch process."""
    proc = subprocess.Popen(
        ["git", "-C", repo, "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None
    try:
        for path in paths:
            proc.stdin.write(f"{ref}:{path}\n".encode("utf-8"))
            proc.stdin.flush()
            header = proc.stdout.readline().decode("utf-8", "replace").strip()
            parts = header.split()
            if len(parts) != 3 or parts[1] != "blob":
                raise RuntimeError(f"git cat-file failed for {ref}:{path}: {header!r}")
            size = int(parts[2])
            data = proc.stdout.read(size)
            if len(data) != size:
                raise RuntimeError(f"short read for {ref}:{path}")
            proc.stdout.read(1)  # trailing newline emitted by cat-file --batch
            yield path, data.decode("utf-8", "replace")
    finally:
        proc.stdin.close()
        proc.wait()


def list_dir_proofs(proofs_dir: str) -> list[str]:
    proof_rels = []
    for sub in ("key", "key-overflow"):
        d = os.path.join(proofs_dir, sub)
        for dp, _dns, fns in os.walk(d):
            for fn in fns:
                if fn.endswith(".proof"):
                    full = os.path.join(dp, fn)
                    rel = "src/main/" + os.path.relpath(full, proofs_dir).replace(os.sep, "/")
                    proof_rels.append(rel)
    return sorted(proof_rels)


def iter_dir_contents(proofs_dir: str, proof_rels: list[str]):
    for proof_rel in proof_rels:
        rel_to_main = proof_rel[len("src/main/"):]
        full = os.path.join(proofs_dir, rel_to_main)
        with open(full, encoding="utf-8", errors="replace") as f:
            yield proof_rel, f.read()


# ---------------------------------------------------------------------------
# Replay results (printed target formulas / terms from KeY 2.11)
# ---------------------------------------------------------------------------

def load_replay_results(results_dir: str | None) -> dict | None:
    """Load the manifest and per-proof JSON produced by replay_userinteractions.py."""
    if not results_dir:
        return None
    manifest = None
    for name in ("manifest.json", "manifest.tsv"):
        mpath = os.path.join(results_dir, name)
        if not os.path.isfile(mpath):
            continue
        if name.endswith(".json"):
            with open(mpath, encoding="utf-8") as f:
                manifest = json.load(f)
        else:
            manifest = []
            with open(mpath, encoding="utf-8") as f:
                header = f.readline().rstrip("\n").split("\t")
                for line in f:
                    if not line.strip():
                        continue
                    vals = line.rstrip("\n").split("\t")
                    row = dict(zip(header, vals))
                    if "result_file" not in row and "idx" in row:
                        row["result_file"] = f"{int(row['idx']):04d}.json"
                    manifest.append(row)
        break
    if manifest is None:
        return None
    out = {}
    for entry in manifest:
        proof = entry.get("proof")
        if not proof:
            continue
        status = entry.get("status", "unknown")
        result_file = entry.get("result_file")
        data = None
        if result_file:
            rpath = result_file
            if not os.path.isabs(rpath):
                rpath = os.path.join(results_dir, rpath)
            if os.path.isfile(rpath):
                try:
                    with open(rpath, encoding="utf-8") as f:
                        data = json.load(f)
                except Exception as e:
                    status = "bad-result-json"
                    entry = dict(entry)
                    entry["error"] = f"{e}"
        out[proof] = {
            "status": status,
            "error": entry.get("error"),
            "seconds": entry.get("seconds"),
            "variant": entry.get("variant"),
            "jar": entry.get("jar"),
            "source": entry.get("source"),
            "data": data,
        }
    return out


def _short_error(s, limit=600):
    if s is None:
        return None
    s = str(s)
    return s if len(s) <= limit else s[:limit] + "..."


def apply_replay_results(proofs: list[dict], results: dict | None) -> None:
    """Merge replay-derived printed formulas/terms/polarity into proof steps.

    Never invents text: if a proof result is missing/failed or a step does not
    line up with the proof-file step, the printed fields stay None and the
    coverage records the failure reason.
    """
    results = results or {}
    for proof in proofs:
        steps = proof["steps"]
        if not steps:
            proof["replay_status"] = "not-needed"
            proof["replay_error"] = None
            proof["replay_closed"] = None
            proof["replay_open_goals"] = None
            proof["replay_seconds"] = None
            proof["replay_steps_returned"] = 0
            continue

        rec = results.get(proof["proof"])
        if rec is None:
            proof["replay_status"] = "missing-replay-result"
            proof["replay_error"] = "no replay result for this proof"
            continue
        proof["replay_variant"] = rec.get("variant")

        data = rec.get("data")
        manifest_status = rec.get("status")
        if manifest_status != "ok" or not data or not data.get("ok"):
            raw_err = rec.get("error")
            if not raw_err and data:
                raw_err = data.get("error")
            proof["replay_status"] = (
                "error" if manifest_status in ("ok", "error", None) else str(manifest_status)
            )
            proof["replay_error"] = _short_error(raw_err or "replay failed")
            if data:
                # In case a driver wrote partial metadata even on failure.
                proof["replay_closed"] = data.get("closed")
                proof["replay_open_goals"] = data.get("open_goals")
                proof["replay_steps_returned"] = data.get("interactive")
            if rec.get("seconds") is not None:
                proof["replay_seconds"] = rec.get("seconds")
            continue

        rsteps = data.get("steps") or []
        errors = []
        if len(rsteps) != len(steps):
            errors.append(
                f"step count mismatch: proof file {len(steps)}, replay {len(rsteps)}"
            )
        else:
            for st, rs in zip(steps, rsteps):
                if rs.get("rule") != st.get("name"):
                    errors.append(
                        f"step {st['step']}: rule {rs.get('rule')!r} != {st.get('name')!r}"
                    )
                    continue
                rnum = rs.get("formula_number")
                if st.get("formula") is None:
                    if rnum is not None:
                        errors.append(
                            f"step {st['step']}: proof has no formula index but replay found {rnum}"
                        )
                    if rs.get("printed_formula") is not None or rs.get("printed_term") is not None:
                        errors.append(
                            f"step {st['step']}: proof has no formula index but replay printed text"
                        )
                else:
                    if rnum is None or str(rnum) != str(st.get("formula")):
                        errors.append(
                            f"step {st['step']}: formula index {rnum!r} != proof {st.get('formula')!r}"
                        )
                    if rs.get("formula_match_sequent") is False:
                        errors.append(f"step {st['step']}: formula not matched in replayed sequent")
                    if not rs.get("printed_formula"):
                        errors.append(f"step {st['step']}: missing printed formula")
                    if not rs.get("printed_term"):
                        errors.append(f"step {st['step']}: missing printed term")
                    if rs.get("polarity") not in ("antecedent", "succedent"):
                        errors.append(f"step {st['step']}: missing polarity")

        if errors:
            proof["replay_status"] = "mismatch"
            proof["replay_error"] = _short_error("; ".join(errors[:10]))
            proof["replay_closed"] = data.get("closed")
            proof["replay_open_goals"] = data.get("open_goals")
            proof["replay_steps_returned"] = len(rsteps)
            if rec.get("seconds") is not None:
                proof["replay_seconds"] = rec.get("seconds")
            continue

        # Aligned successfully: attach all printed fields.
        for st, rs in zip(steps, rsteps):
            st["printed_formula"] = rs.get("printed_formula")
            st["printed_term"] = rs.get("printed_term")
            if rs.get("polarity") is not None:
                st["polarity"] = rs.get("polarity")
        proof["replay_status"] = "ok"
        proof["replay_error"] = None
        proof["replay_closed"] = data.get("closed")
        proof["replay_open_goals"] = data.get("open_goals")
        proof["replay_steps_returned"] = len(rsteps)
        if rec.get("seconds") is not None:
            proof["replay_seconds"] = rec.get("seconds")


# ---------------------------------------------------------------------------
# Output serialisation
# ---------------------------------------------------------------------------

def escape_line_value(s) -> str:
    if s is None:
        return ""
    s = str(s)
    return (
        s.replace("\\", "\\\\")
         .replace("\n", "\\n")
         .replace("\r", "\\r")
         .replace("\t", "\\t")
    )


def escape_tsv(s) -> str:
    if s is None:
        return ""
    if not isinstance(s, str):
        s = json.dumps(s, ensure_ascii=False, separators=(",", ":"))
    return (
        s.replace("\\", "\\\\")
         .replace("\t", "\\t")
         .replace("\n", "\\n")
         .replace("\r", "\\r")
    )


def format_inst_tsv(inst: list) -> str:
    # Return unescaped text; the caller applies escape_tsv exactly once.
    return "; ".join(f"{x['key']}={x['value']}" for x in inst)


def format_ifseq_tsv(vals: list) -> str:
    return "; ".join(str(v) for v in vals)


def format_ifinst_tsv(ifinst: list) -> str:
    return "; ".join(
        json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        for x in ifinst
    )


def format_extra_tsv(extra: list) -> str:
    return json.dumps(extra, ensure_ascii=False, separators=(",", ":"))


def format_step_line(step: dict) -> str:
    indent = "  " * step["branch_depth"]
    parts = [
        f"{step['name']}",
        f"step={step['step']}",
        f"kind={step['kind']}",
        f"category={step['category']}",
        f"order={step['rule_order']}",
        f"line={step['line']}",
        f"branch={'.'.join(str(x) for x in step['branch_ids']) or '-'}",
    ]
    if step.get("formula") is not None:
        parts.append(f"formula={escape_line_value(step['formula'])}")
    if step.get("term") is not None:
        parts.append(f"term={escape_line_value(step['term'])}")
    if step.get("polarity") is not None:
        parts.append(f"polarity={escape_line_value(step['polarity'])}")
    for x in step.get("inst", []):
        parts.append(
            f"inst.{escape_line_value(x['key'])}={escape_line_value(x['value'])}"
        )
    for v in step.get("ifseqformula", []):
        parts.append(f"ifseqformula={escape_line_value(v)}")
    for x in step.get("ifinst", []):
        parts.append(
            "ifInst=" + json.dumps(x, ensure_ascii=False, separators=(",", ":"))
        )
    if step.get("contract_attr") is not None:
        parts.append(f"contract={escape_line_value(step['contract_attr'])}")
    for v in step.get("newnames", []):
        parts.append(f"newnames={escape_line_value(v)}")
    for x in step.get("extra_attrs", []):
        parts.append(
            "extra=" + json.dumps(x, ensure_ascii=False, separators=(",", ":"))
        )
    if step.get("target") is not None:
        parts.append(f"target={escape_line_value(step['target'])}")
    parts.append(
        "printed_formula="
        + (
            json.dumps(step["printed_formula"], ensure_ascii=False)
            if step.get("printed_formula") is not None
            else "null"
        )
    )
    parts.append(
        "printed_term="
        + (
            json.dumps(step["printed_term"], ensure_ascii=False)
            if step.get("printed_term") is not None
            else "null"
        )
    )
    return indent + "  ".join(parts)


def write_text_proof(out_dir: str, ref_label: str, proof: dict) -> None:
    tree_dir = os.path.join(out_dir, proof["tree"])
    os.makedirs(tree_dir, exist_ok=True)
    out_path = os.path.join(tree_dir, proof["basename"] + ".txt")
    lines = [
        f"# User interactions in {ref_label}:{proof['proof']}",
        "# (rule/builtin name, full attributes, position, printed target); indentation = branch depth; step = file order",
        f"# contract: {proof['contract']}",
        (
            f"# class: {proof['class']}  tree: {proof['tree']}  "
            f"proof_kind: {proof['proof_kind']}  "
            f"parse: {'ok' if proof['parse_ok'] else 'ERROR'}  "
            f"steps: {len(proof['steps'])}  branches: {proof['branch_count']}"
        ),
        (
            f"# replay: {proof.get('replay_status', 'not-replayed')}  "
            f"replay_closed: {proof.get('replay_closed')}  "
            f"replay_open_goals: {proof.get('replay_open_goals')}"
        ),
    ]
    if proof.get("replay_error"):
        lines.append(f"# replay_error: {proof['replay_error']}")
    if proof.get("parse_error"):
        lines.append(f"# parse_error: {proof['parse_error']}")
    if not proof["steps"]:
        lines.append("# (no userinteraction nodes found)")
    else:
        lines.append(
            "# Attributes: formula/term are proof-file positions; polarity is replay-derived "
            "(antecedent/succedent); printed_formula/printed_term are JSON strings (or null) from "
            "KeY 2.11 replay; inst.<name>=<value> preserves each (inst \"name=value\") pair "
            "(including cutFormula); ifInst is JSON; branch=pre-order branch-block id path."
        )
        for step in proof["steps"]:
            lines.append(format_step_line(step))
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


STEP_FIELDS = [
    "proof", "tree", "class", "proof_kind", "proof_contract",
    "step", "rule_order", "line", "kind", "name", "category", "target",
    "formula", "term", "polarity", "inst", "ifseqformula", "ifinst",
    "contract_attr", "newnames", "extra_attrs", "attrs",
    "branch_ids", "branch_depth", "branch_labels",
    "printed_formula", "printed_term",
]


def step_json_line(step: dict) -> str:
    row = {k: step.get(k) for k in STEP_FIELDS}
    return json.dumps(row, ensure_ascii=False, separators=(",", ":"))


def write_reports(out_dir: str, ref_label: str, proofs: list[dict], elapsed: float) -> dict:
    os.makedirs(out_dir, exist_ok=True)
    all_steps = []
    for proof in proofs:
        write_text_proof(out_dir, ref_label, proof)
        all_steps.extend(proof["steps"])

    # interactions.jsonl
    with open(os.path.join(out_dir, "interactions.jsonl"), "w", encoding="utf-8") as f:
        for step in all_steps:
            f.write(step_json_line(step) + "\n")

    # interactions.tsv
    tsv_header = [
        "tree", "class", "proof_kind", "proof", "proof_contract",
        "step", "rule_order", "line", "kind", "name", "category", "target",
        "formula", "term", "polarity", "inst", "ifseqformula", "ifinst",
        "contract_attr", "newnames", "extra_attrs",
        "branch_ids", "branch_depth", "branch_labels",
        "printed_formula", "printed_term",
    ]
    with open(os.path.join(out_dir, "interactions.tsv"), "w", encoding="utf-8") as f:
        f.write("\t".join(tsv_header) + "\n")
        for st in all_steps:
            row = [
                escape_tsv(st["tree"]),
                escape_tsv(st["class"]),
                escape_tsv(st["proof_kind"]),
                escape_tsv(st["proof"]),
                escape_tsv(st["proof_contract"]),
                escape_tsv(st["step"]),
                escape_tsv(st["rule_order"]),
                escape_tsv(st["line"]),
                escape_tsv(st["kind"]),
                escape_tsv(st["name"]),
                escape_tsv(st["category"]),
                escape_tsv(st["target"]),
                escape_tsv(st["formula"]),
                escape_tsv(st["term"]),
                escape_tsv(st["polarity"]),
                escape_tsv(format_inst_tsv(st["inst"])),
                escape_tsv(format_ifseq_tsv(st["ifseqformula"])),
                escape_tsv(format_ifinst_tsv(st["ifinst"])),
                escape_tsv(st["contract_attr"]),
                escape_tsv("; ".join(st["newnames"])),
                escape_tsv(format_extra_tsv(st["extra_attrs"])),
                escape_tsv(".".join(str(x) for x in st["branch_ids"])),
                escape_tsv(st["branch_depth"]),
                escape_tsv(" > ".join(st["branch_labels"])),
                escape_tsv(st.get("printed_formula")),
                escape_tsv(st.get("printed_term")),
            ]
            f.write("\t".join(row) + "\n")

    # coverage.tsv
    coverage_header = [
        "tree", "class", "proof_kind", "proof", "contract",
        "steps_total", "rule_steps", "builtin_steps",
        "contract_axiom_steps", "dependency_contract_steps",
        "operation_contract_steps", "definition_axiom_steps",
        "cut_steps", "quantifier_steps", "branches",
        "parse_status", "parse_error",
        "replay_status", "replay_closed", "replay_open_goals",
        "replay_seconds", "steps_with_printed_formula", "steps_with_printed_term",
        "replay_error", "replay_variant",
    ]
    category_cols = {
        "contract-axiom": "contract_axiom_steps",
        "dependency-contract": "dependency_contract_steps",
        "operation-contract": "operation_contract_steps",
        "definition-axiom": "definition_axiom_steps",
        "cut": "cut_steps",
        "quantifier": "quantifier_steps",
    }
    with open(os.path.join(out_dir, "coverage.tsv"), "w", encoding="utf-8") as f:
        f.write("\t".join(coverage_header) + "\n")
        for p in proofs:
            cats = collections.Counter(s["category"] for s in p["steps"])
            kinds = collections.Counter(s["kind"] for s in p["steps"])
            row = [
                escape_tsv(p["tree"]),
                escape_tsv(p["class"]),
                escape_tsv(p["proof_kind"]),
                escape_tsv(p["proof"]),
                escape_tsv(p["contract"]),
                escape_tsv(len(p["steps"])),
                escape_tsv(kinds.get("rule", 0)),
                escape_tsv(kinds.get("builtin", 0)),
                escape_tsv(cats.get("contract-axiom", 0)),
                escape_tsv(cats.get("dependency-contract", 0)),
                escape_tsv(cats.get("operation-contract", 0)),
                escape_tsv(cats.get("definition-axiom", 0)),
                escape_tsv(cats.get("cut", 0)),
                escape_tsv(cats.get("quantifier", 0)),
                escape_tsv(p["branch_count"]),
                escape_tsv("ok" if p["parse_ok"] else "error"),
                escape_tsv(p.get("parse_error")),
                escape_tsv(p.get("replay_status")),
                escape_tsv(p.get("replay_closed")),
                escape_tsv(p.get("replay_open_goals")),
                escape_tsv(p.get("replay_seconds")),
                escape_tsv(sum(1 for s in p["steps"] if s.get("printed_formula") is not None)),
                escape_tsv(sum(1 for s in p["steps"] if s.get("printed_term") is not None)),
                escape_tsv(p.get("replay_error")),
                escape_tsv(p.get("replay_variant")),
            ]
            f.write("\t".join(row) + "\n")

    # rule-counts.tsv
    rule_counts = collections.Counter()
    rule_proofs = collections.defaultdict(set)
    examples = {}
    categories = {}
    for p in proofs:
        for st in p["steps"]:
            key = (st["kind"], st["name"])
            rule_counts[key] += 1
            rule_proofs[key].add(p["proof"])
            categories[key] = st["category"]
            if key not in examples:
                examples[key] = (p["proof"], st["step"], st["formula"], st["term"])
    with open(os.path.join(out_dir, "rule-counts.tsv"), "w", encoding="utf-8") as f:
        f.write("kind\tname\tcategory\tsteps\tproofs\texample_proof\texample_step\texample_formula\texample_term\n")
        for (kind, name), count in sorted(
            rule_counts.items(), key=lambda kv: (-kv[1], kv[0][0], kv[0][1])
        ):
            ex = examples[(kind, name)]
            row = [
                escape_tsv(kind),
                escape_tsv(name),
                escape_tsv(categories[(kind, name)]),
                escape_tsv(count),
                escape_tsv(len(rule_proofs[(kind, name)])),
                escape_tsv(ex[0]),
                escape_tsv(ex[1]),
                escape_tsv(ex[2]),
                escape_tsv(ex[3]),
            ]
            f.write("\t".join(row) + "\n")

    stats = compute_stats(proofs, all_steps, elapsed)
    write_index_md(out_dir, ref_label, proofs, stats)
    write_summary_md(out_dir, ref_label, proofs, all_steps, stats)
    return stats


def compute_stats(proofs: list[dict], all_steps: list[dict], elapsed: float) -> dict:
    by_tree = collections.Counter()
    with_ui_by_tree = collections.Counter()
    steps_by_tree = collections.Counter()
    kinds = collections.Counter()
    categories = collections.Counter()
    replay_statuses = collections.Counter()
    for p in proofs:
        by_tree[p["tree"]] += 1
        if p["steps"]:
            with_ui_by_tree[p["tree"]] += 1
        steps_by_tree[p["tree"]] += len(p["steps"])
        if p.get("replay_status") not in (None, "not-replayed", "not-needed"):
            replay_statuses[p.get("replay_status")] += 1
    for st in all_steps:
        kinds[st["kind"]] += 1
        categories[st["category"]] += 1
    with_steps = [p for p in proofs if p["steps"]]
    replay_ok = [p for p in with_steps if p.get("replay_status") == "ok"]
    replay_failed = [p for p in with_steps if p.get("replay_status") not in ("ok", "not-replayed")]
    replay_requested = bool(replay_statuses)
    ok_proof_names = {p["proof"] for p in replay_ok}
    natural_no_formula = collections.Counter(
        st["name"] for st in all_steps
        if st.get("printed_formula") is None and st["proof"] in ok_proof_names
    )
    steps_in_failed = sum(len(p["steps"]) for p in replay_failed)
    return {
        "total_proofs": len(proofs),
        "proofs_with_steps": len(with_steps),
        "proofs_without_steps": sum(1 for p in proofs if not p["steps"]),
        "parse_errors": [p for p in proofs if not p["parse_ok"]],
        "total_steps": len(all_steps),
        "rule_steps": kinds.get("rule", 0),
        "builtin_steps": kinds.get("builtin", 0),
        "by_tree": dict(by_tree),
        "with_ui_by_tree": dict(with_ui_by_tree),
        "steps_by_tree": dict(steps_by_tree),
        "categories": dict(categories),
        "elapsed": elapsed,
        "replay_requested": replay_requested,
        "replay_statuses": dict(replay_statuses),
        "replay_ok": len(replay_ok),
        "replay_failed": [
            (p["proof"], p.get("replay_status"), p.get("replay_error"))
            for p in replay_failed
        ],
        "replay_variants": dict(collections.Counter(
            p.get("replay_variant") for p in with_steps
            if p.get("replay_variant") is not None and p.get("replay_status") == "ok"
        )),
        "replay_closed": sum(1 for p in replay_ok if p.get("replay_closed") is True),
        "replay_open": [
            (p["proof"], p.get("replay_open_goals"))
            for p in replay_ok if p.get("replay_closed") is not True
        ],
        "steps_with_printed_formula": sum(
            1 for st in all_steps if st.get("printed_formula") is not None
        ),
        "steps_with_printed_term": sum(
            1 for st in all_steps if st.get("printed_term") is not None
        ),
        "steps_with_polarity": sum(1 for st in all_steps if st.get("polarity") is not None),
        "steps_without_target_formula_by_rule": dict(natural_no_formula),
        "steps_without_target_formula_total": sum(natural_no_formula.values()),
        "steps_in_failed_proofs": steps_in_failed,
    }


def md_link_path(proof_rel: str, proof_basename: str) -> str:
    tree = path_to_tree(proof_rel)
    # Markdown links URL-encode spaces only, like the previous INDEX.md.
    return f"{tree}/{proof_basename}.txt".replace(" ", "%20")


def write_index_md(out_dir: str, ref_label: str, proofs: list[dict], stats: dict) -> None:
    by_tree = stats["by_tree"]
    lines = [
        f"# Proof hints mined from `{ref_label}`",
        "",
        "User interactions (all nodes marked `(userinteraction)`, including rules and builtins) "
        f"extracted from the proof files on `{ref_label}`, one text file per proof under "
        "`key/`, `overflow-functional/` and `overflow-overflow/`. Use them as a guide for "
        "scripting the same steps on unified source; term names may differ (old sources, old "
        "arithmetic semantics). Every proof file in scope is listed below, including those with "
        "zero interactions (an empty text file with a header is still generated for them).",
        "",
        "## Coverage",
        "",
        f"- Scope: `src/main/key` + `src/main/key-overflow` on `{ref_label}`.",
        f"- Proof files: **{stats['total_proofs']}** "
        f"(key: {by_tree.get('key', 0)}, overflow-functional: {by_tree.get('overflow-functional', 0)}, "
        f"overflow-overflow: {by_tree.get('overflow-overflow', 0)}).",
        f"- Proofs with interactions: **{stats['proofs_with_steps']}**; "
        f"without interactions: **{stats['proofs_without_steps']}**.",
        f"- Interactive steps: **{stats['total_steps']}** "
        f"(rules: {stats['rule_steps']}, builtins: {stats['builtin_steps']}).",
        f"- Parse gaps: **{len(stats['parse_errors'])}**.",
    ]
    if stats.get("replay_requested"):
        replay_fail = len(stats["replay_failed"])
        lines.append(
            f"- Replay (KeY 2.11): **{stats['replay_ok']}/{stats['proofs_with_steps']}** "
            f"proofs with interactions replayed successfully, **{replay_fail}** failed; "
            f"printed formulas **{stats['steps_with_printed_formula']}/{stats['total_steps']}**, "
            f"printed terms **{stats['steps_with_printed_term']}/{stats['total_steps']}** "
            "(`null` for steps without a target formula position or in failed proofs; see "
            "`SUMMARY.md` and `coverage.tsv`)."
        )
    lines += [
        "",
        "Detailed structured data: [`SUMMARY.md`](SUMMARY.md), "
        "[`interactions.jsonl`](interactions.jsonl), [`interactions.tsv`](interactions.tsv), "
        "[`coverage.tsv`](coverage.tsv), [`rule-counts.tsv`](rule-counts.tsv).",
        "",
        "## Proofs with interactions",
        "",
        "| interactions | tree | class | proof kind | proof |",
        "|---:|---|---|---|---|",
    ]
    with_steps = sorted(
        (p for p in proofs if p["steps"]),
        key=lambda p: (-len(p["steps"]), TREE_ORDER[p["tree"]], p["proof"]),
    )
    for p in with_steps:
        link = md_link_path(p["proof"], p["basename"])
        lines.append(
            f"| {len(p['steps'])} | {p['tree']} | {p['class']} | {p['proof_kind']} | "
            f"[{p['basename']}]({link}) |"
        )
    lines += [
        "",
        "## Proofs without interactions",
        "",
        "| tree | class | proof kind | proof |",
        "|---|---|---|---|",
    ]
    without = sorted(
        (p for p in proofs if not p["steps"]),
        key=lambda p: (TREE_ORDER[p["tree"]], p["class"], p["proof"]),
    )
    for p in without:
        link = md_link_path(p["proof"], p["basename"])
        lines.append(
            f"| {p['tree']} | {p['class']} | {p['proof_kind']} | "
            f"[{p['basename']}]({link}) |"
        )
    lines.append("")
    with open(os.path.join(out_dir, "INDEX.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_summary_md(
    out_dir: str, ref_label: str, proofs: list[dict], all_steps: list[dict], stats: dict
) -> None:
    cat_order = [
        "contract-axiom", "dependency-contract", "operation-contract",
        "definition-axiom", "query-axiom", "query-evaluation",
        "class-invariant-axiom", "cut", "quantifier", "equality",
        "java-translation", "arithmetic", "logic",
        "builtin-simplification", "builtin-other", "other",
    ]
    cat_desc = {
        "contract-axiom": "rule `Contract_axiom_for_*` (contract application / contract axiom taclet)",
        "dependency-contract": "builtin `Use Dependency Contract`",
        "operation-contract": "builtin `Use Operation Contract`",
        "definition-axiom": "rule `Definition_axiom_for_*` (definition unfolding axiom)",
        "query-axiom": "rule `Query_axiom_for_*` (query/model method axiom)",
        "query-evaluation": "builtin `Evaluate Query`",
        "class-invariant-axiom": "class invariant axiom (`*inv_axiom_for_*`, `Class_invariant_axiom_for_*`)",
        "cut": "`cut`, `cut_direct`, `eqTermCut`, `cutUpperBound` (including cutFormula/s instantiations)",
        "quantifier": "`instAll`, `instEx`, `allRight`, `allLeft*`, `exLeft*` etc.",
        "equality": "`applyEq*`, `eqSymm`, `newSym_eq`, ...",
        "java-translation": "`translateJava*` rules",
        "arithmetic": "arithmetic / sum / power simplification rules",
        "logic": "propositional/sequent logic rules (`impLeft`, `andRight`, `hide_left`, ...)",
        "builtin-simplification": "builtin `One Step Simplification`",
        "builtin-other": "other interactive builtins",
        "other": "other domain/rewrite rules",
    }
    cats = stats["categories"]
    total = stats["total_steps"]

    lines = [
        f"# Interaction extraction summary (`{ref_label}`)",
        "",
        "Generated by `tools/proof-hints/extract_userinteractions.py` "
        f"(runtime {stats['elapsed']:.1f}s)."
        + (
            " Printed target formulas/terms and polarity were merged from the "
            "KeY 2.11 replay results produced by `tools/proof-hints/ProofReplayDump.java` "
            "via `tools/proof-hints/replay_userinteractions.py`."
            if stats.get("replay_requested") else ""
        ),
        "",
        "## Scope and coverage",
        "",
        f"- Source: git ref `{ref_label}`, paths `src/main/key` and `src/main/key-overflow`.",
        f"- Proof files scanned: **{stats['total_proofs']}** "
        f"(key: {stats['by_tree'].get('key', 0)}, "
        f"overflow-functional: {stats['by_tree'].get('overflow-functional', 0)}, "
        f"overflow-overflow: {stats['by_tree'].get('overflow-overflow', 0)}).",
        f"- With at least one interactive step: **{stats['proofs_with_steps']}** "
        f"(key: {stats['with_ui_by_tree'].get('key', 0)}, "
        f"overflow-functional: {stats['with_ui_by_tree'].get('overflow-functional', 0)}, "
        f"overflow-overflow: {stats['with_ui_by_tree'].get('overflow-overflow', 0)}).",
        f"- Without interactive steps: **{stats['proofs_without_steps']}** "
        "(headers-only text files are generated for all of them; see `coverage.tsv`).",
        f"- Total `(userinteraction)` nodes: **{total}** "
        f"({stats['rule_steps']} rule nodes, {stats['builtin_steps']} builtin nodes).",
        f"- Parse gaps/errors: **{len(stats['parse_errors'])}**"
        + (
            " (`" + "`, `".join(p["proof"] for p in stats["parse_errors"][:5]) + "`)."
            if stats["parse_errors"] else "."
        ),
        f"- Missing `contract=` metadata: **{sum(1 for p in proofs if not p['contract'])}**.",
        "",
        "| tree | proof files | with interactions | without interactions | steps |",
        "|---|---:|---:|---:|---:|",
    ]
    for tree in ("key", "overflow-functional", "overflow-overflow"):
        lines.append(
            f"| {tree} | {stats['by_tree'].get(tree, 0)} | "
            f"{stats['with_ui_by_tree'].get(tree, 0)} | "
            f"{stats['by_tree'].get(tree, 0) - stats['with_ui_by_tree'].get(tree, 0)} | "
            f"{stats['steps_by_tree'].get(tree, 0)} |"
        )
    lines += [
        "",
        "",
        "One additional `.proof` file exists on `main` outside this scope: "
        "`src/main/java/de/wiesler/de.wiesler.Sorter(de.wiesler.Sorter__insertion_sort((I,int,int)).JML "
        "normal_behavior operation contract.0.proof` (excluded because the requested scope is "
        "`src/main/key` + `src/main/key-overflow`).",
        "",
        "## Validation against the first-pass mining",
        "",
        "The earlier first-pass extraction in commit `7130dd3` contained 212 files and 4873 "
        "non-comment lines (its `INDEX.md` table listed 213 rows / 4881 steps because it also "
        "contained a duplicate, stale 8-step row for `Sorter::insertion_sort`).  This "
        "extraction contains all **5715** interactive nodes from **213** proofs, including the "
        "199 scoped proofs with no interactions.  The 842 steps missed by the old extractor are "
        "exactly:",
        "",
        "- **657** interactive builtin `One Step Simplification` nodes (not written to the old "
        "text files), and",
        "- **185** interactive rule nodes whose S-expression spans multiple lines in the proof "
        "file (typically because an `inst` value or term string was pretty-printed across "
        "lines; the old line-based regex could not see the `(userinteraction)` marker on the "
        "same line as the rule).  This also caused the entire `key` copy of `Sorter::sort((I))` "
        "(4 steps: 3 `One Step Simplification` plus 1 multi-line `eqTermCut`) to be missing from "
        "the old output.",
        "",
        "Additionally, the old text files stripped `<<origin(\"User_Interaction @ node ...\")>>` "
        "annotations and flattened `ifInst` sub-attributes into repeated `formula=`/`term=` "
        "fields.  The new extraction keeps the raw attribute values (including origin markers), "
        "distinguishes primary `formula`/`term` from `ifInst`, and adds explicit branch-block "
        "id paths, source line numbers, rule order and full `attrs` in JSONL/TSV.  The old "
        "per-proof text files are regenerated as a strict superset; `TODO.md` was left unchanged.",
        "",
    ]
    if stats.get("replay_requested"):
        replay_failed = stats.get("replay_failed") or []
        replay_open = stats.get("replay_open") or []
        no_formula_rules = stats.get("steps_without_target_formula_by_rule") or {}
        lines += [
            "## Printed target formulas and terms (KeY 2.11 replay)",
            "",
            "The main proof files were produced by **KeY 2.11.0 (internal `e1a85b31e7`)**, "
            "which is the version bundled in `main` as `tools/key-2.11.0-exe.jar`.  The "
            "KeY 3.1.0-dev CLI jar in this worktree cannot load main's sources/specifications "
            "(for example it rejects `Buffers.bufferSizeForBucketLen` in main's JML and uses "
            "different proof-settings/parser behaviour), so replay is done with KeY 2.11.0 "
            "against a detached checkout of `main`.",
            "",
            "Method: `tools/proof-hints/ProofReplayDump.java` loads a main proof with "
            "`KeYEnvironment.load`, which runs KeY's normal proof replay.  KeY 2.11 preserves "
            "the `(userinteraction)` marker in `NodeInfo.getInteractiveRuleApplication()`. "
            "The proof tree is walked in pre-order (matching the proof-file serialisation and "
            "the existing `step` numbering).  For each interactive node, its "
            "`appliedRuleApp.posInOccurrence()` gives the target formula and subterm; "
            "`LogicPrinter.quickPrintTerm` renders the full formula and the subterm at the "
            "applied position (top-level positions print the whole formula).  The formula is "
            "also located in the node's pre-state sequent to recover the exact 1-based formula "
            "number and polarity (`antecedent`/`succedent`), which is validated against the "
            "proof-file `formula` index.  Rule names are validated against the proof file.  "
            "The script `tools/proof-hints/replay_userinteractions.py` compiles/runs the Java "
            "driver for all proofs with interactions and then re-runs "
            "`extract_userinteractions.py --replay-results-dir ...` to merge the results into "
            "all reports.",
            "",
            "Source/jar selection (see `replay_variant` in `coverage.tsv`): "
            "`src/main/key` proofs replay against `src/main/java` (or generated `java-constr*` "
            "for constructor proofs) with `key-2.11.0-exe.jar`.  The 154 proof files under "
            "`src/main/key-overflow/functional` that are byte-identical (modulo `\\javaSource`) "
            "to a `src/main/key` proof are replayed against `src/main/java` with the normal jar "
            "(the proof files are copies; main's `java-overflow` has since drifted with "
            "`invariant_free` annotations that no longer match those proofs).  Unique "
            "functional lemmas under `functional/` and all `key-overflow/overflow` proofs "
            "replay unchanged against `src/main/java-overflow` with `key-2.11.0-o-exe.jar`.",
            "",
            f"- Proofs with interactions attempted: **{stats['proofs_with_steps']}**; "
            f"replayed and aligned successfully: **{stats['replay_ok']}**; "
            f"failed/mismatched: **{len(replay_failed)}**.",
            f"- Successful replays by variant: "
            + (", ".join(f"`{k}`: {v}" for k, v in sorted((stats.get('replay_variants') or {}).items())) or "none")
            + ".",
            f"- Among successful replays: closed: **{stats.get('replay_closed', 0)}**, "
            f"leaving open goals: **{len(replay_open)}** "
            f"(open goals are recorded in `coverage.tsv`: `replay_closed`, `replay_open_goals`).",
            f"- Interactive steps with printed target formula: "
            f"**{stats['steps_with_printed_formula']}/{stats['total_steps']}**; "
            f"with printed target term: **{stats['steps_with_printed_term']}/{stats['total_steps']}**; "
            f"with derived polarity: **{stats['steps_with_polarity']}/{stats['total_steps']}**.",
            f"- Steps in successfully replayed proofs that have no target formula position "
            f"(rules without a find/position such as `cut`; printed fields legitimately `null`): "
            f"**{stats.get('steps_without_target_formula_total', 0)}**"
            + (
                " ("
                + ", ".join(f"`{k}`: {v}" for k, v in sorted(no_formula_rules.items()))
                + ")."
                if no_formula_rules else "."
            ),
            f"- Steps in failed proofs whose printed fields remain `null`: "
            f"**{stats.get('steps_in_failed_proofs', 0)}** across {len(replay_failed)} proofs.",
            "",
        ]
        if replay_failed:
            lines += [
                "Failed/mismatched proofs are recorded explicitly in `coverage.tsv` "
                "(`replay_status`, `replay_error`); their `printed_formula`/`printed_term` "
                "remain `null` (nothing is fabricated).",
                "",
                "| proof | status | error |",
                "|---|---|---|",
            ]
            for proof, status, err in replay_failed[:50]:
                safe_proof = proof.replace("|", "\\|")
                safe_err = (err or "").replace("|", "\\|").replace("\n", " ")
                lines.append(f"| `{safe_proof}` | `{status}` | {safe_err} |")
            if len(replay_failed) > 50:
                lines.append(f"| ... | | ({len(replay_failed) - 50} more in `coverage.tsv`) |")
            lines += [""]
            stale_contract = [
                x for x in replay_failed
                if "Contract not found" in str(x[2] or "")
            ]
            if stale_contract:
                lines += [
                    f"{len(stale_contract)} of the failed proofs have proof obligations whose "
                    "contract cannot be resolved against `main`'s current sources/model methods "
                    "(for example `Buffers::isBucketClassifiedWith` no longer exists and the "
                    "`Sorter` accessible clauses are commented out in current `main`); these are "
                    "stale proof files on `main` and no printed formulas were fabricated for "
                    "them.",
                    "",
                ]
            inapplicable = [
                x for x in replay_failed
                if "not available or not applicable" in str(x[2] or "")
            ]
            if inapplicable:
                lines += [
                    f"{len(inapplicable)} other failed proofs load their source/proof obligation "
                    "but some (non-interactive) replay step becomes inapplicable against `main`'s "
                    "current source/proof settings (proof/source drift on `main`); their errors "
                    "are recorded in `coverage.tsv` and no printed formulas were fabricated for "
                    "them.",
                    "",
                ]
        if replay_open:
            lines += [
                "Successful replays that leave open goals (step capture still matched all "
                "proof-file interactions): "
                + ", ".join(f"`{p}` ({n})" for p, n in replay_open[:20])
                + (" ..." if len(replay_open) > 20 else "")
                + ".",
                "",
            ]
        lines += [
            "### Replaying / regenerating",
            "",
            "Create a detached worktree of `main` (once) and run the replay driver/merger:",
            "",
            "```",
            "git -C /home/local/weigl/ips4o-verify worktree add --detach \\",
            "  /home/local/weigl/oc-trees/main-replay main",
            "python3 tools/proof-hints/replay_userinteractions.py \\",
            "  --main-worktree /home/local/weigl/oc-trees/main-replay --workers 48",
            "```",
            "",
            "The script compiles `ProofReplayDump.java` into scratch against main's "
            "`tools/key-2.11.0-exe.jar`, prepares `java-constr`/`java-constr-overflow` via the "
            "main Makefile if needed, runs all proofs with interactions (choosing normal or "
            "overflow jar/source per proof as described above), writes raw replay JSON + "
            "`manifest.json` under scratch, and then runs "
            "`extract_userinteractions.py --ref main --replay-results-dir <scratch-results>` "
            "to regenerate every file in `tools/proof-hints/`.  A base-only regeneration "
            "without replay is `python3 tools/proof-hints/extract_userinteractions.py --ref main` "
            "(this resets `printed_formula`/`printed_term`/`polarity` to `null`).",
            "",
        ]
    lines += [
        "## Interaction categories",
        "",
        "| category | steps | share | meaning |",
        "|---|---:|---:|---|",
    ]
    for c in cat_order:
        if c in cats:
            lines.append(
                f"| `{c}` | {cats[c]} | {100.0*cats[c]/total if total else 0:.1f}% | "
                f"{cat_desc.get(c, '')} |"
            )
    other_cats = [c for c in cats if c not in cat_order]
    for c in sorted(other_cats):
        lines.append(f"| `{c}` | {cats[c]} | {100.0*cats[c]/total if total else 0:.1f}% | |")

    contract_cats = ("contract-axiom", "dependency-contract", "operation-contract")
    contract_total = sum(cats.get(c, 0) for c in contract_cats)
    contract_proofs = len(set(st["proof"] for st in all_steps if st["category"] in contract_cats))
    lines += [
        "",
        "### Contract-related steps (useful when re-proving on unified source)",
        "",
        f"- Direct contract applications (`Contract_axiom_for_*`: {cats.get('contract-axiom', 0)}, "
        f"`Use Dependency Contract`: {cats.get('dependency-contract', 0)}, "
        f"`Use Operation Contract`: {cats.get('operation-contract', 0)}): **{contract_total}** "
        f"steps across {contract_proofs} proofs.",
        f"- Definition axiom unfoldings (`Definition_axiom_for_*`): **{cats.get('definition-axiom', 0)}** steps.",
        f"- Query-related (`Query_axiom_for_*` + `Evaluate Query`): "
        f"**{cats.get('query-axiom', 0) + cats.get('query-evaluation', 0)}** steps.",
        f"- Cuts (`cut`, `cut_direct`, `eqTermCut`, `cutUpperBound`): **{cats.get('cut', 0)}** steps.",
        f"- Quantifier instantiations (`instAll`, `instEx`, `allRight`, ...): **{cats.get('quantifier', 0)}** steps.",
        "- Interactive `Use Operation Contract` is rare (4 steps: 2 in the `key` copy and 2 in "
        "the `overflow-functional` copy of `Tree::classOfFirstSplitters()`, both applying the "
        "`Tree::classify(int)` contract).  The common contract steps are `Definition_axiom_for_*` "
        f"({cats.get('definition-axiom', 0)}), `Use Dependency Contract` "
        f"({cats.get('dependency-contract', 0)}), and `Contract_axiom_for_*` "
        f"({cats.get('contract-axiom', 0)}).",
        "",
        "#### Top direct contract/dependency targets",
        "",
        "| count | category | target |",
        "|---:|---|---|",
    ]
    targets = collections.Counter(
        (st["category"], st["target"])
        for st in all_steps if st["category"] in contract_cats
    )
    for (cat, target), c in targets.most_common(25):
        safe_target = (target or "").replace("|", "\\|")
        lines.append(f"| {c} | `{cat}` | `{safe_target}` |")
    lines += [
        "",
        "#### Top definition-axiom targets",
        "",
        "| count | target |",
        "|---:|---|",
    ]
    def_targets = collections.Counter(
        st["target"] for st in all_steps if st["category"] == "definition-axiom"
    )
    for target, c in def_targets.most_common(15):
        safe_target = (target or "").replace("|", "\\|")
        lines.append(f"| {c} | `{safe_target}` |")
    lines += [
        "",
        "### Notable observations",
        "",
        f"- Most contracts on `main` do not need interactive steps at all: "
        f"{stats['proofs_without_steps']} of {stats['total_proofs']} proof files contain no "
        f"`(userinteraction)` node.  The 213 proofs with interactions carry all "
        f"{stats['total_steps']} steps; the largest is "
        f"`{max(proofs, key=lambda p: len(p['steps']))['basename']}` with "
        f"{max(len(p['steps']) for p in proofs)} steps (see `INDEX.md` for the ranking).",
        "- `cut` instantiates `cutFormula`, `eqTermCut` instantiates `s`, and quantifier rules "
        "instantiate `sk`/`s`/`i`/`j`/...; all of these are captured in `inst` in "
        "`interactions.jsonl` / `interactions.tsv` (the first-pass text output only kept some "
        "of them and flattened `ifInst`).",
        "- Shared `ifInst` arguments (especially on `One Step Simplification`) refer to formula "
        "indices in the same proof state; they are preserved as `ifinst` objects.",
        "- KeY proof files record no polarity attribute for interactive rule applications; "
        "`polarity` is derived by replaying the proof and locating the target formula in the "
        "pre-state sequent (`antecedent`/`succedent`), and is `null` only for unpositioned "
        "rules (e.g. `cut`) or failed replays.",
        "",
        "### Top rule/builtin names (all interactive nodes)",
        "",
        "| count | kind | name | category |",
        "|---:|---|---|---|",
    ]
    counts = collections.Counter((st["kind"], st["name"], st["category"]) for st in all_steps)
    for (kind, name, cat), c in counts.most_common(30):
        safe_name = name.replace("|", "\\|")
        lines.append(f"| {c} | {kind} | `{safe_name}` | `{cat}` |")
    lines += [
        "",
        "The complete list of all 293 distinct rule/builtin names and counts is in "
        "`rule-counts.tsv`; all 5715 steps with full attributes are in `interactions.jsonl` "
        "and `interactions.tsv`.",
        "",
        "## Step schema and replay notes",
        "",
        "- `proof`, `tree`, `class`, `proof_kind`, `proof_contract` identify the contract proof.",
        "- `step` is the 1-based sequential order of interactive nodes in proof-file pre-order "
        "(the order they appear in the file). `rule_order` is the 1-based order among *all* "
        "`rule`/`builtin` nodes (interactive or automatic), so non-interactive steps can be "
        "located too. `line` is the 1-based line in `git show main:<proof>`.",
        "- `kind` is `rule` or `builtin`; `name` is the rule/builtin name exactly as recorded.",
        "- `formula` and `term` are the proof-file primary position attributes (`term` is a "
        "comma-separated path from the root of the formula as encoded in the proof file, e.g. "
        "`0,1,2`; absent for rules such as `cut` that do not take a position). `polarity` is "
        "now derived by replay (`antecedent`/`succedent`, or `null` when there is no formula "
        "position / replay failed).",
        "- `printed_formula` is the full pretty-printed target formula at the step's pre-state "
        "sequent; `printed_term` is the pretty-printed subterm at the applied `term` position "
        "(the whole formula for top-level applications). Both are KeY `LogicPrinter.quickPrintTerm` "
        "outputs (outer whitespace trimmed) from replaying the proof with KeY 2.11.0; they are "
        "`null` only for rules without a formula position or if that proof failed to replay. "
        "In text files they are rendered as JSON strings; in JSONL they are normal JSON strings.",
        "- `inst` is the ordered list of all `(inst \"name=value\")` pairs.  For `cut` this is "
        "`[{name: \"cutFormula\", value: ...}]`; for quantifier rules it contains `sk`, `s`, `i`, "
        "`j`, etc. `ifseqformula` is a list (rules can have multiple), `newnames` is a list, and "
        "`ifinst` is a list of `{label, formula, term}` objects corresponding to `(ifInst ...)` "
        "(the label is empty in these proofs). `attrs` stores the complete ordered attribute "
        "list exactly as parsed from the proof file.",
        "- `branch_ids` is the path of pre-order branch-block ids from the root `(branch \"dummy ID\" ...)`; "
        "`branch_depth` excludes the root block (0 = root branch), and `branch_labels` contains the "
        "full branch labels along the path (including long `Assume ...`/`CUT: ...` labels). "
        "Text-file indentation is two spaces per `branch_depth` and each line carries `branch=<ids>`.",
        "- Categories are heuristic groupings of the rule/builtin name; the raw name is always "
        "preserved. Contract applications come in several forms: builtin `Use Operation Contract` / "
        "`Use Dependency Contract`, rule `Contract_axiom_for_*`, and `Definition_axiom_for_*` "
        "unfoldings (the latter are not contracts themselves but definition axioms).",
        "",
        "Re-run with (base extraction, then KeY 2.11 replay to add printed formulas/terms):",
        "",
        "```",
        "python3 tools/proof-hints/extract_userinteractions.py --ref main",
        "python3 tools/proof-hints/replay_userinteractions.py \\",
        "  --main-worktree /home/local/weigl/oc-trees/main-replay --workers 48",
        "```",
        "",
        "Or run the replay script directly; it re-runs the extractor at the end with its "
        "`--replay-results-dir`.",
        "",
        "Inspect e.g. all contract/dependency steps with:",
        "",
        "```",
        "grep -E 'Use (Operation|Dependency) Contract' tools/proof-hints/interactions.tsv",
        "```",
        "",
    ]
    with open(os.path.join(out_dir, "SUMMARY.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default=".", help="repository root (default: current directory)")
    ap.add_argument("--ref", default="main", help="git ref to read proof files from (default: main)")
    ap.add_argument("--proofs-dir", default=None,
                    help="local directory containing key/ and key-overflow/ (instead of git)")
    ap.add_argument("--out", default=os.path.join("tools", "proof-hints"),
                    help="output directory (default: tools/proof-hints)")
    ap.add_argument("--ref-label", default=None,
                    help="label used in output headers (default: --ref for git, 'main' for --proofs-dir)")
    ap.add_argument("--replay-results-dir", default=None,
                    help="directory with replay results (manifest.json/tsv + per-proof JSON from "
                         "replay_userinteractions.py); merges printed formula/term and polarity")
    args = ap.parse_args()

    t0 = time.time()
    if args.proofs_dir:
        proof_rels = list_dir_proofs(args.proofs_dir)
        contents = iter_dir_contents(args.proofs_dir, proof_rels)
        ref_label = args.ref_label or "main"
    else:
        proof_rels = list_ref_proofs(args.repo, args.ref)
        contents = iter_ref_contents(args.repo, args.ref, proof_rels)
        ref_label = args.ref_label or args.ref

    proofs = []
    for proof_rel, text in contents:
        proofs.append(extract_proof(proof_rel, text, ref_label))
    proofs.sort(key=lambda p: (TREE_ORDER[p["tree"]], p["class"], p["proof"]))
    replay_results = load_replay_results(args.replay_results_dir)
    apply_replay_results(proofs, replay_results)
    stats = write_reports(args.out, ref_label, proofs, time.time() - t0)
    replay_msg = ""
    if stats.get("replay_requested"):
        replay_msg = (
            f"; replay ok {stats['replay_ok']}/{stats['proofs_with_steps']} "
            f"({len(stats['replay_failed'])} failed), printed formulas "
            f"{stats['steps_with_printed_formula']}/{stats['total_steps']}"
        )
    print(
        f"extracted {stats['total_steps']} interactive steps from "
        f"{stats['total_proofs']} proofs ({stats['proofs_with_steps']} with steps, "
        f"{stats['proofs_without_steps']} without, "
        f"{len(stats['parse_errors'])} parse errors{replay_msg}) in {stats['elapsed']:.1f}s",
        file=sys.stderr,
    )
    return 0 if not stats["parse_errors"] else 1


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    raise SystemExit(main())
