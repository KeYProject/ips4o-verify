#!/usr/bin/env python3
"""Replay main proofs with KeY 2.11 and capture printed formulas/terms for user interactions.

The main branch proofs were produced with KeY 2.11.0 (internal e1a85b31e7)
and replay against the sources in a detached main worktree using
``tools/key-2.11.0-exe.jar``.  KeY 2.11 preserves the user-interaction flag
(``NodeInfo.getInteractiveRuleApplication()``) on the replayed proof tree.
``ProofReplayDump.java`` walks that tree, prints the target formula and subterm
with ``LogicPrinter.quickPrintTerm``, recovers polarity/formula index from the
pre-state sequent, and writes one JSON file per proof.

This script compiles the Java driver into scratch, runs it in parallel for all
proof files with ``(userinteraction)`` markers, writes a manifest, and (unless
``--no-update``) invokes ``extract_userinteractions.py --replay-results-dir``
to regenerate the reports under ``tools/proof-hints``.

Example:
    git -C /home/local/weigl/ips4o-verify worktree add --detach \\
      /home/local/weigl/oc-trees/main-replay main
    python3 tools/proof-hints/replay_userinteractions.py \\
      --main-worktree /home/local/weigl/oc-trees/main-replay --workers 48
"""

from __future__ import annotations

import argparse
import concurrent.futures
import collections
import json
import os
import shutil
import subprocess
import sys
import time


TREE_ORDER = {"key": 0, "overflow-functional": 1, "overflow-overflow": 2}


def discover_proofs(main_worktree: str) -> tuple[list[str], set[str]]:
    """Return src/main/... paths with a userinteraction and the key-tree basenames."""
    base = os.path.join(main_worktree, "src", "main")
    found = []
    key_basenames = set()
    for sub in ("key", "key-overflow"):
        root = os.path.join(base, sub)
        for dp, _dns, fns in os.walk(root):
            for fn in fns:
                if not fn.endswith(".proof"):
                    continue
                full = os.path.join(dp, fn)
                if sub == "key":
                    key_basenames.add(fn)
                with open(full, "rb") as f:
                    data = f.read()
                if b"(userinteraction)" in data:
                    rel = os.path.relpath(full, main_worktree).replace(os.sep, "/")
                    found.append(rel)
    def key(p):
        parts = p.split("/")
        if len(parts) >= 4 and parts[2] == "key":
            tree = "key"
        elif len(parts) >= 5 and parts[3] == "functional":
            tree = "overflow-functional"
        elif len(parts) >= 5 and parts[3] == "overflow":
            tree = "overflow-overflow"
        else:
            tree = "other"
        return (TREE_ORDER.get(tree, 99), p)
    return sorted(found, key=key), key_basenames


def prepare_constructors(main_worktree: str) -> None:
    """Create main's generated java-constr / java-constr-overflow copies if missing."""
    needed = [
        ("java-constr", "constr-src"),
        ("java-constr-overflow", "constr-overflow-src"),
    ]
    missing = [
        (dirname, target) for dirname, target in needed
        if not os.path.isdir(os.path.join(main_worktree, "src", "main", dirname))
    ]
    if not missing:
        return
    makefile = os.path.join(main_worktree, "Makefile")
    if os.path.isfile(makefile):
        targets = [target for _dirname, target in missing]
        print(f"preparing main constructor source dirs: make {' '.join(targets)}", file=sys.stderr)
        res = subprocess.run(["make", "-C", main_worktree] + targets, capture_output=True, text=True)
        if res.returncode != 0:
            print("warning: make constructor source preparation failed:\n" + res.stderr, file=sys.stderr)
    for dirname, _target in missing:
        path = os.path.join(main_worktree, "src", "main", dirname)
        if not os.path.isdir(path):
            print(f"warning: {path} still missing; constructor proofs may fail", file=sys.stderr)


JAVA_SOURCE_RE = __import__("re").compile(r'\\javaSource\s+"[^"]*"\s*;')


def make_replay_plan(proof_rel: str, main_worktree: str, key_basenames: set[str],
                     scratch: str, idx: int) -> dict:
    """Choose the KeY jar and Java source for a main proof.

    * src/main/key/...                          -> key-2.11.0-exe.jar, proof's java source
      (java-constr for constructor proofs after prepare_constructors)
    * src/main/key-overflow/overflow/...        -> key-2.11.0-o-exe.jar, java-overflow
    * src/main/key-overflow/functional/...      -> unique functional Tree lemmas use
      key-2.11.0-o-exe.jar + java-overflow; the 154 duplicate proof files shared with
      src/main/key are byte-identical modulo \\javaSource and replay against main's
      java source with key-2.11.0-exe.jar (main's java-overflow has since drifted).
    """
    basename = os.path.basename(proof_rel)
    if proof_rel.startswith("src/main/key-overflow/functional/") and basename in key_basenames:
        variant = "functional-shared->main-java"
        jar_kind = "normal"
        source_dir = os.path.join(main_worktree, "src", "main", "java")
        original = os.path.join(main_worktree, proof_rel)
        with open(original, encoding="utf-8", errors="replace") as f:
            text = f.read()
        proof_dir = os.path.join(scratch, "patched-proofs", f"{idx:04d}")
        os.makedirs(proof_dir, exist_ok=True)
        patched = os.path.join(proof_dir, basename)
        rel = os.path.relpath(source_dir, proof_dir).replace(os.sep, "/")
        new_line = f'\\javaSource "{rel}";'
        text2, count = JAVA_SOURCE_RE.subn(lambda _m: new_line, text)
        if count == 0:
            raise RuntimeError(f"no javaSource directive in {proof_rel}")
        with open(patched, "w", encoding="utf-8") as f:
            f.write(text2)
        return {
            "proof_arg": patched,
            "variant": variant,
            "jar_kind": jar_kind,
            "source": "src/main/java",
        }
    if proof_rel.startswith("src/main/key-overflow/"):
        variant = "overflow->java-overflow"
        jar_kind = "overflow"
        source_dir = os.path.join(main_worktree, "src", "main", "java-overflow")
        proof_arg = os.path.join(main_worktree, proof_rel)
    else:
        variant = "key->main-java"
        jar_kind = "normal"
        source_dir = os.path.join(main_worktree, "src", "main", "java")
        proof_arg = os.path.join(main_worktree, proof_rel)
    # For key constructor proofs the proof file itself declares ../../../main/java-constr.
    # Report the effective source just for diagnostics.
    return {
        "proof_arg": proof_arg,
        "variant": variant,
        "jar_kind": jar_kind,
        "source": os.path.relpath(source_dir, main_worktree).replace(os.sep, "/"),
    }


def derive_javac(java: str, explicit: str | None) -> str:
    if explicit:
        return explicit
    d = os.path.dirname(java)
    cand = os.path.join(d, "javac")
    if os.path.isfile(cand):
        return cand
    found = shutil.which("javac")
    if found:
        return found
    raise SystemExit("cannot find javac; pass --javac")


def compile_driver(javac: str, key_jar: str, java_src: str, classes_dir: str) -> None:
    os.makedirs(classes_dir, exist_ok=True)
    cmd = [javac, "-cp", key_jar, "-d", classes_dir, java_src]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise SystemExit(
            "compiling ProofReplayDump.java failed:\n"
            + res.stdout + "\n" + res.stderr
        )


def run_one(item, ctx):
    idx, proof_rel = item
    out_json = os.path.join(ctx["results_dir"], f"{idx:04d}.json")
    log_path = os.path.join(ctx["logs_dir"], f"{idx:04d}.stderr.log")
    plan = ctx["plans"][idx]
    if not (ctx["skip_existing"] and os.path.isfile(out_json)):
        if os.path.exists(out_json):
            os.remove(out_json)
        jar = ctx["key_jar"] if plan["jar_kind"] == "normal" else ctx["overflow_key_jar"]
        classpath = ctx["classes_dir"] + os.pathsep + jar
        cmd = [
            ctx["java"],
            f"-Xmx{ctx['xmx']}",
            f"-Dlogback.configurationFile={ctx['logback']}",
            f"-Djava.io.tmpdir={ctx['tmp_dir']}",
            f"-Dkey.contractOrder={ctx['contract_order']}",
            "-cp", classpath,
            "ProofReplayDump", plan["proof_arg"], out_json,
        ]
        t0 = time.time()
        status = "ok"
        error = None
        rc = None
        try:
            with open(log_path, "wb") as lf:
                p = subprocess.run(
                    cmd, cwd=ctx["main_worktree"], stdout=subprocess.DEVNULL,
                    stderr=lf, timeout=ctx["timeout"],
                )
            rc = p.returncode
            if rc != 0:
                status = f"rc={rc}"
        except subprocess.TimeoutExpired:
            status = "timeout"
            error = f"timeout after {ctx['timeout']}s"
        except Exception as e:
            status = "exception"
            error = str(e)
        dt = time.time() - t0
        data = None
        if os.path.isfile(out_json):
            try:
                with open(out_json, encoding="utf-8") as f:
                    data = json.load(f)
            except Exception as e:
                status = "bad-result-json"
                error = f"{e}"
        if data is None:
            if status == "ok":
                status = "no-result-json"
            if error is None:
                error = f"no result JSON (rc={rc}, see {log_path})"
        elif not data.get("ok"):
            status = "error"
            err = data.get("error")
            if err:
                error = str(err)
            else:
                error = "replay failed (see log)"
        elif status == "ok":
            # ok flag is true; keep closed/open stats in JSON. Open goals are
            # recorded separately in coverage, not treated as a replay failure.
            error = None
    else:
        # Reuse an existing result file; derive status from the JSON.
        t0 = time.time()
        dt = ctx.get("_prev_seconds", 0.0)
        status = "ok"
        error = None
        data = None
        try:
            with open(out_json, encoding="utf-8") as f:
                data = json.load(f)
            if not data.get("ok"):
                status = "error"
                error = str(data.get("error") or "replay failed")
        except Exception as e:
            status = "bad-result-json"
            error = str(e)
    return {
        "idx": idx,
        "proof": proof_rel,
        "status": status,
        "result_file": os.path.basename(out_json),
        "seconds": round(dt, 3),
        "error": error,
        "interactive": (data or {}).get("interactive"),
        "closed": (data or {}).get("closed"),
        "variant": plan["variant"],
        "source": plan["source"],
        "jar": plan["jar_kind"],
    }


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--main-worktree", required=True,
                    help="detached worktree of main with src/main and tools/key-2.11.0-exe.jar")
    ap.add_argument("--repo", default=".",
                    help="repository containing git ref main (default: current directory)")
    ap.add_argument("--ref", default="main", help="git ref for extractor (default: main)")
    ap.add_argument("--out", default=os.path.join("tools", "proof-hints"),
                    help="report output directory (default: tools/proof-hints)")
    ap.add_argument("--java", default="/usr/lib/jvm/java-21-openjdk-amd64/bin/java")
    ap.add_argument("--javac", default=None,
                    help="javac executable (default: sibling of --java or PATH)")
    ap.add_argument("--key-jar", default=None,
                    help="KeY 2.11 exe jar (default: <main-worktree>/tools/key-2.11.0-exe.jar)")
    ap.add_argument("--overflow-key-jar", default=None,
                    help="KeY 2.11 overflow jar (default: <main-worktree>/tools/key-2.11.0-o-exe.jar)")
    ap.add_argument("--contract-order", default=None,
                    help="contract-order.txt (default: <main-worktree>/contract-order.txt)")
    ap.add_argument("--logback", default=None,
                    help="logback config (default: <main-worktree>/gradle/disablelogging.xml)")
    ap.add_argument("--scratch", default="/home/tmp/opencode/proof-interactions/replay-scratch",
                    help="scratch directory for compiled classes, results, logs")
    ap.add_argument("--results-dir", default=None,
                    help="results directory (default: <scratch>/replay-results)")
    ap.add_argument("--workers", type=int, default=48)
    ap.add_argument("--xmx", default="8g")
    ap.add_argument("--timeout", type=int, default=1800,
                    help="per-proof replay timeout in seconds (default: 1800)")
    ap.add_argument("--filter", default=None,
                    help="only replay proofs whose path contains this substring")
    ap.add_argument("--skip-existing", action="store_true",
                    help="reuse existing result JSON files in --results-dir")
    ap.add_argument("--no-update", action="store_true",
                    help="do not invoke extract_userinteractions.py afterwards")
    args = ap.parse_args()

    main_wt = os.path.abspath(args.main_worktree)
    if not os.path.isdir(os.path.join(main_wt, "src", "main", "key")):
        raise SystemExit(f"not a main worktree (missing src/main/key): {main_wt}")
    key_jar = args.key_jar or os.path.join(main_wt, "tools", "key-2.11.0-exe.jar")
    overflow_key_jar = args.overflow_key_jar or os.path.join(main_wt, "tools", "key-2.11.0-o-exe.jar")
    contract_order = args.contract_order or os.path.join(main_wt, "contract-order.txt")
    logback = args.logback or os.path.join(main_wt, "gradle", "disablelogging.xml")
    if not os.path.isfile(key_jar):
        raise SystemExit(f"KeY 2.11 jar not found: {key_jar} (pass --key-jar)")
    if not os.path.isfile(overflow_key_jar):
        raise SystemExit(
            f"KeY 2.11 overflow jar not found: {overflow_key_jar} (pass --overflow-key-jar)"
        )
    if not os.path.isfile(contract_order):
        raise SystemExit(f"contract-order.txt not found: {contract_order}")

    scratch = os.path.abspath(args.scratch)
    results_dir = os.path.abspath(args.results_dir or os.path.join(scratch, "replay-results"))
    logs_dir = os.path.join(scratch, "replay-logs")
    classes_dir = os.path.join(scratch, "classes")
    tmp_dir = os.path.join(scratch, "jtmp")
    os.makedirs(results_dir, exist_ok=True)
    os.makedirs(logs_dir, exist_ok=True)
    os.makedirs(tmp_dir, exist_ok=True)

    javac = derive_javac(args.java, args.javac)
    java_src = os.path.join(here, "ProofReplayDump.java")
    print(f"compiling {os.path.basename(java_src)} with {os.path.basename(key_jar)}...", file=sys.stderr)
    compile_driver(javac, key_jar, java_src, classes_dir)

    prepare_constructors(main_wt)
    proofs, key_basenames = discover_proofs(main_wt)
    if args.filter:
        proofs = [p for p in proofs if args.filter in p]
    plans = {
        i + 1: make_replay_plan(p, main_wt, key_basenames, scratch, i + 1)
        for i, p in enumerate(proofs)
    }
    print(f"proofs with userinteractions: {len(proofs)}", file=sys.stderr)

    ctx = {
        "java": args.java,
        "xmx": args.xmx,
        "logback": logback,
        "tmp_dir": tmp_dir,
        "contract_order": contract_order,
        "classes_dir": classes_dir,
        "key_jar": key_jar,
        "overflow_key_jar": overflow_key_jar,
        "main_worktree": main_wt,
        "results_dir": results_dir,
        "logs_dir": logs_dir,
        "timeout": args.timeout,
        "skip_existing": args.skip_existing,
        "plans": plans,
    }
    t0 = time.time()
    entries = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
        futs = [ex.submit(run_one, (i + 1, p), ctx) for i, p in enumerate(proofs)]
        done = 0
        for f in concurrent.futures.as_completed(futs):
            e = f.result()
            entries.append(e)
            done += 1
            if done % 10 == 0 or e["status"] != "ok":
                print(
                    f"{done}/{len(proofs)} {e['idx']:04d} {e['status']} "
                    f"[{e.get('variant')}] {e['seconds']:.1f}s {e['proof']}",
                    file=sys.stderr, flush=True,
                )
    entries.sort(key=lambda e: e["idx"])
    manifest_path = os.path.join(results_dir, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(entries, f, ensure_ascii=False, indent=2)
        f.write("\n")
    status_counts = collections.Counter(e["status"] for e in entries)
    elapsed = time.time() - t0
    print(
        f"replay done in {elapsed:.1f}s: {dict(status_counts)}; manifest {manifest_path}",
        file=sys.stderr,
    )
    failures = [e for e in entries if e["status"] != "ok"]
    for e in failures[:20]:
        print(
            f"FAIL {e['proof']}: {e['status']}: {str(e['error'])[:300]}",
            file=sys.stderr,
        )
    if len(failures) > 20:
        print(f"... and {len(failures) - 20} more failures", file=sys.stderr)

    if not args.no_update:
        cmd = [
            sys.executable,
            os.path.join(here, "extract_userinteractions.py"),
            "--repo", args.repo,
            "--ref", args.ref,
            "--out", args.out,
            "--replay-results-dir", results_dir,
        ]
        print("updating reports with extract_userinteractions.py ...", file=sys.stderr)
        res = subprocess.run(cmd)
        if res.returncode != 0:
            return res.returncode
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
