#!/usr/bin/env python3
r"""Replay KeY proof files with the headless key-cli.

The script replaces the legacy key-citool CheckerKt invocations.  It finds
proof files below --proof-dir, optionally filters them by canonical contract
name (--include-contracts / --forbid-contracts), and runs
`key-cli replay` for each proof from the proof's own directory so that the
relative \javaSource path embedded in the proof resolves correctly.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
from pathlib import Path

CONTRACT_RE = re.compile(r'"contract"\s*:\s*"([^"]+)"')


def read_list(path: Path) -> set[str]:
    entries: set[str] = set()
    with path.open(encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if line and not line.startswith("#"):
                entries.add(line)
    return entries


def proof_contract(proof: Path) -> str | None:
    try:
        text = proof.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return None
    match = CONTRACT_RE.search(text[:300_000])
    return match.group(1) if match else None


def replay_one(
    proof: Path,
    proof_arg: str,
    *,
    root: Path,
    java: str,
    jar: str,
    contract_order: str,
) -> tuple[Path, int, str]:
    cmd = [
        java,
        f"-Dkey.contractOrder={contract_order}",
        "-jar",
        jar,
        "replay",
        proof_arg,
    ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        return proof, proc.returncode, proc.stdout
    except OSError as exc:
        return proof, 127, f"failed to execute {' '.join(cmd)}: {exc}\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--key-jar", required=True, help="path to the key-cli jar")
    parser.add_argument(
        "--proof-dir", required=True, help="directory containing .proof files"
    )
    parser.add_argument(
        "--contract-order",
        default="contract-order.txt",
        help="path to the KeY contract-order file",
    )
    parser.add_argument(
        "--include-contracts",
        action="append",
        default=[],
        metavar="FILE",
        help="only replay proofs whose contract is listed in FILE (repeatable)",
    )
    parser.add_argument(
        "--forbid-contracts",
        action="append",
        default=[],
        metavar="FILE",
        help="skip proofs whose contract is listed in FILE (repeatable)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=int(os.environ.get("JOBS", "1")),
        help="number of proof replays to run in parallel (default: $JOBS or 1)",
    )
    parser.add_argument(
        "--java", default=os.environ.get("JAVA", "java"), help="java executable"
    )
    parser.add_argument(
        "-v", "--verbose", action="store_true", help="print every replay result"
    )
    args = parser.parse_args(argv)

    cwd = Path.cwd().resolve()
    root = cwd
    jar = (root / args.key_jar).resolve()
    proof_dir = (root / args.proof_dir).resolve()
    contract_order = (root / args.contract_order).resolve()

    if not jar.is_file():
        print(f"error: key-cli jar not found: {jar}", file=sys.stderr)
        return 2
    if not proof_dir.is_dir():
        print(f"error: proof directory not found: {proof_dir}", file=sys.stderr)
        return 2
    if not contract_order.is_file():
        print(f"error: contract order file not found: {contract_order}", file=sys.stderr)
        return 2

    includes: set[str] = set()
    for entry in args.include_contracts:
        includes |= read_list((root / entry).resolve())
    forbids: set[str] = set()
    for entry in args.forbid_contracts:
        forbids |= read_list((root / entry).resolve())

    proofs = sorted(proof_dir.rglob("*.proof"))
    by_contract: list[tuple[Path, str | None]] = [
        (p, proof_contract(p)) for p in proofs
    ]

    selected: list[Path] = []
    present_contracts: set[str] = set()
    for proof, contract in by_contract:
        if contract is not None:
            present_contracts.add(contract)
        if includes and (contract is None or contract not in includes):
            continue
        if contract is not None and contract in forbids:
            continue
        selected.append(proof)

    missing = sorted(includes - present_contracts) if includes else []
    if missing:
        print(
            f"note: {len(missing)} contract(s) from include list have no proof file "
            f"under {proof_dir}",
            flush=True,
        )

    total = len(selected)
    print(f"Replaying {total} proof(s) from {proof_dir} using {jar.name}", flush=True)
    if total == 0:
        return 0

    jobs = max(1, args.jobs)
    failures: list[tuple[Path, int, str]] = []
    completed = 0

    def run(proof: Path):
        return replay_one(
            proof,
            str(proof.relative_to(root)),
            root=root,
            java=args.java,
            jar=str(jar),
            contract_order=str(contract_order),
        )

    if jobs == 1:
        results = (run(proof) for proof in selected)
        pool = None
    else:
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
        results = pool.map(run, selected)

    try:
        for proof, returncode, output in results:
            completed += 1
            rel = proof.relative_to(root)
            if returncode == 0:
                if args.verbose:
                    print(f"[{completed}/{total}] PASS {rel}", flush=True)
            else:
                print(f"[{completed}/{total}] FAIL {rel}", flush=True)
                failures.append((proof, returncode, output))
    finally:
        if pool is not None:
            pool.shutdown(wait=True)

    if failures:
        print(f"\n{len(failures)} proof replay(s) failed:", flush=True)
        for proof, returncode, output in failures:
            print(f"\n--- FAIL {proof.relative_to(root)} (exit {returncode}) ---")
            text = output.strip()
            if text:
                print(text)
        return 1

    print(f"All {total} proof replay(s) passed.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
