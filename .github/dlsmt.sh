#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Download the SMT solvers used by KeY for CI runs.
# The script skips downloads when the solver binaries are already present.

set -euo pipefail

mkdir -p smt-solvers
cd smt-solvers

#################################################
echo "::group::{install z3}"
echo "Check for Z3, if present skip installation"

if find . -path '*/bin/z3' -type f | grep -q .; then
  echo "::notice::{Z3 found. Caching works! Skip installation}"
else
  echo "Download Z3"
  wget 'https://github.com/Z3Prover/z3/releases/download/z3-4.12.2/z3-4.12.2-x64-glibc-2.31.zip'
  unzip -n z3*.zip
  rm -f z3-*.zip
fi

Z3=$(find "$PWD" -path '*/bin/z3' -type f | head -n 1)
chmod u+x "$Z3"
echo "Z3 added to path: $Z3"
echo "$(dirname "$Z3")" >> "$GITHUB_PATH"

echo "::endgroup::"
#################################################

#################################################
echo "::group::{install cvc5}"
if find . -path '*/bin/cvc5' -type f | grep -q .; then
  echo "::notice::{CVC5 found. Caching works! Skip installation}"
else
  echo "Install CVC5"
  gh release download --skip-existing -p 'cvc5-Linux-x86_64-static.zip' -R cvc5/cvc5
  unzip -n cvc5-Linux-x86_64-static.zip
  rm -f cvc5-Linux-x86_64-static.zip
fi

CVC5=$(find "$PWD" -path '*/bin/cvc5' -type f | head -n 1)
chmod u+x "$CVC5"
echo "CVC5 installed and added to path: $CVC5"
echo "$(dirname "$CVC5")" >> "$GITHUB_PATH"

echo "::endgroup::"
#################################################

echo "::group::{check installation/versions}"
"$Z3" -version
"$CVC5" --version
echo "::endgroup::"
