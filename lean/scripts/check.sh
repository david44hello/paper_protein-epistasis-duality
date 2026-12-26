#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json EpistasisDuality.lean RegistryChallenge.lean RegistrySolution.lean comparator.json CLAIM_MAP.tsv PrintAxioms.lean FROZEN_STATEMENTS_SHA256SUMS; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

sha256sum -c FROZEN_STATEMENTS_SHA256SUMS

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi

lake --no-cache build EpistasisDuality RegistrySolution
axioms_out="$(lake env lean PrintAxioms.lean)"
printf '%s\n' "$axioms_out"
axiom_lines="$(printf '%s\n' "$axioms_out" | grep "depends on axioms:" || true)"
count="$(printf '%s\n' "$axiom_lines" | grep -c "depends on axioms:" || true)"
if [[ "$count" -ne 12 ]]; then
    echo "FAIL: expected 12 axiom lines, found $count" >&2
    exit 1
fi
bad="$(printf '%s\n' "$axiom_lines" | grep -v "\[propext, Classical.choice, Quot.sound\]" || true)"
if [[ -n "$bad" ]]; then
    echo "FAIL: unexpected axioms detected:" >&2
    printf '%s\n' "$bad" >&2
    exit 1
fi
echo 'PASS Build, frozen statement checksums, and standard-axiom check (12/12).'
