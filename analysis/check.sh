#!/bin/sh
# Run inside an already prepared Lean 4.10 / mathlib 4.10 environment.
set -eu
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.10.0,'
: "${LEAN_PATH:?Provide a built mathlib v4.10.0 on LEAN_PATH}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$LEAN_PATH"
lean -DwarningAsError=true -o "$work/ChiSquare.olean" ChiSquare.lean
for m in GammaBridge ArcBridge IntegralBridge; do
  lean -DwarningAsError=true -o "$work/$m.olean" "analysis/$m.lean"
done
lean -DwarningAsError=true analysis/BridgeTests.lean > "$work/test" || { cat "$work/test" >&2; exit 1; }
allowed='depends on axioms: [propext, Classical.choice, Quot.sound]'
for m in series_limit arc_limit pair_limit integral_enclosure real_band; do
  grep -Fxq "'ScienceLib.ChiSquare.Analysis.$m' $allowed" "$work/test"
done
grep -Fxq "'interaction' $allowed" "$work/test"
# Reuse the exact kernel of the generated evidence. Do not load its names twice.
sh science.sh prove --series examples/audit/Bustabad.sci > "$work/Proof.lean"
bytes=$(wc -c < ChiSquare.lean)
cmp -n "$bytes" ChiSquare.lean "$work/Proof.lean"
# Replay the generated theorems with the project kernel imported by the bridge.
printf '%s\n' 'import IntegralBridge' > "$work/Replay.lean"
tail -c "+$((bytes+1))" "$work/Proof.lean" >> "$work/Replay.lean"
awk '
  BEGIN {print "open ScienceLib.ChiSquare.Analysis"}
  /^theorem check_[0-9]+ : Certified / {
    if (NF != 13 || $10 != ":=" || $11 != "certified") exit 1
    for (i=5;i<=9;i++) if ($i !~ /^[0-9]+$/) exit 1
    print "theorem real_" $2 " (W : ℝ) (a : ((" $5 " - " $6 " : ℕ) : ℝ) / 1000000 ≤ W)"
    print "    (b : W ≤ ((" $5 " + " $6 " : ℕ) : ℝ) / 1000000) :"
    print "    (" $8 ":ℝ)/1000000 ≤ survival " $7 " W ∧ survival " $7 " W ≤ (" $9 ":ℝ)/1000000 :="
    print "  real_band SeriesEvidence." $2 ".1 a b"
    print "#print axioms real_" $2
    n++
  }
  END {if (n != 14) exit 1}' "$work/Proof.lean" >> "$work/Replay.lean"
lean -DwarningAsError=true "$work/Replay.lean" > "$work/checked" || { cat "$work/checked" >&2; exit 1; }
test "$(grep -c "^'real_check_[0-9]*' depends" "$work/checked")" -eq 14
test "$(grep "^'real_check_" "$work/checked" | grep -Fc "$allowed")" -eq 14
printf '%s\n' 'PASS: analytic bridge, explicit axiom lists and 14 real-valued enclosures.'
