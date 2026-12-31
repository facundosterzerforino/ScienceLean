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
lean -DwarningAsError=true -o "$work/Quantile.olean" Quantile.lean
lean -DwarningAsError=true -o "$work/PaperStats.olean" PaperStats.lean
for m in GammaBridge ArcBridge IntegralBridge QuantileBridge; do
  lean -DwarningAsError=true -o "$work/$m.olean" "analysis/$m.lean"
done
lean -DwarningAsError=true analysis/BridgeTests.lean > "$work/test" || { cat "$work/test" >&2; exit 1; }
allowed='depends on axioms: [propext, Classical.choice, Quot.sound]'
for m in series_limit arc_limit pair_limit integral_enclosure real_band real_total real_side real_disjoint; do
  grep -Fxq "'ScienceLib.ChiSquare.Analysis.$m' $allowed" "$work/test"
done
grep -Fxq "'interaction' $allowed" "$work/test"
lean -DwarningAsError=true analysis/QuantileTests.lean > "$work/cuts" || { cat "$work/cuts" >&2; exit 1; }
for m in real_quantile real_critical survival_strict critical95_correct above95_real valLe cutVal cdfBounds; do
  grep -Fxq "'ScienceLib.ChiSquare.Analysis.$m' $allowed" "$work/cuts" || { cat "$work/cuts" >&2; exit 1; }
done
printf '%s\n' 'PASS: unique real chi-square quantiles, all ten critical95 bands and definite decisions.'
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
    band=$2; w=$5; h=$6; df=$7; lo=$8; hi=$9
    n++
  }
  # A comparison follows the band, not the exact-point certificate.
  # Use its checked disjunction, never a re-computed numeric verdict.
  /^theorem check_[0-9]+ : compareP / {
    if (band == "" || $5 != lo || $6 != hi || h == 0) exit 1
    if ($7 !~ /^[0-9]+$/ || $8 !~ /^[0-9]+$/) exit 1
    if ($0 !~ /¬/) {
      print "theorem mismatch_" $2 " (W P : ℝ) (a : ((" w " - " h " : ℕ) : ℝ) / 1000000 ≤ W)"
      print "    (b : W ≤ ((" w " + " h " : ℕ) : ℝ) / 1000000)"
      print "    (c : ((" $7 " - " $8 " : ℕ) : ℝ) / 1000000 ≤ P)"
      print "    (e : P ≤ ((" $7 " + " $8 " : ℕ) : ℝ) / 1000000) : survival " df " W ≠ P :="
      print "  real_disjoint (p := " $7 ") (r := " $8 ") SeriesEvidence." band ".1 SeriesEvidence." $2 ".2.2 a b c e"
      print "#print axioms mismatch_" $2
      gaps++
    }
    band=""; rows++
  }
  END {if (n != 14 || rows != 7 || gaps != 4) exit 1}' "$work/Proof.lean" >> "$work/Replay.lean"
lean -DwarningAsError=true "$work/Replay.lean" > "$work/checked" || { cat "$work/checked" >&2; exit 1; }
test "$(grep -c "^'real_check_[0-9]*' depends" "$work/checked")" -eq 14
test "$(grep "^'real_check_" "$work/checked" | grep -Fc "$allowed")" -eq 14
test "$(grep "^'mismatch_check_" "$work/checked" | grep -Fc "$allowed")" -eq 4
printf '%s\n' 'PASS: analytic bridge, explicit axiom lists, 14 real enclosures and 4 disjoint pairs.'
