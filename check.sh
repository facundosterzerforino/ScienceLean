#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean -o "$work/Statistics.olean" Statistics.lean
lean -o $work/ScienceLean.olean ScienceLean.lean
lean Tests.lean
lean -o "$work/Kinematics.olean" Kinematics.lean
lean KinematicsTests.lean
lean -o "$work/Conservation.olean" Conservation.lean
lean -o "$work/Bounds.olean" Bounds.lean
lean -o "$work/Laws.olean" Laws.lean
lean -o "$work/PaperStats.olean" PaperStats.lean
lean -o "$work/ChiSquare.olean" ChiSquare.lean
lean -DwarningAsError=true -o "$work/Quantile.olean" Quantile.lean
lean -DwarningAsError=true QuantileTests.lean > "$work/quantile.log" || { cat "$work/quantile.log" >&2; exit 1; }
for lemma in quantileSound quantileDomain; do
  grep -Fxq "'ScienceLib.ChiSquare.$lemma' depends on axioms: [propext, Quot.sound]" "$work/quantile.log" || { cat "$work/quantile.log" >&2; exit 1; }
done
lean -o "$work/ScienceLib.olean" ScienceLib.lean
lean GreekTests.lean
lean LawsTests.lean
lean BoundsTests.lean
lean ConservationTests.lean
lean GraphTests.lean
lean -o $work/Network.olean Network.lean
lean NetworkTests.lean
lean Demo.lean
lean -o $work/Discovery.olean Discovery.lean
lean -o $work/Quantities.olean Quantities.lean
lean -o $work/Elementary.olean Elementary.lean
lean -o $work/Symbolic.olean Symbolic.lean
lean -o "$work/Paper.olean" Paper.lean
lean -o $work/Language.olean Language.lean
lean LanguageTests.lean
lean ChiSquareTests.lean > "$work/chi.log" || { cat "$work/chi.log" >&2; exit 1; }
for lemma in seriesBracket boxSound certifySound encloseSound positiveDen tailCutSound certified sideSound encloseDomain encloseTotal encloseTight; do
  grep -Fxq "'ScienceLib.ChiSquare.$lemma' depends on axioms: [propext, Quot.sound]" "$work/chi.log" || { cat "$work/chi.log" >&2; exit 1; }
done
lean PaperTests.lean
sh science.sh audit --series examples/audit/Bustabad.sci > "$work/series.log"
grep -Fxq 'T6_Wald: printed significant 7/7; series significant 3, not significant 4, unresolved 0' "$work/series.log"
test "$(grep -c 'threshold conflict; printed p disjoint' "$work/series.log")" -eq 4
grep -Fq 'point p=[0.078355,0.078356]; band p=[0.077874,0.078836]' "$work/series.log"
grep -Fq '42 checks; 14 series enclosures' "$work/series.log"
sh science.sh prove --series examples/audit/Bustabad.sci > "$work/Tails.lean"
if grep -Eq 'critical95|tailApprox|def cuts|^import (Paper|ChiSquare)' "$work/Tails.lean"; then exit 1; fi
LEAN_PATH= lean "$work/Tails.lean" > "$work/tails.ok"
# A value from the published table is not a valid mathematical witness.
awk '/^theorem check_/ {sub("5093000 0 2 78355 78356", "5093000 0 2 23500 24500")} {print}' "$work/Tails.lean" > "$work/BadTail.lean"
bad=$(awk '/^theorem check_.*5093000 0 2 23500 24500/ {print $2}' "$work/BadTail.lean")
test -n "$bad"
if LEAN_PATH= lean "$work/BadTail.lean" > "$work/tails.bad" 2>&1; then exit 1; fi
grep -q 'error:' "$work/tails.bad"
grep -q "SeriesEvidence.$bad'.*sorryAx" "$work/tails.bad"
grep -q "SeriesEvidence.check_42'.*does not depend on any axioms" "$work/tails.bad"
printf '%s\n' 'Series certificate and altered-tail rejection passed.'
# Do not silently accept a new axiom, an admitted proof or a native decision.
lean FormalTests.lean > "$work/formal.log" || { cat "$work/formal.log" >&2; exit 1; }
for lemma in countPartition countSpec countMonotone majoritySpec includesOneSpec excludesOneSpec halfWidthSound tallyPartition aboveSound pSideSound waldSound rootSound floorSound ceilSound outwardSound digitsSound parseDecimalSound parseProbabilitySound decimalAccepted probabilityAccepted printedCovers printedWaldSound; do
  grep -Eq "[.]$lemma' (does not depend on any axioms|depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\])$" "$work/formal.log" || { cat "$work/formal.log" >&2; exit 1; }
done
printf '%s\n' 'Checked 22 general arithmetic and decision theorems.'
sh science.sh audit --exact examples/audit/Bustabad.sci > "$work/exact.audit"
grep -Fxq 'T6_Wald/triple: Wald 5.737 df=3 p=0.017; threshold conflict' "$work/exact.audit"
grep -Fxq 'T3_XbaI_FtM_XX: significant 3/5; claimed 4; conflict' "$work/exact.audit"
grep -Fxq 'Lean: 28 exact checks verified; no numerical estimates requested.' "$work/exact.audit"
if grep -Eq 'approx|check df=|numeric mismatch' "$work/exact.audit"; then exit 1; fi
test "$(sh science.sh audit examples/audit/Bustabad.sci)" = "T3_XbaI_FtM_XX/aditivo: marked significant; p=0.093 > 0.05; conflict
T3_XbaI_FtM_XX/aditivo: OR 0.72; CI [0.50,1.06] includes 1
T3_XbaI_FtM_XX: significant 3/5; claimed 4; conflict
T4_XbaI_MtF_XY: significant 2/5; claimed majority; conflict
T6_Wald/TA: Wald 4.454 df=1 p=0.035; threshold consistent; approx p=0.035
T6_Wald/PvuII: Wald 4.626 df=1 p=0.031; threshold consistent; approx p=0.031
T6_Wald/XbaI: Wald 6.998 df=1 p=0.008; threshold consistent; approx p=0.008
T6_Wald/TA_PvuII: Wald 5.093 df=2 p=0.024; threshold conflict; approx p=0.078; check df=1
T6_Wald/TA_XbaI: Wald 4.487 df=2 p=0.034; threshold conflict; approx p=0.106; check df=1
T6_Wald/XbaI_PvuII: Wald 5.203 df=2 p=0.023; threshold conflict; approx p=0.074; check df=1
T6_Wald/triple: Wald 5.737 df=3 p=0.017; threshold conflict; approx p=0.125; check df=1
T6_Wald: reported significant 7/7; Wald above 3, below 4, unresolved 0
Lean: 28 exact checks verified; numeric p estimates not certified."
test "$(sh science.sh audit examples/audit/Control.sci)" = "Battery: significant 2/3; claimed majority; consistent
Lean: 4 exact checks verified; numeric p estimates not certified."
lean --run Main.lean -- examples/audit/Alternative.sci > "$work/alt.log"
if grep -q 'conflict' "$work/alt.log"; then exit 1; fi
grep -Fq 'Wald above 7, below 0, unresolved 0' "$work/alt.log"
lean --run Main.lean -- prove examples/audit/Bustabad.sci > "$work/PaperProof.lean"
LEAN_PATH= lean "$work/PaperProof.lean" > "$work/positive"
# Verify that the exported program agrees with the proved implementation.
cp "$work/PaperProof.lean" "$work/Evidence.lean"
(cd "$work" && LEAN_PATH= lean -o Evidence.olean Evidence.lean > link.build)
lean AuditLink.lean > "$work/link.log" || { cat "$work/link.log" >&2; exit 1; }
for lemma in linkCount linkTotals linkDecision linkCut; do
  grep -Fxq "'$lemma' does not depend on any axioms" "$work/link.log"
done
# Flip only the comparison for the first p; do not accept unrelated errors.
awk '/^theorem audit_1 :/ {sub("8200 ≤ 50000", "8200 > 50000")} {print}' "$work/PaperProof.lean" > "$work/Tampered.lean"
grep -Fq 'theorem audit_1 : 8200 > 50000' "$work/Tampered.lean"
if LEAN_PATH= lean "$work/Tampered.lean" > "$work/negative" 2>&1; then exit 1; fi
grep -q 'error:' "$work/negative"
grep -q 'audit_1.*sorryAx' "$work/negative"
grep -q 'audit_28.*does not depend on any axioms' "$work/negative"
printf '%s\n' 'Checked paper audit, control, alternative, and rejection of flipped comparison.'
lean BlindTests.lean
blind=benchmark/blind
lean --run Main.lean -- freeze "$blind/train.sci" > "$work/frozen"
lean --run Main.lean -- predict "$work/frozen" "$blind/queries.txt" > "$work/predictions"
test "$(cat "$work/predictions")" = "A 9 3 -> 3
B 7 2 -> 7/2
C 4 0 -> undefined"
test "$(lean --run Main.lean -- judge "$work/frozen" "$blind/queries.txt" "$work/predictions" "$blind/answers.txt")" = "A: compatible
B: conflict
C: undefined
total 3; compatible 1; conflicts 1; undefined 1; no refit"
# If the key were opened prematurely this would instead report a missing file.
if lean --run Main.lean -- judge "$work/frozen" "$blind/queries.txt" "$work/frozen" "$work/absent" > "$work/blind.err" 2>&1; then exit 1; fi
grep -Fq 'prediction replay mismatch' "$work/blind.err"
lean DiscoveryTests.lean
lean SymbolicTests.lean
lean -o "$work/Guarded.olean" Guarded.lean
lean GuardedTests.lean > "$work/guards.audit" || { cat "$work/guards.audit"; exit 1; }
for lemma in cancelFactor divideQuotient innerPole; do
  grep -Fq "Guarded.$lemma'" "$work/guards.audit"
done
if grep -Eq 'sorryAx|ofReduceBool' "$work/guards.audit"; then exit 1; fi
lean DeepTests.lean
lean ElementaryTests.lean
test "$(lean --run Main.lean -- elementary.sci)" = "sqrt: enclosure [1414213562,1414213563] * 1e-9 m
exp: enclosure [2718281828,2718281829] * 1e-9 1
log: enclosure [-693147181,-693147180] * 1e-9 1
sin: enclosure [-841470985,-841470984] * 1e-9 1
cos: enclosure [540302305,540302306] * 1e-9 1"
test "$(lean --run Main.lean -- deep.sci)" = "search: 2565/50000 attempts; ops <= 4
minimum cost 5; 1 candidate(s)
y = 2 * (x * (x * (x * (x * x))))
holdout: predicted 2048 1; compatible"
lean PlanTests.lean
lean ScoreTests.lean
test "$(lean --run Main.lean -- score scoring.sci)" = "selection n=2; MSE in m^2
left: 1/2
right: 5/2
selected: left; fit MSE 0
test n=2; MSE 5; MAE 2 m; test minus selection MSE 9/2
warning: test error increased; possible overfit or shift"
lean ProductBoundsTests.lean
test "$(lean --run Main.lean -- plan planning.sci)" = "best: left = 4 m, right = 7 m; separated 1/1 pairs; minimum positive gap 2 m
left: [7/2,9/2] m
right: [13/2,15/2] m"
lean MemoryTests.lean
lean KnowledgeTests.lean
lean CertificateTests.lean
verify_certificate() {
  lean --run Main.lean -- prove "$1" > "$work/$2.lean"
  LEAN_PATH= lean "$work/$2.lean" > "$work/$2.audit" || { grep 'error' "$work/$2.audit"; exit 1; }
  grep -q 'model_spec' "$work/$2.audit"
  grep -q 'holdout_ok' "$work/$2.audit"
  if grep -Eq 'sorryAx|ofReduceBool' "$work/$2.audit"; then exit 1; fi
}
verify_certificate symbolic.sci Triangle
verify_certificate examples/knowledge/speed.sci Speed
verify_certificate examples/certificates/difference.sci Difference
verify_certificate examples/certificates/mixed.sci Mixed
verify_certificate deep.sci Fifth
for name in Triangle Speed Difference Fifth; do
  grep -q 'scale_num' "$work/$name.audit"
  grep -q 'scale_den' "$work/$name.audit"
done
grep -q 'fit_3_ok' "$work/Triangle.audit"
if grep -q 'scale_num' "$work/Mixed.audit"; then exit 1; fi
for mutation in holdout scale; do
  lean --run CertificateTests.lean -- "$mutation" "$work/Triangle.lean" > "$work/Invalid.lean"
  if LEAN_PATH= lean "$work/Invalid.lean" > "$work/log" 2>&1; then exit 1; fi
  grep -q 'error:' "$work/log"
  grep -q "${mutation}_.*sorryAx" "$work/log"
done
printf '%s\n' 'Five standalone certificates checked; two invalid proofs rejected.'
test "$(lean --run Main.lean -- network examples/knowledge/work.sci examples/knowledge/power.sci examples/knowledge/force.sci examples/knowledge/speed.sci examples/knowledge/conflict.sci examples/knowledge/enclosure.sci)" = "Force: force = (accel * mass) N; uses [-]; conflict
Speed: speed = (distance / time) m/s; uses [-]; supported
Power: power = (@force * @speed) W; uses [Force, Speed]; review: Force
Work: work = (@power * time) J; uses [Power]; review: Power
Force: predicted 12 N; observed 13 N; conflict
Work: enclosure [27,169] J"
lean --run Main.lean -- remember symbolic.sci > "$work/triangle.mem"
test "$(lean --run Main.lean -- reuse "$work/triangle.mem" prism.sci)" = "assumed Triangle: @area = 1/2 * (base * height) m²; 3 fit, 1 holdout; error 0 m²
minimum cost 1; 1 candidate(s)
volume = (@area * length)
holdout: predicted 60 m³; compatible"
if lean --run Main.lean -- reuse symbolic.sci prism.sci > "$work/invalid" 2>&1; then exit 1; fi
grep -q 'expected a symbolic science model' "$work/invalid"
test "$(lean --run Main.lean -- symbolic.sci)" = "minimum cost 2; 1 candidate(s)
area = 1/2 * (base * height)
holdout: predicted 21/2 m²; compatible"
test "$(lean --run Main.lean -- hypotheses.sci)" = "fit: 6 of 6 powers
probe time = 1/4 s: separated pairs = 13; read 5/16 m; 2 remain
probe time = 3/2 s: separated pairs = 1; read 45/4 m; 1 remain
candidate: distance = k * time^2; k = [43/9,47/9] m/s²
holdout: compatible (1 of 1); no refit"
test "$(lean --run Main.lean -- design.sci)" = "t2 = 1 s^2
factor = 36 m^2·s^-2
proposed = 36 m/s²
reference = 36 m/s²
best of 5: radius = 2 m; proposed [17,19] vs reference [8,10] m/s²; gap 7 m/s²"
test "$(sh science.sh counterexample.sci)" = "t2 = 1 s^2
factor = 36 m^2·s^-2
proposed = 36 m/s²
reference = 36 m/s²
counterexample at radius = 2 m: proposed = 18 m/s² vs reference = 9 m/s²"
test "$(sh science.sh theories.sci)" = "inputPower = 24 W
thrust = 6 N
mechanical = 30 W
supplied = 24 J
delivered = 30 J
motor: missing supply >= 6 J"
test "$(sh science.sh balances.sci)" = "cycle: missing supply >= 6/5 J
watershed: missing sink >= 6 m³
population: compatible"
test "$(sh science.sh --version)" = "ScienceLean 1.0.0"
test "$(sh science.sh circuit.sci)" = "power = 24 W
energy = 120 J
energy: within"
printf '%s\n' 'science Bad where' 'input x := 1 m' 'input t := 0 s' 'derive speed := x / t' > "$work/bad.sci"
if sh science.sh "$work/bad.sci" > "$work/log" 2>&1; then exit 1; fi
grep -q 'division by zero' "$work/log"
test "$(sh science.sh review sample.txt sample.draft)" = "DRAFT: check meaning and assumptions manually
distance = 12 m
distance: within"
printf '%s\n' 'ScienceLean checks passed.'
