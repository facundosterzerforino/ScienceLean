# Table-free Wald audits

```sh
sh science.sh audit --series examples/audit/Bustabad.sci
sh science.sh prove --series examples/audit/Bustabad.sci > Series.lean
LEAN_PATH= lean Series.lean
```

`audit --series` snapshots the `.sci`, embeds `ChiSquare.lean` into the evidence and checks it without project imports before printing the report. `prove --series` only exports. The original `audit` and `audit --exact` remain separate table-based modes. The new path does not call `critical95` or `tailApprox`. There is no fallback to either. The CLI accepts integer df 1–10, alpha strictly between 0 and 1, and a nonnegative statistic with the entire outward rounding band at most 40. The band clips at zero. Thus a printed `40.000` cannot be certified in this mode even though the point 40 is allowed by the library.

Each row has two enclosures in millionths. The first takes the printed statistic literally; the second covers all rational inputs in the closed band obtained assuming nearest rounding. The second can be much wider than the first: it also bounds repeated uses of a variable independently. Neither interval is a confidence interval. Equality at the upper endpoint counts under the inclusive threshold. A band crossing alpha or an ambiguous printed p makes the threshold decision unresolved. A disjoint interval rules out the printed p under the assumed test and rounding, even if the two numbers are on the same side of alpha. Overlap is not confirmation. Table claims about printed p still count the original decimals.

## Specification and proof boundary

The analytic interpretation is the upper chi-square tail with d degrees of freedom at W: one minus the regularized lower incomplete gamma at (d/2,W/2).[1] Using the positive incomplete gamma expansion and the gamma/double-factorial identity gives the following squared-CDF specification.[2][3]

```text
S_d(W) = 1 + r_0 + r_0 r_1 + ...       r_j = W / (d + 2j + 2)
F_d(W)^2 = W^d S_d(W)^2 / ((d!!)^2 S_0(W)^2 C_d)
C_even = 1;   C_odd = (3/2) A
A = 1 + a_0 + a_0 a_1 + ...           a_j = (2j+1)^2 / (4(2j+2)(2j+3))
```

Here S_0 is the exponential series at W/2. The odd constant uses the arcsine series at 1/2: A = 2 arcsin(1/2), so the constant is pi/2 without a floating-point value of pi.[4]

**What Lean proves.** `pairAt` implements the numerator and denominator for a common finite truncation of these series using nonnegative fractions. Inputs and output probes are in millionths. `positiveDen` excludes zero denominators. `seriesBracket` bounds every continuation of a Horner expansion by replacing the rest with 1 and 2 once all successive ratios are at most 1/2. `arcSmall` and `stepSmall` establish that condition at depth 72. `boxSound` propagates the bounds over the whole input interval. `verify` uses cross-products against squared complementary probabilities; it rechecks the proposed interval independently of the search proof.

`TailAbove` defines a lower cut: a nonnegative rational t is below the series tail if some strictly larger rational s up to one has all sufficiently late squared CDF truncations at most (1-s)^2. `Certified` proves the bounds on all sufficiently late truncations and inclusion of every probe below the lower endpoint, and excludes the upper endpoint. `sideSound` connects a decided threshold to this cut. Generated point and band theorems use `certified (by decide)`; the verification gate allows the Lean logical dependencies `propext` and `Quot.sound` but neither admitted proofs nor native decision axioms.

## Totality and resolution of the executable search

`encloseDomain` proves that `enclose w h d` returns a pair **if and only if** `1 ≤ d ≤ 10` and `w+h ≤ 40000000`, with natural numbers in millionths. `encloseTotal` supplies a `Certified` witness for the returned pair. This concerns the library function, not parsing or I/O. The lower input endpoint is clipped at zero. A band ending exactly at 40 is admissible; a band extending one tick farther is not.

The two searches use decreasing predicates, one on the tail and one on its complement. At most 20 bisections suffice because `1000001 ≤ 2^20`. Zero is an unconditional lower bound even when the lower test rejects every probe. A common finite truncation with a positive denominator proves that the two bounds cannot cross. No fallback interval or endpoint sorting is needed.

`encloseTight` proves that if the function returns `[l,u]`, any other `[a,b]` accepted by `verify` for the same input satisfies `a ≤ l` and `u ≤ b`. This is optimality for the **fixed box, depth and millionth grid**. A different enclosure method may improve the result. In particular, totality does not require that a band settle a threshold decision.

## Upper-tail quantiles and the 5% table

`ScienceLib.ChiSquare.quantile d a` in `Quantile.lean` asks for the statistic at which the upper tail equals `a / 1000000`. This is a library API, not a new `.sci` command. Both output endpoints are statistic millionths. For example:

```lean
import Quantile
open ScienceLib.ChiSquare
#guard quantile 2 50000 == some (5991464,5991465)
#guard quantile 2 10000 == some (9210340,9210341)
#guard (quantile 10 1).isNone
```

`quantileDomain` characterizes when a result exists: df 1–10, `0 < a < 1000000`, and strict endpoint checks bracketing the target at 0 and 40. Failure to bracket is not a claim that no quantile exists outside the search range. The search uses at most 26 bisections. It compares the **unrounded** series bounds against the squared CDF target. If neither strict comparison succeeds at a midpoint, the current bracket is kept. A one-tick result is not guaranteed for every input. `quantileSound` proves that the returned bracket passes `checkCritical`, including both strict endpoint tests.

In `analysis/QuantileBridge.lean`, `real_critical` and `real_quantile` show that the open interval contains the unique nonnegative real solution. The proof bounds the limit using the fixed rational box before applying the strict comparisons. Continuity gives existence; strict decrease of the integral tail gives uniqueness.

`critical95_correct` checks all ten actual `PaperStats.critical95` entries against the integral at the edges of their half-thousandth rounding bands. `above95_real` then proves the meaning of every definite `above` decision at 5% for every real statistic in its band, even above 40. The 40 limit applies to the inverse search, not that comparison. The ordinary table CLI still looks up the values; the separate analysis check proves them. This does not validate a study's choice of test or df.

## Analytic bridge (optional mathlib verification)

`analysis/GammaBridge.lean` interprets the runtime fractions in the reals. `series_error` gives a factorial remainder bound, and `series_limit` identifies the limit using the incomplete-gamma recurrence.[5][6] The proof uses mathlib's `Complex.partialGamma_add_one` transported to real integrals.[7] It handles the zero statistic and the exponential denominator separately.

`analysis/ArcBridge.lean` proves `arc_limit` by twice bounding the error of a sine-parametrized polynomial on [0,π/6]. It identifies the actual `arc` truncations with twice that polynomial at π/6. `analysis/IntegralBridge.lean` combines both limits and proves the double-factorial normalization by induction. For every positive integer d and any input `x : Q`, `pair_limit` says the actual `pairAt` ratio tends to the square of the normalized lower gamma integral. `integral_enclosure` transfers the inequalities from `Encloses` to this limit. `real_band` uses monotonicity to cover every real W between the two rational endpoints, including irrational inputs:

```text
Encloses w h d l u,   max(0,w-h)/10^6 ≤ W ≤ (w+h)/10^6
⇒ l/10^6 ≤ 1 − γ(d/2,W/2)/Γ(d/2) ≤ u/10^6
```

This proves the bounds for the usual chi-square survival function.[1] The proof uses `Encloses` directly, not an equivalence for every possible `TailAbove` probe. The theorem `real_total` gives one returned interval valid for every real statistic in the band. `real_side` proves each definite threshold side for the integral (equality counts as significant). `real_disjoint` excludes equality for all pairs of real inputs in the two separated rounding bands. The optional check applies it to all four disjoint rows in the fixture using the emitted inequalities. None of this proves that a given Wald model is appropriate or that the source PDF and display were transcribed correctly. No model-specific assumption enters the integral proof.

### Reproduce with Lean 4.10.0

The ordinary CLI and `verify.sh` still need no mathlib. In a Linux environment with a separate mathlib4 v4.10.0 checkout and its manifest dependencies built (or the matching cache installed), run the following from the ScienceLean root. Set `ML` to the absolute mathlib checkout path. The check works offline and writes build products to a fresh temporary directory.

```sh
export LEAN_PATH="$ML/.lake/build/lib"
for dep in "$ML"/.lake/packages/*; do
  if [ -d "$dep/.lake/build/lib" ]; then LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib"; fi
done
sh analysis/check.sh
```

The check requires the standard Lean dependencies `propext`, `Classical.choice`, `Quot.sound` for the real-analysis proofs. It compares the kernel embedded in `prove --series` with `ChiSquare.lean` byte for byte, replays the generated theorems against the imported module, and applies `real_band` to each of the 14 point/band enclosures in the Bustabad regression. The exported standalone certificate still checks only the rational stage; this additional check is not executed by `audit --series`.

## Regression tests

`sh verify.sh` audits the fixture and rejects an altered interval for the 5.093 row while checking an unaffected theorem. `python -E -B benchmark/series.py` checks 810 points and both band endpoints against a separate floating-point recurrence based on erfc and exp, including two negative controls. The benchmark is a regression check, not the mathematical proof.

## Sources

[1] https://www.itl.nist.gov/div898/handbook/eda/section3/eda3666.htm — NIST e-Handbook: Chi-Square Distribution
[2] https://dlmf.nist.gov/8.7 — NIST DLMF: Incomplete gamma, series (8.7.1)
[3] https://dlmf.nist.gov/5.4 — NIST DLMF: Double factorial (5.4.2)
[4] https://dlmf.nist.gov/4.24 — NIST DLMF: Arcsine series (4.24.1)
[5] https://dlmf.nist.gov/8.8 — Incomplete gamma recurrence
[6] https://dlmf.nist.gov/8.2 — Incomplete gamma definition
[7] https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.10.0/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean — Mathlib Gamma in Lean 4.10
