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

**What Lean proves.** `pairAt` implements the numerator and denominator for a common finite truncation of these series using nonnegative fractions. Inputs and output probes are in millionths. `positiveDen` excludes zero denominators. `seriesBracket` bounds every continuation of a Horner expansion by replacing the rest with 1 and 2 once all successive ratios are at most 1/2. `arcSmall` and `stepSmall` establish that condition at depth 72. `boxSound` propagates the bounds over the whole input interval. `verify` uses cross-products against squared complementary probabilities; the binary search proposing an interval is not trusted.

`TailAbove` defines a lower cut: a nonnegative rational t is below the series tail if some strictly larger rational s up to one has all sufficiently late squared CDF truncations at most (1-s)^2. `Certified` proves the bounds on all sufficiently late truncations and inclusion of every probe below the lower endpoint, and excludes the upper endpoint. `sideSound` connects a decided threshold to this cut. Generated point and band theorems use `certified (by decide)`; the verification gate allows the Lean logical dependencies `propext` and `Quot.sound` but neither admitted proofs nor native decision axioms.

**Not proved:** identification of that cut with the real-valued incomplete-gamma integral, the distribution of a fitted statistic, correctness of an author's model, data provenance, or the complete file-to-report translator. The references motivate the specification; they supply no tabulated probabilities to the checker. This is a certificate for the explicit series definition, not an end-to-end proof of the statistical model.

## Regression tests

`sh verify.sh` audits the fixture and rejects an altered interval for the 5.093 row while checking an unaffected theorem. `python -E -B benchmark/series.py` checks 810 points and both band endpoints against a separate floating-point recurrence based on erfc and exp, including two negative controls. The benchmark is a regression check, not the mathematical proof.

## Sources

[1] https://www.itl.nist.gov/div898/handbook/eda/section3/eda3666.htm — NIST e-Handbook: Chi-Square Distribution
[2] https://dlmf.nist.gov/8.7 — NIST DLMF: Incomplete gamma, series (8.7.1)
[3] https://dlmf.nist.gov/5.4 — NIST DLMF: Double factorial (5.4.2)
[4] https://dlmf.nist.gov/4.24 — NIST DLMF: Arcsine series (4.24.1)
