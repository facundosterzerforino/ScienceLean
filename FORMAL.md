# Formal coverage of ScienceLean

`sh verify.sh` runs the Lean suite, including `FormalTests.lean` and `AuditLink.lean`. The latter imports `Evidence`, generated and independently checked in a temporary directory by `check.sh`. No generated module belongs in the source tree. The tests require the named proofs. The general arithmetic proofs allow only `propext`, `Quot.sound` and `Classical.choice`; the four equivalences and original table-mode instances must report no axioms. The separate series certificate permits only `propext` and `Quot.sound`.

## What is checked

| Operation | Machine-checked property | Boundary |
| --- | --- | --- |
| Printed audit decimals | `digitsSound`, `parseDecimalSound`, `decimalAccepted`, `parseProbabilitySound`, `probabilityAccepted`: left-to-right parsing agrees with a positional base-10 specification; exact scaling and conservative precision; acceptance iff valid after splitting, and p in range | `String.splitOn` and conversion to character lists are the lexical boundary. Unsigned ASCII, 1–12 whole digits, optional 1–6 fractional digits. Not the separate quantity parser. |
| Rounded printed Wald tests | `printedCovers`, `printedWaldSound`: all nonnegative rationals in the original half-unit bands satisfy the integer enclosure, so every decided threshold comparison holds throughout those bands | Assumes nearest rounding and a given critical-value band. The theorem does not certify the distribution or a numerical tail estimate. |
| `audit --series` | `seriesBracket`, `boxSound`, `certifySound`, `encloseSound`, `positiveDen`, `tailCutSound`, `certified`, `sideSound`: enclosures of the rational series cut and checked threshold sides without tables | See [definition and limits](CHISQUARE.md); `sh analysis/check.sh` separately verifies convergence to the squared normalized gamma CDF and `real_band` for the upper tail. Requires mathlib 4.10. |
| `count` | `countSpec`, `countPartition`, `countMonotone`: sum of inclusive indicators, disjoint complement accounting and monotonicity in the threshold | Integer values as printed, not an estimate of latent p |
| `majority`, `includesOne` | `majoritySpec`, `includesOneSpec`, `excludesOneSpec`: more hits than misses; inclusion or strict exclusion of the neutral value | No independence or statistical power claim |
| Rounding and Wald | `halfWidthSound`, `aboveSound`, `pSideSound`, `waldSound`, `tallyPartition`: conservative radius, sound decisions for every nonnegative rational triple in the given bands with a common positive denominator, and complete accounting of sides | Conditional on reported precision, applicable test and external critical-value bands; `none` makes no decision |
| `root` | `rootSound`: every successful bracket has positive denominator, nonnegative ordered endpoints, width at most one tick and exact squared inequalities | Partial correctness; no proof of success on the entire input domain |
| `outward` | `floorSound`, `ceilSound`, `outwardSound`: signed integer rounding bounds and outward containment of the computed rational endpoints for positive denominators | Does not prove the analytic error of log, exp, sin or cos |
| Exported paper helpers | `linkCount`, `linkTotals`, `linkDecision`, `linkCut`: definitional equality to runtime computations for arbitrary arguments | The exported helper definitions are tested on a freshly generated module, not a proof of the entire code generator |

For `sh science.sh audit --exact examples/audit/Bustabad.sci`, the same 28 statements now also check the sizes, OR containment, per-row threshold decisions and aggregate Wald sides. Each statement can contain several conjuncts. Neither the number of statements nor the number of theorems measures percent coverage. Tables use the printed inclusive p for counts; a separate Wald comparison may be unresolved. Example: 0.050 with three decimal places can represent 0.0504, so the printed value counts but cannot certify agreement at 0.05.

## Still open

- Derive distribution quantiles and prove the search succeeds throughout its intended domain. `tailApprox` is a diagnostic only; never infer a certified p from its displayed digits.
- Extend the decimal proofs to whole-study tokenization, integer fields, unit conversions, rational arithmetic, and report rendering. Neither data provenance nor the applicability of a statistical model follows from arithmetic.
- Complete links from the arithmetic semantics to the quantity, weighted statistics, interval/network and symbolic evaluators. Check search completeness within the specified grammar and budget, scoring, planning, memory replay and inference separately. Existing local lemmas and per-example certificates do not establish full program correctness.
- For each operation record domain, successful-output specification, failure behavior, termination/coverage and assumptions. Require a generated or general proof linked to the public implementation and a regression that would catch a changed result. Do not assume a disputed conclusion.
