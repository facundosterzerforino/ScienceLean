# Language sketch 0.1

All snippets are proposed notation, not executable Lean. All data are synthetic.

## Motion: a correction arrives

```text
model UniformMotion(v : Velocity, t : Duration)
  requires constant_velocity_over_interval
  predicts displacement := v * t

case cartA using UniformMotion(3 m/s, 4 s)
  scope assumed constant_velocity_over_interval
  compare displacement within 0.2 m
  observe tracker@1 displacement = 11.9 m
  revise tracker@1 as tracker@2 displacement = 9 m reason "offset correction"
```

The theorem target is conditional: if displacement equals velocity times elapsed time and the inputs are 3 and 4 in SI units, displacement is 12 m. This does not derive the motion law or verify that the cart moved uniformly.

Expected report after a future successful proof check:

| Record | Prediction | Absolute difference | Comparison | Proof |
|---|---:|---:|---|---|
| tracker@1 | 12 m | 0.1 m | within tolerance | conditional, checked |
| tracker@2 | 12 m | 3 m | outside tolerance | same proof |

Keep both records. Flag the comparison for review; do not infer which premise failed. If the velocity was estimated from the displacement being tested, label the comparison an in-sample fit, not independent evidence.

## Ecology: the wrong scope

```text
model ClosedCensus(start births deaths : Count)
  requires no_migration, complete_counts, deaths <= start + births
  predicts finish := start + births - deaths
  claim growth : births > deaths implies finish > start

case island using ClosedCensus(100, 12, 5)
  scope assumed no_migration, complete_counts
  compare finish within 0 individuals
  observe census@1 finish = 107 individuals
```

The arithmetic predicts 107. Now record two departures and no arrivals. Even if the census still says 107, report **out of scope**, not agreement. A separate open model would predict 105 given those flows. Keep the original theorem and link the replacement model rather than silently changing it.

## Implementation contract

1. Give each model revision a typed input, output, applicability conditions and prediction function. Expose mathematical assumptions as explicit theorem premises. Check arithmetic preconditions before computing; never clip negative counts to zero.
2. Store observations as data with source, revision, case, quantity, units, method and superseded record. Require matching subjects and time windows. A curator can mark a scope assumption accepted, rejected or unknown, but that cannot create a Lean proof.
3. Reject incompatible units, negative tolerances and invalid inputs. For valid cases evaluate scope first: rejected → out of scope; unknown → unresolved. Otherwise, absent data → untested; compare exact rational values with `abs(observed - predicted) <= tolerance`. Equality at the boundary passes. Tolerance is a declared decision rule, not a confidence interval.
4. Report proof status separately: unchecked, failed or checked with listed premises and axioms. Do not accept placeholders. Never convert a comparison result into proof of a law.
5. Track dependencies: model + inputs → prediction; prediction + scope + observation + rule → comparison. Recompute descendants of a revision only. If a revised observation was also an input, recompute the prediction too.

## Acceptance tests for the first build

- Changing only tracker@1 to tracker@2 changes the active comparison, not the theorem or census report. Replaying the old revision restores the old result.
- 12.2 m passes the cart rule; 12.21 m fails. A value in seconds is a type error.
- Unknown migration prevents a census verdict. Confirmed migration overrides exact numerical agreement.
- A missing proof and matching data must produce two distinct statuses. A proof attempt using only an observation as the law must fail type checking.
