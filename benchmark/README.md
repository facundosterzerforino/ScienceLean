# Arithmetic audit · public development set 0.1

Run from the project root with Lean 4.10.0, POSIX sh and awk:

```sh
sh benchmark/test.sh
# Or freeze predictions before scoring:
sh benchmark/run.sh > predictions.tsv 2> evidence.log
sh benchmark/score.sh predictions.tsv
```

One target per file. The runner reads only the model files, not key.tsv. The scorer rejects missing, malformed or duplicate rows and exits nonzero on regressions. Archive both outputs with the git revision. Baseline: 9/9 expected outcomes, 3/3 contradictions flagged, 0/4 false alarms on consistent claims, 2 observation-only abstentions.

- 01/07: inclusive tolerance vs just outside. 02/08: population accounting. 04: exact decimals. 06/09: repeating quotient under two rounding allowances.
- 03/05: measurement disagreement/agreement. Neither is a logical refutation. The runner maps observation-only reports to abstentions; this distinction is **provided by the encoding**, not inferred from paper text.
- 05 uses the original OPERA abstract [1]: approximate 730 km baseline and 60.7 ns advance, compared with relative shift 0.0000248. We set the numerical tolerance to the statistical component alone (0.0000028), not the total uncertainty. This checks arithmetic on related quantities, not independent evidence or the timing equipment.

This is a regression suite, not blind accuracy. Add cases with fresh IDs, provenance and a separate expected row. Keep old cases fixed. For a blind round, have an independent curator withhold the key and later papers, mix matched controls, freeze the original source versions and predictions, then compare the specific explanations against the corrections. Score data extraction separately from arithmetic. Never reuse published cases as unseen tests.

[1] https://arxiv.org/abs/1109.4897v1 — OPERA, abstract, September 22, 2011.

## Independent numerical stress test

With Docker and Python 3.10+ on the host, run `python -I -B benchmark/differential.py` (100 models), or set `--seconds 60`. The script uses only the Python standard library, mounts the source read-only and compares reports from an offline Lean worker against `fractions.Fraction`. Checks include decimal arithmetic, dimensional products and quotients, graph order, tolerance edges, repeated readings with unequal errors and invalid operations. Rerun a failing case first with `--seed NUMBER`. Store the git revision and Python version with the seed. These are generated software checks, not independent scientific observations.
