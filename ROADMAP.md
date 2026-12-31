# ScienceLean — local research roadmap

Baseline: 87da124 on main. Existing `sh verify.sh` plus `python -E -B benchmark/differential.py --seconds 0 --seed 104729` passed before branching. The nine public cases are development checks, not blind validation. Keep the offline CLI stable. Default to synthetic mechanics / electrical / geometry examples only. Each box needs implementation, positive and negative tests, documented limits and reproducible evidence. Record the next uncompleted action below for interrupted work. Mark partial work explicitly. Do not mark external evidence as delivered by a simulation.

## 2. Scientific robustness

- [x] Multivariable experiment design: rank unseen settings for tied frozen symbolic terms using hard error bands. Distinguish ambiguity, undefined values, and genuine separation. Do not inspect outcomes or holdouts when planning.
- [x] Propagate input and parent uncertainty through the network, including signed products, division crossing zero and shared dependencies; distinguish conservative enclosures from confidence intervals.
- [x] Add reproducible statistical comparison and overfit diagnostics with separate training, selection and untouched test data. Require equal observation sets and document assumptions.
- [x] Extend symbolic search beyond two operators with explicit cost/evaluation limits and canonicalization; bound duplicate growth and disclose truncation.
- [x] Support standalone point enclosures for roots, exp, log and trig with domain and dimension checks, validated error bounds, and a visible separation from exact results. No unverified approximation in formal claims.
- [x] Prove cancellation and quotient equivalences in integer-fraction semantics with explicit domain guards; include removable poles. Connect the fraction interpretation to executable semantics or leave that gap open.
- [x] Blind evaluation harness: freeze hypotheses before revealing independently held-out inputs/targets, audit leakage and report failures. Separate developer-controlled synthetic tests from a real independent evaluation.

## 3. Usable platform

- [ ] CSV data import and schema validation, explicit units and split roles, malformed input tests, no formula execution.
- [ ] Versioned, extensible law library with applicability conditions, unit signatures and provenance.
- [ ] Persistent versioned evidence graph: revisions, replay, rollback and selective invalidation of affected nodes; non-destructive local storage.
- [ ] Documented programmatic API with structured errors, stable data schema and an end-to-end consumer test.
- [ ] Offline visualization and graphical interface for model exploration, dependency review and certificate inspection; test without a public listener.
- [ ] Optional local AI proposal interface with a mock adapter and strict data validation. No network calls, secrets or code execution from generated content. A mock is not a live model evaluation.
- [ ] Reproducible tutorials, setup, version compatibility and a single verified local acceptance path.

## 4. Bounded autonomous research and evaluation

- [ ] Combine alternative generators, experiment choice and virtual measurements into a bounded iteration with separate evidence, revision traces, abstention, budget stop and deterministic replay.
- [ ] Rediscovery trials on unseen synthetic physical systems with unlabeled target equations, meaningful baselines, denominators, negative controls and selection bias disclosures.
- [ ] Compare with other tools on identical splits, metrics and budgets, respecting available dependencies. A hand-coded baseline alone is not a comparison with external tools.
- [ ] Reproducible experiment package and local paper draft with limitations. Do not submit or publish.
- [ ] Independent validation by real researchers and external blind evaluation. Requires actual external participation and permission. Never simulate approval, contact others or share artifacts without authorization.

## Closure

- [ ] Full regression, benchmark, independent arithmetic oracle and new acceptance checks at final code revision; review results and list outstanding scientific or operational limitations. This is a bounded research agenda, not proof of general autonomous science.

## Handoff

Multivariable planning: 13 guards in PlanTests.lean plus an exact CLI fixture. `sh verify.sh` passed (9/9 development cases); `python -E -B benchmark/differential.py --seconds 0 --seed 104729` passed 100 arithmetic cases. The latter is not a blind planner benchmark. Normalized trailing CR in the TSV scorer and tested CRLF input.

Network enclosures: signed corner oracle, shared square, zero-crossing divisor, remapped columns and multi-level output errors; CLI fixture [27,169] J. Three-way comparison: `score scoring.sci` selects left before scoring test rows; test outcome mutation, overlap, tied selection and singular settings checked. `sh verify.sh` passed (9/9), and the arithmetic differential check passed 100 cases starting at 104729. This is deterministic diagnostics, not external validation.

Search: `deep.sci` fits a degree-five monomial, preserves tied costs, and checks a fifth standalone certificate. `sh verify.sh` passed (9/9), with 100 differential cases starting at 104729. Tests include stopping one attempt short and a fit outside a shallower grammar.

Elementary point enclosures: `sh verify.sh` passed, as did 505 grid comparisons in `python -E -B benchmark/elementary.py`, two deliberate corruptions rejected, and 100 arithmetic differential cases. This covers the isolated `bound` DSL only. Approximate terms in symbolic discovery and formal analytic proofs remain open.

Guarded fraction proofs and staged freeze/predict/judge checked by `sh verify.sh`. The fixture retains one conflict and one undefined case out of three. Training-only replay is not authentication or external validation. No equivalence theorem to Lean.Rat yet. The 100-model differential and 505-point elementary checks passed.

## Formal correctness across ScienceLean

Track [theorems, assumptions and gaps](FORMAL.md) per operation. A passing benchmark is not a proof. Before promoting a scientific result to verified status, require a semantic specification, a checked link to the actual executable operation and explicit assumptions. Keep estimates separate. Do not count one checked instance as a general theorem.

- [x] General count, majority, rounding, interval membership, strict Wald threshold separation, and successful square-root bracket guarantees. Check equivalence of four exported arithmetic helpers to their runtime definitions.
- [x] [Table-free rational series enclosures](CHISQUARE.md) for Wald rows, checked point and rounding band.
- [x] Prove that series enclosures bound the normalized chi-square integral over real rounding bands (`analysis/check.sh`).
- [x] Prove the exact domain and tightest verifier-accepted interval for chi-square search; verify disjointness over real input bands.
- [x] Invert the chi-square tail with certified brackets and prove the ten 5% cuts and their definite decisions against the real integral.
- [ ] Formalize further test families and their quantiles.
- [ ] Prove parsing, units, evaluator, interval propagation, inference, selection and end-to-end report correspondence. Track partial and total correctness separately.

## Paper verification first

Acceptance rule: a reusable audit must run through the public `.sci` language without a handwritten Lean program for each paper. Transcribe only the data, assumptions and source claims, not the verdicts. Keep generated proofs, numerical diagnostics and methodological interpretation separate. Require a changed-input control and a different study. Autonomous discovery and universal import are not prerequisites.

- [x] Reported significance counts, majority, OR interval membership and restricted Wald checks. `sh science.sh audit examples/audit/Bustabad.sci` generated and independently checked 28 integer statements. Alternative and unrelated control ran without conflicts. A changed proof was rejected. Internal regressions passed, including 810 diagnostic comparisons.
- [ ] Next: identify which claims depend on disputed tests and which have separate supporting evidence. Require explicit dependency declarations and do not infer that a failed justification falsifies a hypothesis. Validate on a second, previously unseen study.
