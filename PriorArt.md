# Related work · December 25, 2026

Public documentation review, not an exhaustive novelty search or an independent audit of running software.

**Proof-Carrying Science** is the closest match found. It already separates proof, implementation fidelity, scientific assumptions and empirical support. It describes Lean verification of packages and observations plus external replay. We should test whether an authoring layer could export to PCS instead of duplicating its verification machinery.[1]

**lean-pkg** describes explicit conditional claims, proof receipts and rechecking across revisions. A successful build alone does not establish that the formal statement captures the intended scientific claim.[2]

**SciLean** is a similar name for scientific computing in Lean. Avoid using it as our abbreviation.[3] **Physlib** formalizes physics and is a candidate source of reusable definitions.[4]

## What would distinguish this draft?

A scientist should be able to write a model once, revise an observation or scope condition, and see why the empirical verdict changed while a conditional proof survived. Test the same workflow in motion and ecology. Before claiming novelty, reproduce these cases with PCS and compare the authoring effort, visibility of assumptions and revision reports. If the workflow already exists, build examples or a compatible interface rather than a second verifier.

## Sources

[1] https://github.com/Tommaso-R-Marena/proof-carrying-science — Tommaso-R-Marena/proof-carrying-science

[2] https://github.com/lean-pkg/lean-pkg/blob/main/docs/motivation.md — lean-pkg/lean-pkg/blob/main/docs/motivation.md

[3] https://github.com/lecopivo/SciLean — lecopivo/SciLean

[4] https://github.com/leanprover-community/physlib — leanprover-community/physlib
