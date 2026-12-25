# ScienceLean

**What still follows if this observation changes?**

Private design draft 0.1 · No compiler or verified proofs yet.

A cart traveling at a constant 3 m/s for 4 seconds covers 12 m. Suppose the recorded displacement is 9 m. The multiplication still works. Was the velocity constant? Was the clock right? Were we measuring the same cart? A useful scientific language should show the discrepancy and the assumptions worth revisiting, without declaring arithmetic false or guessing the cause.

ScienceLean proposes a small language embedded in Lean 4. A scientist writes a model, states its scope, derives predictions and links them to versioned observations. The reader gets two independent answers: what follows from the premises, and how the predictions compare with these particular data.

- [Language sketch and worked examples](Design.md) — motion and population accounting, using synthetic data.
- [Related work](PriorArt.md) — where existing projects overlap and what to test before building more.

## First milestone

Implement the two examples as ordinary Lean definitions before adding syntax. Check the conditional theorems, inspect their axioms, and run the comparison cases in the design. Then change one observation and show a reader exactly which results changed. If a scientist needs to read the proof code to understand why, the report needs work.

Later: import existing physics definitions, support probabilistic predictions with explicitly chosen statistical checks, and let an AI propose statements for human review. Never let generated text or a favorable observation supply a proof.
