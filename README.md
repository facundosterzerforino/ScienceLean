# ScienceLean

Start with [the language guide](Language.md) and `circuit.sci`. The Docker check below runs the language, synthetic paper review and Lean proof tests.

**What still follows if this observation changes?**

Lean 4 prototype · Two conditional proofs and a synthetic observation replay.

Run from the repository root in Git Bash with Docker:

```bash
docker run --rm --network none -v "$(pwd -W):/src:ro" -w /src -e ELAN_TOOLCHAIN=stable leanprovercommunity/lean4@sha256:d61f7052fa82e7e726db46984ef4f11c84525eabd4a8d1d20ba80f1ccee34018 -c 'sh check.sh'
```

On Linux replace `pwd -W` with `pwd`. The pinned image bundles Lean 4.10.0. Tests print the theorem axioms; the demo prints comparisons separately. The cart proof assumes the motion law; the census proof concerns arithmetic only. Scope is supplied by the author, not inferred. Units use nonnegative integers, with centimeters for distance. Revisions are explicit immutable examples, not a database.

Design influences: the proof/evidence split from PCS, explicit premises from lean-pkg and typed quantities inspired by Physlib (see PriorArt.md). No third-party project code was copied or linked.

A cart traveling at a constant 3 m/s for 4 seconds covers 12 m. Suppose the recorded displacement is 9 m. The multiplication still works. Was the velocity constant? Was the clock right? Were we measuring the same cart? A useful scientific language should show the discrepancy and the assumptions worth revisiting, without declaring arithmetic false or guessing the cause.

ScienceLean proposes a small language embedded in Lean 4. A scientist writes a model, states its scope, derives predictions and links them to versioned observations. The reader gets two independent answers: what follows from the premises, and how the predictions compare with these particular data.

- [Language sketch and worked examples](Design.md) — motion and population accounting, using synthetic data.
- [Related work](PriorArt.md) — where existing projects overlap and what to test before building more.

## Declare your own graph

Import `Network` and open `ScienceLean.Network`. A `Formula α` names an output, lists its inputs in argument order, and computes a value or an error. See `NetworkTests.lean` for a complete electrical model. In a Lean `do` block with `Except String`:

```lean
let g ← build [("volts", 12), ("amps", 2), ("seconds", 5)] [energy, power]
let h ← revise g "amps" 3
-- lookup g "joules" = some 120; lookup h "joules" = some 180
-- h.steps = ["watts", "joules"]
```

`build` sorts formulas and rejects duplicate names, missing parents and cycles. `revise` accepts only input names and evaluates descendants once in dependency order. Use `lookup` for cached results. A failed computation returns an error without mutating the previous graph. Each graph uses one value type: the electrical example uses natural numbers and does not check units. The typed examples below remain separate.

## Dependency replay

Start at `initial` and pass each returned `.state` to `replay`. The immutable snapshots allow branching. `.steps` records computations run, even when the result stays the same.

```lean
#eval (replay initial (.speed ⟨225⟩)).steps
-- distance → motionCheck
```

The fixed graph in `ScienceLean.lean` also routes position directly to motionCheck and the no-migration assumption to populationCheck. The duration stays at four seconds. Rules are manually ordered, not inferred from arbitrary Lean code. Use replay rather than editing cached fields. The original cart theorem is specific to 300 cm/s; it does not certify a revised speed.

## Original milestone

Implement the two examples as ordinary Lean definitions before adding syntax. Check the conditional theorems, inspect their axioms, and run the comparison cases in the design. Then change one observation and show a reader exactly which results changed. If a scientist needs to read the proof code to understand why, the report needs work.

Later: import existing physics definitions, support probabilistic predictions with explicitly chosen statistical checks, and let an AI propose statements for human review. Never let generated text or a favorable observation supply a proof.
