<div align="center">

# 🌱 ScienceLean

**[Empezá acá en español](docs/README.md) · [Cómo leer una auditoría real](docs/auditar-un-paper.md)**

**A little lab for asking “what if?”**

`v1.0.0` · `Lean 4.10.0` · `offline CLI`

[Try a model](#-try-a-model) · [Language guide](Language.md) · [Release notes](CHANGELOG.md)

</div>

A meter reads **118 J**. Your model predicts **120 J**. Do they agree? Give ScienceLean the tolerance and it will show its work.

**Audit a paper:** `sh science.sh audit --series examples/audit/Bustabad.sci` checks a transcribed study and reports Wald probability bounds without critical tables. [Walkthrough in Spanish](docs/auditar-un-paper.md) · [Audit modes](Language.md#paper-audits-reported-significance-and-wald-decisions) · [Proof coverage](FORMAL.md).

## 🐣 Try a model

```text
science Circuit where
input voltage := 12 V
input current := 2 A
input duration := 5 s
derive power := voltage * current
derive energy := power * duration
observe energy := 118 J ± 3 J
```

From the repository root with Lean 4.10.0 and a POSIX shell:

```sh
sh science.sh circuit.sci
```

```text
power = 24 W
energy = 120 J
energy: within
```

**Your turn:** change `3 J` to `1 J` in the observation. The verdict flips to `outside`. The prediction stays put.

## 🐳 Prefer Docker?

Run in Git Bash on Windows. On Linux, replace `pwd -W` with `pwd`. Docker downloads the pinned image on first use; the container itself has no network and reads the repository without modifying it.

```bash
docker run --rm --network none -v "$(pwd -W):/src:ro" -w /src -e ELAN_TOOLCHAIN=stable leanprovercommunity/lean4@sha256:d61f7052fa82e7e726db46984ef4f11c84525eabd4a8d1d20ba80f1ccee34018 -c 'sh science.sh circuit.sci'
```

Replace `sh science.sh circuit.sci` with `sh verify.sh` for regression tests, standalone certificates and the nine-case development benchmark. The optional `python benchmark/differential.py --seconds 0 --seed 104729` compares 100 generated arithmetic cases with Python fractions via Docker.

## 🧭 What you can trust

| Layer | What it tells you |
| --- | --- |
| Stable CLI | Exact arithmetic, dimensional checks, dependency order and tolerance comparisons for small models. |
| Lean proofs | [Motion and census theorems](ScienceLean.lean) under explicit premises. They do not certify arbitrary `.sci` files. |
| Experimental | `normal`, `seek`, quoted draft review and the [Lean graph API](Network.lean). A matching quote or fitted candidate is not independent evidence. |

No model calls, telemetry or account needed. The examples include synthetic controls and a transcribed study.

**Try the conservation examples:** `sh science.sh balances.sci` checks an energy cycle, a watershed and a population census with the same [verified rule](Conservation.lean).

**Automatic law selection:** `sh science.sh discovery.sci` checks a power claim without naming any laws. [Audit syntax and limits](Language.md#automatic-law-selection-experimental).

**Fit hypotheses and choose measurements:** `sh science.sh hypotheses.sci` replays a two-probe search with a reserved reading. [Limits and syntax](Language.md#bounded-discovery-experimental).

**Find a multivariable formula:** `sh science.sh symbolic.sci` fits a triangle area formula and checks a reserved point. [Search and scoring](Language.md#symbolic-regression-experimental).

**Reuse a learned formula:** [Save the area model and search for prism volume](Language.md#scientific-memory-experimental).

**Trace a conflicting measurement:** `sh science.sh network examples/knowledge/*.sci` checks which [dependent formulas need review](Language.md#knowledge-networks-experimental).

**Check the domain, scaling and individual readings outside ScienceLean:** [Export a standalone Lean certificate](Language.md#standalone-numeric-certificates-experimental).

**Try cross-model reasoning:** `sh science.sh theories.sci` checks an electric motor against mechanical work and energy conservation. See [the ten laws](Language.md#laws-and-shared-predictions-experimental).

**Explore:** [ScienceLib · historical challenges](ScienceLib.md) · [Benchmark](benchmark/README.md) · [Language guide](Language.md) · [Graph examples](NetworkTests.lean) · [Original design](Design.md) · [Related work](PriorArt.md)
