# ScienceLean 1.0.0 · First stable offline CLI

The 1.x compatibility commitment covers `sh science.sh MODEL.sci`, `--help`, `--version`, and documented `science`, `input`, `derive`, `observe` syntax. Run from the project root with Lean 4.10.0. Source release; no installer required.

- Exact decimal arithmetic with fractional output, dimensional products and quotients, and explicit zero-division errors.
- Dependency ordering, cycle rejection, tolerance boundaries and disjoint observation warnings.
- Isolated builds and regression checks for successful and failing CLI calls.

Experimental: `normal`, `seek`, `review` and internal Lean APIs. No automatic paper translation, uncertainty propagation or persistent database. This release checks model calculations, not real-world validity.
