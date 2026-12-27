# certified-pde-optimal-control-twin

[![Lean CI](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/truth-gate.yml)
[![C++ & Python CI](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/cpp-python-ci.yml/badge.svg)](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/cpp-python-ci.yml)
[![Citation check](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/certified-pde-optimal-control-twin/actions/workflows/citation-check.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25691968.svg)](https://doi.org/10.5281/zenodo.25691968)

Machine-checked Lean 4 (`v4.26.0` / Mathlib `v4.26.0`) formalization and differential C++17/Python verification suite for a coupled 1D thermal-diffusion PDE and discrete-time optimal-control digital twin.

## Scope

All theorems are verified in Lean 4 with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), independently replayed via `lean4checker` and locked by `CertifiedTwin/Semantics.lean` and `truth-gate.lock.json` against `paper/main.tex` (SHA-256: `e10005f3da3effe83b77f88a4cd2cbc56ed4e13a1903408663661e6900ed2dca`):

- **1D FTCS Thermal PDE (`CertifiedTwin/HeatPDE.lean`):** Multi-step discrete maximum/minimum principle for homogeneous Dirichlet and zero-flux Neumann stencils under the CFL bound `0 <= r <= 1/2`, non-negativity preservation, exact Neumann thermal-mass conservation, discrete `L^2` energy dissipation for both boundary conditions, and multi-step actuated control-barrier safe-envelope invariance.
- **Discrete-Time LQR Optimality (`CertifiedTwin/LQR.lean`):** Exact Bellman completion-of-squares identity for any positive DARE solution `P`, global optimality and uniqueness of `K = abP / (r_u + b^2 P)`, strict closed-loop Lyapunov decrease, quantitative contraction bound `(a - bK)^2 <= 1 - q/P`, strict exponential stability `|a - bK| < 1`, and finite-horizon optimality over arbitrary horizons `N`.
- **Certified Modal Benchmarks (`CertifiedTwin/DigitalTwinCert.lean`):** Exact rational DARE certificates for the fundamental thermal mode (`a = 3/4, b = 1, q = 13/8, r_u = 1, P = 2, K = 1/2, a_cl = 1/4`, coupled directly to FTCS at `r = 1/4`) and slow diffusion mode (`a = 4/5, b = 1/2, q = 86/75, r_u = 1, P = 2, K = 8/15, a_cl = 8/15`).
- **Executable Digital Twin & Differential Verification:** Header-only C++17 engine (`cpp/include/certified_thermal_twin.hpp`, 748 assertions), Python CLI and exact-rational/80-digit `Decimal` test suite (`python/thermal_twin.py`, 7 test suites, 48 C++17-versus-Python differential test cases).

## Repository Layout

```text
CertifiedTwin/
  HeatPDE.lean           -- FTCS Dirichlet/Neumann stencils, CFL, mass, L^2 energy, CBF safety
  LQR.lean               -- DARE, Bellman completion-of-squares, Lyapunov, contraction, horizon optimality
  DigitalTwinCert.lean   -- Exact rational DARE & coupled PDE-LQR certificates
  Semantics.lean         -- Truth Gate formal_claim <-> paper_claim lock
  VerifyAxioms.lean      -- Axiom audit across all 47 public theorems/lemmas
cpp/
  include/certified_thermal_twin.hpp
  tests/test_twin.cpp
python/
  thermal_twin.py
  test_thermal_twin.py
examples/
  benchmarks.json
paper/
  main.tex
  references.bib
scripts/
  verify-lock.sh
  verify_truth_gate.py
  citation_check.py
skills/certified-pde-twin/
  SKILL.md
```

## Quick Verification

```bash
# 1. Lean 4 build, Truth Gate lock, and axiom audit
./scripts/verify-lock.sh

# 2. Independent lean4checker replay on every module
lake env lean4checker CertifiedTwin
lake env lean4checker CertifiedTwin.HeatPDE
lake env lean4checker CertifiedTwin.LQR
lake env lean4checker CertifiedTwin.DigitalTwinCert
lake env lean4checker CertifiedTwin.Semantics
lake env lean4checker CertifiedTwin.VerifyAxioms

# 3. C++17 assertions + Python exact-rational & differential suite
g++ -std=c++17 -O2 -Wall -Wextra -Werror -I cpp/include cpp/tests/test_twin.cpp -o cpp/test_twin
./cpp/test_twin
python3 -m unittest discover -s python -v
```

## Citation

If you use this repository or preprint, please cite it using [`CITATION.cff`](CITATION.cff) or the BibTeX entry below.

- **Author:** Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))
- **Zenodo DOI:** [10.5281/zenodo.25691968](https://doi.org/10.5281/zenodo.25691968) (version 1.0.0, December 27, 2026; record [https://zenodo.org/records/25691968](https://zenodo.org/records/25691968)). Concept DOI: [10.5281/zenodo.25691967](https://doi.org/10.5281/zenodo.25691967).

```bibtex
@software{frohman2026certified_pde_twin,
  author  = {Frohman, Benjamin Stanley},
  title   = {Certified PDE and Optimal-Control Digital Twin: Machine-Checked FTCS Thermal Invariants, Control-Barrier Safety, and Discrete-Time LQR Optimality in Lean 4},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/BenFrohman/certified-pde-optimal-control-twin},
  doi          = {10.5281/zenodo.25691968},
  note         = {Concept DOI: 10.5281/zenodo.25691967}
}
```

## License

Apache License 2.0 — see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
