# Verification Report (`ARR-2026-2KDX6T0J7Y9348TM` v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`), zero Mathlib dependencies.
- **Compiler flags:** `-DwarningAsError=true` on every library target (`lakefile.toml`).
- **Audited declarations:** `45` nontrivial headline theorems across 5 modules (`PlaquetteDualityAndCombinatorics`, `PerturbationAndCreutzAreaLaw`, `SharedVertexAndPrescriptionDichotomy`, `UniversalLoopAlgebraPetzBounds`, `TorusSelfDualityAndScopeLedger`), audited via `lake env lean lean/AuditAxioms.lean`.
- **Axiom check:** `0 sorry`, `0 warnings`, `0 native_decide`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`. Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

## 2. AST Zero-Float Exact Python/SymPy Verification

- `python3 src/ast_zero_float_audit.py`: Enforces zero float/complex literals, zero `float()`/`complex()` casts, zero `.evalf()`/`.n()` calls, and zero floating-point library imports (`numpy`, `scipy`, `math`, `matplotlib`, etc.) across `src/` and `tests/`.
- `python3 src/exact_verify.py`: Passes `5/5` exact `fractions.Fraction` / `sympy.Rational` theorem suites, writing `data/exact_verification_summary.json`.
- `pytest -v -W error tests/`: `6/6` tests passing with warnings treated as errors.

## 3. Segregated Exact-Diagonalization Benchmarks & Figures

- Floating-point ED (`scripts/run_ed_benchmarks.py`) and vector figure plotting (`scripts/generate_figures.py`) are cleanly segregated under `scripts/`, producing `data/ed_benchmarks.json` and `figures/fig1..fig4.pdf`.
