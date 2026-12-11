# Petz Recoverability Versus Wilson-Loop Diagnostics in $(2+1)$D $\mathbb{Z}_2$ Lattice Gauge Theory (v2)

**AIRR.SCIENCE Record:** [`ARR-2026-2KDX6T0J7Y9348TM`](https://airr.science/papers/ARR-2026-2KDX6T0J7Y9348TM/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**Licenses:** Code & Data under `MIT`; Manuscript under `CC-BY-4.0`; Metadata under `CC0-1.0`

## Summary of Main Results

This repository contains the complete formal verification (standalone zero-Mathlib Lean 4.36.0), AST-audited zero-float exact Python/SymPy suite, reproducible exact-diagonalization (ED) benchmarks, vector figures, and LaTeX source for Version 2 of `ARR-2026-2KDX6T0J7Y9348TM`:

1. **Theorem 1 (Exact Open-Boundary Plaquette Duality):** Exact unitary equivalence $H(g)|_{\mathcal{H}_{\mathrm{phys}}} \cong H_{\mathrm{dual}}(g)$ on every planar open $L_x\times L_y$ lattice ($\dim\mathcal{H}_{\mathrm{phys}} = 2^{L_x L_y}$), verified to $10^{-13}$ against full $4096$-dimensional link-space ED on $2\times 2$.
2. **Theorem 2 (Exact Rational Perturbation Series & Gap Decoupling):** Closed-form strong- and weak-coupling expansions on $2\times 2$ proving $\chi(2,2) = 2\ln g + \ln(14/5) + \frac{2369}{53760}g^{-4} + O(g^{-8})$ ($g\to\infty$) and $\chi(2,2) = \frac{7}{4}g^4 + 4g^6 + \frac{1}{2}g^8 + O(g^{10})$ ($g\to 0$), analytically proving unimodality of $\Delta(g)^{-1}$ around $g\approx 1/2$ and resolving v1 Remark 3.2's truncated-window lock.
3. **Theorem 3 (Shared-Vertex GHZ-4 Artifact & Prescription Dichotomy):** Exact proof that $2\times 2$ opposite-corner link-EHS patches form a $4$-level GHZ state at $g=0$ ($I_{\mathrm{EHS}}\to 2\ln 2$, $F_{\mathrm{EHS}}\to 1/2$, $E_{\mathrm{EHS}}\to\ln 2$) via the shared central vertex $v_c$, reproducing v1's $0.37$ at $g=0.5$ vs.\ $0.0012$ in the dual basis, whereas vertex-disjoint opposite corners on $3\times 2$ decouple identically at $g=0$.
4. **Theorem 4 (Universal Sharp Wilson-Loop Lower Bound on Loop-Algebra Petz Recovery):** Unconditional fidelity upper bound $F(\rho_{\mathcal{M}_\Gamma^{\mathrm{inv}}}, (\mathcal{I}_A\otimes\mathcal{R})(\rho_{\mathcal{M}_{AB}^{\mathrm{inv}}})) \le \sqrt{(1+\sqrt{1-\langle W_\Gamma\rangle^2})/2}$ and recovery-error lower bound $E_{\mathrm{rec}}^{\mathrm{alg}}(\Gamma) \ge \langle W_\Gamma\rangle^2/8$ across **all** gauge-invariant CPTP recovery maps $\mathcal{R}:\mathcal{M}_B^{\mathrm{inv}}\to\mathcal{M}_{BC}^{\mathrm{inv}}$, plus the additive CMI decomposition $I_{\mathrm{alg}} = I_{\mathrm{cl}} + \Delta S_{\mathrm{coh}}$ with $\Delta S_{\mathrm{coh}}\ge \ln 2 - h_2((1+|\langle W_\Gamma\rangle|)/2)$ and exact saturation at $g\to 0$.
5. **Theorem 5 (Periodic Torus $\mathbb{T}^2$ Exact Kramers–Wannier Self-Duality):** Exact $8\times 8$ characteristic polynomial $\lambda^4(\lambda^4-(64g^2+16g^{-2})\lambda^2+512)$ on the $2\times 2$ torus, spectral self-duality $g\leftrightarrow 1/(2g)$, and unique gap minimum $\Delta_{\min}=\sqrt{64-32\sqrt{2}}$ at $g_c=1/\sqrt{2}$.

## Exact Reproduction

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 formal build & 45-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float audit + exact rational/SymPy verification + pytest -W error
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -v -W error tests/

# 3. Reproducible finite-lattice ED benchmarks & vector figures (segregated under scripts/)
python3 scripts/run_ed_benchmarks.py
python3 scripts/generate_figures.py
```
