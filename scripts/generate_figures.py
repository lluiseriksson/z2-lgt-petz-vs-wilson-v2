#!/usr/bin/env python3
"""Generate 4 publication-quality vector PDF figures for ARR-2026-2KDX6T0J7Y9348TM (v2)."""
from __future__ import annotations

import json
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "lines.linewidth": 1.8,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "ed_benchmarks.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1():
    """Fig 1: Prescription Dichotomy & Breaking the Confinement-vs-Gap Degeneracy on 2x2 and 3x2."""
    s2 = DATA["sweep_2x2"]
    s3 = DATA["sweep_3x2"]
    g2 = np.array([r["g"] for r in s2])
    inv_gap2 = np.array([1.0 / r["gap"] for r in s2])
    E_dual2 = np.array([r["E_dual1"] for r in s2])
    E_ehs2 = np.array([r["E_ehs1"] for r in s2])
    E_alg2 = np.array([r["E_petz"] for r in s2])

    g3 = np.array([r["g"] for r in s3])
    E_ehs3 = np.array([r["E_ehs0"] for r in s3])
    E_dual3 = np.array([r["E_dual1"] for r in s3])
    E_ring3 = np.array([r["E_ring_alg"] for r in s3])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Panel (a): 2x2 full coupling sweep
    ax1.axvspan(0.5, 2.55, color="#f3f4f6", alpha=0.8, label=r"v1 window ($g \geq 0.5$)")
    ax1.plot(g2, E_ehs2, "o-", color="#c0392b", markersize=4.5, label=r"$E_{\mathrm{EHS}}(w=1)$ (shared vertex $v_c$, $\to \ln 2$)")
    ax1.plot(g2, E_alg2, "s-", color="#1f618d", markersize=4.5, label=r"$E_{\mathrm{rec}}^{\mathrm{alg}}(\Gamma_{2\times 2})$ (loop algebra, $\to \frac{1}{2}\ln 2$)")
    ax1.plot(g2, E_dual2 * 100.0, "^--", color="#27ae60", markersize=4.5, label=r"$100 \times E_{\mathrm{dual}}(w=1)$ (unimodal, $\rho_{\Delta^{-1}}=0.93$)")
    ax1.plot(g2, inv_gap2, ":", color="#7f8c8d", linewidth=1.6, label=r"Inverse spectral gap $\Delta(g)^{-1}$")
    ax1.axhline(np.log(2), color="#c0392b", linestyle=":", linewidth=0.9, alpha=0.6)
    ax1.axhline(0.5 * np.log(2), color="#1f618d", linestyle=":", linewidth=0.9, alpha=0.6)
    ax1.set_xlabel(r"Coupling $g$")
    ax1.set_ylabel(r"Petz error $E_{\mathrm{rec}}$ / $\Delta(g)^{-1}$")
    ax1.set_title(r"(a) $2\times 2$ open lattice: prescription & gap decoupling")
    ax1.set_xlim(0.0, 2.55)
    ax1.set_ylim(-0.02, 0.78)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): 3x2 vertex-disjoint corners vs embedded 8-link loop
    ax2.semilogy(g3, np.maximum(E_ring3, 1e-8), "s-", color="#1f618d", markersize=4.5,
                 label=r"Embedded loop $E_{\mathrm{rec}}^{\mathrm{alg}}(\Gamma_{2\times 2}) \to \frac{1}{2}\ln 2$")
    ax2.semilogy(g3, np.maximum(E_ehs3, 1e-8), "o--", color="#c0392b", markersize=4.5,
                 label=r"Vertex-disjoint corners $E_{\mathrm{EHS}}(w=0) \to 0$")
    ax2.semilogy(g3, np.maximum(E_dual3, 1e-8), "^:", color="#27ae60", markersize=4.5,
                 label=r"Dual plaquettes $E_{\mathrm{dual}}(w=1) \to 0$")
    ax2.axhline(0.5 * np.log(2), color="#1f618d", linestyle=":", linewidth=1.0, alpha=0.7)
    ax2.text(1.35, 0.42, r"$\frac{1}{2}\ln 2$", color="#1f618d", fontsize=8.5)
    ax2.set_xlabel(r"Coupling $g$")
    ax2.set_ylabel(r"Petz recovery error (log scale)")
    ax2.set_title(r"(b) $3\times 2$ open lattice: vertex-disjoint patches vanish as $g \to 0$")
    ax2.set_xlim(0.0, 2.05)
    ax2.set_ylim(1e-7, 1.0)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_prescription_and_gap_decoupling.pdf")
    plt.close(fig)


def make_fig2():
    """Fig 2: Exact Strong- & Weak-Coupling RSPT vs Exact Diagonalization for Creutz Ratio chi(2,2) & Gap."""
    s2 = DATA["sweep_2x2"]
    g = np.array([r["g"] for r in s2])
    chi = np.array([r["chi22"] for r in s2])
    gap = np.array([r["gap"] for r in s2])

    g_wc = np.linspace(0.05, 0.52, 100)
    chi_wc = 1.75 * g_wc**4 + 4.0 * g_wc**6 + 0.5 * g_wc**8

    g_sc = np.linspace(0.75, 2.55, 100)
    chi_sc = 2.0 * np.log(g_sc) + np.log(14.0 / 5.0) + (2369.0 / 53760.0) / (g_sc**4)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    ax1.semilogy(g, chi, "ko", markersize=5.0, label=r"Exact ED $\chi(2,2)$ ($2\times 2$)")
    ax1.semilogy(g_wc, chi_wc, "-", color="#2980b9", label=r"Exact weak RSPT: $\frac{7}{4}g^4 + 4g^6 + \frac{1}{2}g^8$")
    ax1.semilogy(g_sc, chi_sc, "--", color="#c0392b", label=r"Exact strong RSPT: $2\ln g + \ln\frac{14}{5} + \frac{2369}{53760}g^{-4}$")
    ax1.set_xlabel(r"Coupling $g$")
    ax1.set_ylabel(r"Creutz ratio $\chi(2,2)$")
    ax1.set_title(r"(a) Exact rational RSPT vs. ED for $\chi(2,2)$")
    ax1.set_xlim(0.0, 2.6)
    ax1.set_ylim(5e-6, 10.0)
    ax1.legend(loc="lower right", frameon=True)

    g_dense = np.linspace(0.05, 2.55, 200)
    ax2.plot(g, gap, "ko-", markersize=4.5, label=r"Exact $2\times 2$ gap $\Delta(g)$")
    ax2.plot(g_dense[g_dense <= 0.65], 2.0 / g_dense[g_dense <= 0.65], "--", color="#2980b9", label=r"Weak asymptote $2/g$")
    ax2.plot(g_dense[g_dense >= 0.35], 8.0 * g_dense[g_dense >= 0.35], "--", color="#c0392b", label=r"Strong asymptote $8g$")
    ax2.axvline(0.50, color="#7f8c8d", linestyle=":", linewidth=1.2, label=r"Asymptote crossing $g=1/2$")
    ax2.set_xlabel(r"Coupling $g$")
    ax2.set_ylabel(r"Spectral gap $\Delta(g)$")
    ax2.set_title(r"(b) Spectral gap unimodality breaks v1 $\sigma$--$\Delta$ lock")
    ax2.set_xlim(0.0, 2.6)
    ax2.set_ylim(0.0, 25.0)
    ax2.legend(loc="upper right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_perturbation_and_creutz_law.pdf")
    plt.close(fig)


def make_fig3():
    """Fig 3: Theorem 4 Universal Wilson-Loop Lower Bound on Loop-Algebra Petz Error & Coherence Deficit."""
    s2 = DATA["sweep_2x2"]
    s33 = DATA["sweep_3x3_bulk_ring"]

    w_grid = np.linspace(0.0, 0.99999, 400)
    E_univ = -0.5 * np.log(0.5 * (1.0 + np.sqrt(1.0 - w_grid**2)))
    E_quad = (w_grid**2) / 8.0
    coh_univ = np.log(2.0) + 0.5 * (1 + w_grid) * np.log(0.5 * (1 + w_grid)) + 0.5 * (1 - w_grid) * np.log(0.5 * (1 - w_grid))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    ax1.plot(w_grid, E_univ, "-", color="#1f618d", linewidth=2.0,
             label=r"Theorem 4 sharp bound $-\frac{1}{2}\ln\frac{1+\sqrt{1-\langle W\rangle^2}}{2}$")
    ax1.plot(w_grid, E_quad, ":", color="#7f8c8d", linewidth=1.5, label=r"Quadratic lower bound $\langle W\rangle^2 / 8$")
    ax1.fill_between(w_grid, 0.0, E_univ, color="#d6eaf8", alpha=0.45, label=r"Forbidden for ALL CPTP $\mathcal{R}_{B\to BC}$")
    ax1.plot([r["W"] for r in s2], [r["E_petz"] for r in s2], "o", color="#c0392b", markersize=5.0,
             label=r"$2\times 2$ outer ring ED ($E_{\mathrm{rec}}^{\mathrm{alg}}$)")
    ax1.plot([r["W"] for r in s33], [r["E_petz"] for r in s33], "s", color="#27ae60", markersize=4.8,
             label=r"$3\times 3$ bulk ring ED ($E_{\mathrm{rec}}^{\mathrm{alg}}$)")
    ax1.set_xlabel(r"Closed Wilson-loop expectation $\langle W_\Gamma \rangle$")
    ax1.set_ylabel(r"Algebraic Petz recovery error $E_{\mathrm{rec}}^{\mathrm{alg}}(\Gamma)$")
    ax1.set_title(r"(a) Universal fidelity bound across all couplings & sizes")
    ax1.set_xlim(0.0, 1.02)
    ax1.set_ylim(-0.01, 0.38)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    ax2.plot(w_grid, coh_univ, "-", color="#8e44ad", linewidth=2.0,
             label=r"Theorem 4b bound $\ln 2 - h_2\!\left(\frac{1+\langle W\rangle}{2}\right)$")
    ax2.fill_between(w_grid, 0.0, coh_univ, color="#ebdef0", alpha=0.45, label=r"Forbidden for $\Delta S_{\mathrm{coh}}(\Gamma)$")
    ax2.plot([r["W"] for r in s2], [r["dS_coh"] for r in s2], "o", color="#c0392b", markersize=5.0,
             label=r"$2\times 2$ outer ring $\Delta S_{\mathrm{coh}}$")
    ax2.plot([r["W"] for r in s33], [r["dS_coh"] for r in s33], "s", color="#27ae60", markersize=4.8,
             label=r"$3\times 3$ bulk ring $\Delta S_{\mathrm{coh}}$")
    ax2.set_xlabel(r"Closed Wilson-loop expectation $\langle W_\Gamma \rangle$")
    ax2.set_ylabel(r"Wilson-loop coherence deficit $\Delta S_{\mathrm{coh}}(\Gamma)$")
    ax2.set_title(r"(b) Exact quantum coherence deficit vs. Wilson loop")
    ax2.set_xlim(0.0, 1.02)
    ax2.set_ylim(-0.02, 0.74)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_loop_algebra_universal_bound.pdf")
    plt.close(fig)


def make_fig4():
    """Fig 4: Fixed-Coupling Equal-Perimeter Geometry Separation (4x3) & Periodic Torus Kramers-Wannier Self-Duality."""
    fg = DATA["fixed_coupling_4x3"]
    tor = DATA["torus_2x2_self_duality"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    gs4 = [r["g"] for r in fg]
    for key, lbl, col, mk in [
        ("3x1_P8_A3", r"$3\times 1$ ($P=8, A=3$)", "#2980b9", "o-"),
        ("2x2_P8_A4", r"$2\times 2$ ($P=8, A=4$)", "#c0392b", "s-"),
        ("4x1_P10_A4", r"$4\times 1$ ($P=10, A=4$)", "#27ae60", "^--"),
        ("3x2_P10_A6", r"$3\times 2$ ($P=10, A=6$)", "#8e44ad", "D--"),
    ]:
        vals = [r["loops"][key]["dS_coh"] for r in fg]
        ax1.semilogy(gs4, vals, mk, color=col, markersize=5.0, label=lbl)
    ax1.set_xlabel(r"Fixed coupling $g$ (fixed $\Delta(g)$ per vertical slice)")
    ax1.set_ylabel(r"Quantum loop coherence $\Delta S_{\mathrm{coh}}(\Gamma)$")
    ax1.set_title(r"(a) $4\times 3$ lattice: equal-perimeter area separation at fixed $g$")
    ax1.set_xlim(0.35, 1.25)
    ax1.set_ylim(1e-5, 1.0)
    ax1.legend(loc="lower left", frameon=True)

    # Panel (b): 2x2 periodic torus Kramers-Wannier self-duality
    g_curve = np.logspace(-0.9, 0.65, 300)
    S_c = 32.0 * g_curve**2 + 8.0 / g_curve**2
    disc_c = np.sqrt(np.maximum(S_c**2 - 512.0, 0.0))
    gap_curve = np.sqrt(S_c + disc_c) - np.sqrt(S_c - disc_c)

    ax2.loglog(g_curve, gap_curve, "-", color="#1f618d", linewidth=2.0,
               label=r"Exact $\Delta_{\mathbb{T}^2}(g) = \Delta_{\mathbb{T}^2}\!\left(\frac{1}{2g}\right)$")
    ax2.loglog([r["g"] for r in tor], [r["gap"] for r in tor], "ko", markersize=5.0, label=r"ED $8\times 8$ eigenvalues")
    gc = 1.0 / np.sqrt(2.0)
    dmin = np.sqrt(64.0 - 32.0 * np.sqrt(2.0))
    ax2.axvline(gc, color="#c0392b", linestyle=":", linewidth=1.3,
                label=r"Self-dual $g_c = 1/\sqrt{2}$, $\Delta_{\min} = \sqrt{64-32\sqrt{2}}$")
    ax2.plot([0.5, 1.0], [5.89450, 5.89450], "s", color="#c0392b", markersize=6.0,
             label=r"Dual pair $g=1/2 \leftrightarrow g=1$ ($\Delta = 5.8945$)")
    ax2.set_xlabel(r"Coupling $g$ (log scale)")
    ax2.set_ylabel(r"Torus spectral gap $\Delta_{\mathbb{T}^2}(g)$")
    ax2.set_title(r"(b) $2\times 2$ periodic torus $\mathbb{T}^2$: exact Kramers--Wannier duality")
    ax2.legend(loc="upper center", frameon=True, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig4_fixed_coupling_and_torus_self_duality.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("Generated all 4 vector PDF figures in", FIG_DIR)
