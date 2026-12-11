#!/usr/bin/env python3
"""Reproducible Exact-Diagonalization (ED) benchmark suite for ARR-2026-2KDX6T0J7Y9348TM (v2).

Segregated under scripts/ because it uses floating-point Lanczos / eigensolvers (NumPy/SciPy)
for finite-lattice numerical benchmarks and figure data, keeping src/ and tests/ 100% zero-float.
"""
from __future__ import annotations

import json
import pathlib
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
from scipy.stats import spearmanr


def build_open_grid(Lx: int, Ly: int):
    h_links, v_links = {}, {}
    idx = 0
    for y in range(Ly + 1):
        for x in range(Lx):
            h_links[(x, y)] = idx
            idx += 1
    for y in range(Ly):
        for x in range(Lx + 1):
            v_links[(x, y)] = idx
            idx += 1
    n_links = idx
    plaquettes = []
    for py in range(Ly):
        for px in range(Lx):
            links = [h_links[(px, py)], v_links[(px + 1, py)], h_links[(px, py + 1)], v_links[(px, py)]]
            plaquettes.append(((px, py), links))
    vertices = []
    for vy in range(Ly + 1):
        for vx in range(Lx + 1):
            vl = []
            if vx > 0: vl.append(h_links[(vx - 1, vy)])
            if vx < Lx: vl.append(h_links[(vx, vy)])
            if vy > 0: vl.append(v_links[(vx, vy - 1)])
            if vy < Ly: vl.append(v_links[(vx, vy)])
            vertices.append(((vx, vy), vl))
    return n_links, h_links, v_links, plaquettes, vertices


def dual_H_sparse(Lx: int, Ly: int, g: float):
    n_links, h_links, v_links, plaquettes, vertices = build_open_grid(Lx, Ly)
    Np = Lx * Ly
    dim = 1 << Np
    p_masks = np.array([sum(1 << l for l in links) for _, links in plaquettes], dtype=np.int64)
    states = np.arange(dim, dtype=np.int64)
    x_of_s = np.zeros(dim, dtype=np.int64)
    for p in range(Np):
        x_of_s ^= np.where((states >> p) & 1, p_masks[p], 0)
    w = np.zeros(dim, dtype=np.int64)
    tmp = x_of_s.copy()
    for _ in range(n_links):
        w += tmp & 1
        tmp >>= 1
    diag = -g * (n_links - 2 * w).astype(np.float64)
    rows = [states]; cols = [states]; vals = [diag]
    for p in range(Np):
        rows.append(states ^ (1 << p))
        cols.append(states)
        vals.append(np.full(dim, -1.0 / g, dtype=np.float64))
    H = csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(dim, dim))
    return H, x_of_s, n_links, h_links, v_links, plaquettes, vertices


def link_H_sparse_2x2(g: float, lam: float = 100.0):
    n_links, _, _, plaquettes, vertices = build_open_grid(2, 2)
    dim = 1 << n_links
    states = np.arange(dim, dtype=np.int64)
    diag = np.full(dim, lam * len(vertices), dtype=np.float64)
    for _, plinks in plaquettes:
        par = np.zeros(dim, dtype=np.int64)
        for l in plinks:
            par ^= (states >> l) & 1
        diag += (-1.0 / g) * (1 - 2 * par)
    rows = [states]; cols = [states]; vals = [diag]
    for l in range(n_links):
        rows.append(states ^ (1 << l))
        cols.append(states)
        vals.append(np.full(dim, -g, dtype=np.float64))
    for _, vlinks in vertices:
        m = sum(1 << l for l in vlinks)
        rows.append(states ^ m)
        cols.append(states)
        vals.append(np.full(dim, -lam, dtype=np.float64))
    return csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(dim, dim))


def rdm_dense(psi: np.ndarray, n_qubits: int, keep: list[int]) -> np.ndarray:
    trace = [q for q in range(n_qubits) if q not in keep]
    tensor = psi.reshape([2] * n_qubits)
    perm = [n_qubits - 1 - q for q in keep] + [n_qubits - 1 - q for q in trace]
    t = np.transpose(tensor, perm).reshape(1 << len(keep), 1 << len(trace))
    return t @ t.T


def rdm_sparse_link(psi_s: np.ndarray, x_of_s: np.ndarray, keep_links: list[int]) -> np.ndarray:
    k = len(keep_links)
    dim_k = 1 << k
    keep_mask = sum(1 << l for l in keep_links)
    groups: dict[int, dict[int, float]] = {}
    for s, amp in enumerate(psi_s):
        x = int(x_of_s[s])
        tr = x & (~keep_mask)
        kp = 0
        for l in keep_links:
            kp = (kp << 1) | ((x >> l) & 1)
        d = groups.setdefault(tr, {})
        d[kp] = d.get(kp, 0.0) + float(amp)
    rho = np.zeros((dim_k, dim_k), dtype=np.float64)
    for d in groups.values():
        items = list(d.items())
        for i, ai in items:
            for j, aj in items:
                rho[i, j] += ai * aj
    return rho


def vn_entropy(rho: np.ndarray) -> float:
    ev = np.linalg.eigvalsh(0.5 * (rho + rho.T))
    ev = ev[ev > 1e-14]
    return float(-np.sum(ev * np.log(ev)))


def safe_mat_pow(M: np.ndarray, p: float, eps: float = 1e-12) -> np.ndarray:
    ev, U = eigh(0.5 * (M + M.T))
    out = np.zeros_like(ev)
    mask = ev > eps
    out[mask] = ev[mask] ** p
    return (U * out) @ U.T


def pure_petz_error(psi: np.ndarray, n_qubits: int, A: list[int], B: list[int], C: list[int], eps: float = 1e-12):
    dA, dB, dC = 1 << len(A), 1 << len(B), 1 << len(C)
    tensor = psi.reshape([2] * n_qubits)
    perm = [n_qubits - 1 - q for q in (A + B + C)]
    Psi = np.transpose(tensor, perm).reshape(dA, dB, dC)
    rho_AB = Psi.reshape(dA * dB, dC) @ Psi.reshape(dA * dB, dC).T
    rho_BC = Psi.reshape(dA, dB * dC).T @ Psi.reshape(dA, dB * dC)
    rho_B = np.einsum("abc,adc->bd", Psi, Psi)
    rB_mhalf = safe_mat_pow(rho_B, -0.5, eps=eps)
    rBC_half = safe_mat_pow(rho_BC, 0.5, eps=0.0)
    op_B = np.kron(np.eye(dA), rB_mhalf)
    M_AB = op_B @ rho_AB @ op_B
    Phi = (Psi.reshape(dA, dB * dC) @ rBC_half).reshape(dA, dB, dC)
    F2 = sum(float(Phi[:, :, c].reshape(dA * dB) @ M_AB @ Phi[:, :, c].reshape(dA * dB)) for c in range(dC))
    F = float(np.sqrt(min(max(F2, 0.0), 1.0)))
    return F, float(-np.log(max(F, 1e-15)))


def mixed_petz_error(rho_ABC: np.ndarray, dA: int, dB: int, dC: int, eps: float = 1e-12):
    rho = rho_ABC.reshape(dA, dB, dC, dA, dB, dC)
    rho_AB = np.einsum("ijkabk->ijab", rho).reshape(dA * dB, dA * dB)
    rho_BC = np.einsum("ijkibc->jkbc", rho).reshape(dB * dC, dB * dC)
    rho_B = np.einsum("ijkibk->jb", rho).reshape(dB, dB)
    rB_mhalf = safe_mat_pow(rho_B, -0.5, eps=eps)
    rBC_half = safe_mat_pow(rho_BC, 0.5, eps=0.0)
    M_AB = np.kron(np.eye(dA), rB_mhalf) @ rho_AB @ np.kron(np.eye(dA), rB_mhalf)
    sigma = np.kron(np.eye(dA), rBC_half) @ np.kron(M_AB, np.eye(dC)) @ np.kron(np.eye(dA), rBC_half)
    r_half = safe_mat_pow(rho_ABC, 0.5, eps=0.0)
    ev = np.linalg.eigvalsh(0.5 * (r_half @ sigma @ r_half + (r_half @ sigma @ r_half).T))
    F = float(min(max(np.sum(np.sqrt(np.maximum(ev, 0.0))), 0.0), 1.0))
    return F, float(-np.log(max(F, 1e-15)))


def loop_algebra_exact(psi_s: np.ndarray, x_of_s: np.ndarray, loop_links: list[int],
                       A_idx: list[int], B_idx: list[int], C_idx: list[int], plaq_mask: int):
    L = len(loop_links)
    dim_L = 1 << L
    k_of_s = np.zeros(len(psi_s), dtype=np.int64)
    for pos, l in enumerate(loop_links):
        k_of_s |= ((x_of_s >> l) & 1) << pos
    p = np.bincount(k_of_s, weights=psi_s**2, minlength=dim_L)
    prod = psi_s * psi_s[np.arange(len(psi_s)) ^ plaq_mask]
    c = np.bincount(k_of_s, weights=prod, minlength=dim_L)
    W_exp = float(np.sum(prod))

    def ext(arr, bits):
        out = np.zeros_like(arr)
        for pos, b in enumerate(bits):
            out |= ((arr >> b) & 1) << pos
        return out

    xs = np.arange(dim_L, dtype=np.int64)
    a_id, b_id, c_id = ext(xs, A_idx), ext(xs, B_idx), ext(xs, C_idx)
    dA, dB, dC = 1 << len(A_idx), 1 << len(B_idx), 1 << len(C_idx)
    ab_id, bc_id = a_id * dB + b_id, b_id * dC + c_id
    p_AB = np.bincount(ab_id, weights=p, minlength=dA * dB)
    p_BC = np.bincount(bc_id, weights=p, minlength=dB * dC)
    p_B = np.bincount(b_id, weights=p, minlength=dB)
    q = np.zeros(dim_L, dtype=np.float64)
    for x in range(dim_L):
        pb = p_B[b_id[x]]
        if pb > 1e-15:
            q[x] = p_AB[ab_id[x]] * p_BC[bc_id[x]] / pb

    full_mask = dim_L - 1
    F_petz, S_M = 0.0, 0.0
    for x in range(dim_L):
        xb = x ^ full_mask
        if x < xb:
            a, b, cx = p[x], p[xb], c[x]
            u, v = q[x], q[xb]
            det_rho = max(a * b - cx * cx, 0.0)
            F_petz += float(np.sqrt(max(a * u + b * v + 2.0 * np.sqrt(det_rho * u * v), 0.0)))
            tr = a + b
            disc = np.sqrt(max((a - b) ** 2 + 4.0 * cx * cx, 0.0))
            for ev in (0.5 * (tr + disc), 0.5 * (tr - disc)):
                if ev > 1e-15:
                    S_M -= float(ev * np.log(ev))

    def shannon(d):
        d = d[d > 1e-15]
        return float(-np.sum(d * np.log(d)))

    H_p = shannon(p)
    I_cl = shannon(p_AB) + shannon(p_BC) - shannon(p_B) - H_p
    dS_coh = H_p - S_M
    I_alg = I_cl + dS_coh
    E_petz = float(-np.log(min(max(F_petz, 1e-15), 1.0)))
    F_bound = float(np.sqrt(0.5 * (1.0 + np.sqrt(max(1.0 - W_exp**2, 0.0)))))
    E_bound = float(-np.log(F_bound))
    w_abs = min(abs(W_exp), 1.0 - 1e-15)
    h2_w = -0.5 * (1 + w_abs) * np.log(0.5 * (1 + w_abs)) - 0.5 * (1 - w_abs) * np.log(0.5 * (1 - w_abs))
    coh_bound = float(np.log(2.0) - h2_w)
    return {
        "W": W_exp,
        "I_alg": I_alg,
        "I_cl": I_cl,
        "dS_coh": dS_coh,
        "coh_bound": coh_bound,
        "F_petz": F_petz,
        "E_petz": E_petz,
        "F_bound": F_bound,
        "E_bound": E_bound,
    }


def run_benchmarks() -> dict:
    out: dict = {}

    # 1. Link-space vs Dual-plaquette ED cross-check on 2x2
    duality_check = []
    for g in [0.2, 0.5, 1.0, 2.0]:
        Hd, *_ = dual_H_sparse(2, 2, g)
        ev_d, _ = eigh(Hd.toarray())
        Hl = link_H_sparse_2x2(g, lam=100.0)
        ev_l, _ = eigsh(Hl, k=3, which="SA")
        ev_l = np.sort(ev_l)
        duality_check.append({
            "g": g,
            "E0_dual": float(ev_d[0]),
            "E0_link": float(ev_l[0]),
            "abs_dE0": float(abs(ev_d[0] - ev_l[0])),
            "gap_dual": float(ev_d[1] - ev_d[0]),
            "gap_link": float(ev_l[1] - ev_l[0]),
            "abs_dGap": float(abs((ev_d[1] - ev_d[0]) - (ev_l[1] - ev_l[0]))),
        })
    out["duality_crosscheck_2x2"] = duality_check

    # 2. Full 15-point 2x2 sweep
    gs_2x2 = [0.05, 0.10, 0.20, 0.30, 0.40, 0.48, 0.50, 0.60, 0.70, 0.85, 1.00, 1.25, 1.50, 2.00, 2.50]
    _, x_tmp, nl2, h2, v2, pl2, _ = dual_H_sparse(2, 2, 1.0)
    A_links = pl2[0][1]
    C_links = pl2[3][1]
    B_links = [l for l in range(nl2) if l not in A_links and l not in C_links]
    loop2x2 = [h2[(0, 0)], h2[(1, 0)], v2[(2, 0)], v2[(2, 1)], h2[(1, 2)], h2[(0, 2)], v2[(0, 1)], v2[(0, 0)]]
    A2, B2, C2 = [0, 1], [2, 3, 6, 7], [4, 5]

    sweep_2x2 = []
    for g in gs_2x2:
        Hd, x_of_s, *_ = dual_H_sparse(2, 2, g)
        ev, vec = eigh(Hd.toarray())
        psi_s = vec[:, 0]
        if psi_s[0] < 0:
            psi_s = -psi_s
        gap = float(ev[1] - ev[0])
        def expB(mask):
            return float(np.sum(psi_s * psi_s[np.arange(16) ^ mask]))
        w11, w21, w12, w22 = expB(1), expB(3), expB(5), expB(15)
        chi22 = float(-np.log((w22 * w11) / (w21 * w12)))
        I_dual = vn_entropy(rdm_dense(psi_s, 4, [0])) + vn_entropy(rdm_dense(psi_s, 4, [3])) - vn_entropy(rdm_dense(psi_s, 4, [1, 2]))
        _, E_dual1 = pure_petz_error(psi_s, 4, [0], [1, 2], [3])
        psi_l = np.zeros(1 << nl2, dtype=np.float64)
        for s in range(16):
            psi_l[x_of_s[s]] = psi_s[s]
        I_ehs = vn_entropy(rdm_dense(psi_l, nl2, A_links)) + vn_entropy(rdm_dense(psi_l, nl2, C_links)) - vn_entropy(rdm_dense(psi_l, nl2, B_links))
        _, E_ehs1 = pure_petz_error(psi_l, nl2, A_links, B_links, C_links)
        alg = loop_algebra_exact(psi_s, x_of_s, loop2x2, A2, B2, C2, 15)
        sweep_2x2.append({
            "g": g, "E0": float(ev[0]), "gap": gap,
            "w11": w11, "w21": w21, "w22": w22, "chi22": chi22,
            "I_dual": I_dual, "E_dual1": E_dual1,
            "I_ehs": I_ehs, "E_ehs1": E_ehs1,
            **alg,
        })
    out["sweep_2x2"] = sweep_2x2

    # Spearman correlations on v1 window (g >= 0.50) vs full window
    def corr_summary(rows):
        inv_sig = [1.0 / r["chi22"] for r in rows]
        inv_gap = [1.0 / r["gap"] for r in rows]
        res = {}
        for key in ["E_dual1", "E_ehs1", "E_petz", "dS_coh"]:
            vals = [r[key] for r in rows]
            res[key] = {
                "rho_inv_chi": float(spearmanr(inv_sig, vals).statistic),
                "rho_inv_gap": float(spearmanr(inv_gap, vals).statistic),
            }
        return res

    out["spearman_2x2_v1_window"] = corr_summary([r for r in sweep_2x2 if r["g"] >= 0.50])
    out["spearman_2x2_full_window"] = corr_summary(sweep_2x2)

    # 3. 3x2 open lattice (vertex-disjoint opposite corners vs embedded 8-link ring)
    gs_3x2 = [0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.65, 0.80, 1.00, 1.50, 2.00]
    _, _, _, h32, v32, pl32, _ = dual_H_sparse(3, 2, 1.0)
    A32_links, C32_links = pl32[0][1], pl32[5][1]
    ring32 = [h32[(0, 0)], h32[(1, 0)], v32[(2, 0)], v32[(2, 1)], h32[(1, 2)], h32[(0, 2)], v32[(0, 1)], v32[(0, 0)]]
    pmask32 = (1 << 0) | (1 << 1) | (1 << 3) | (1 << 4)
    sweep_3x2 = []
    for g in gs_3x2:
        Hd, x_of_s, *_ = dual_H_sparse(3, 2, g)
        ev, vec = eigh(Hd.toarray())
        psi_s = vec[:, 0]
        if psi_s[0] < 0: psi_s = -psi_s
        rA = rdm_sparse_link(psi_s, x_of_s, A32_links)
        rC = rdm_sparse_link(psi_s, x_of_s, C32_links)
        rAC = rdm_sparse_link(psi_s, x_of_s, A32_links + C32_links)
        I_ehs_AC = vn_entropy(rA) + vn_entropy(rC) - vn_entropy(rAC)
        _, E_ehs0 = mixed_petz_error(rAC, 16, 1, 16)
        rho_d_ABC = rdm_dense(psi_s, 6, [0, 1, 3, 5])
        _, E_dual1 = mixed_petz_error(rho_d_ABC, 2, 4, 2)
        alg = loop_algebra_exact(psi_s, x_of_s, ring32, A2, B2, C2, pmask32)
        sweep_3x2.append({
            "g": g, "gap": float(ev[1] - ev[0]),
            "I_ehs_AC": I_ehs_AC, "E_ehs0": E_ehs0, "E_dual1": E_dual1,
            "E_ring_alg": alg["E_petz"], "E_ring_bound": alg["E_bound"], "dS_coh_ring": alg["dS_coh"],
        })
    out["sweep_3x2"] = sweep_3x2

    # 4. 3x3 open lattice bulk-embedded 8-link Levin-Wen ring (dim = 512)
    _, _, _, h33, v33, _, _ = dual_H_sparse(3, 3, 1.0)
    ring33 = [h33[(0, 0)], h33[(1, 0)], v33[(2, 0)], v33[(2, 1)], h33[(1, 2)], h33[(0, 2)], v33[(0, 1)], v33[(0, 0)]]
    pmask33 = (1 << 0) | (1 << 1) | (1 << 3) | (1 << 4)
    sweep_3x3 = []
    for g in [0.05, 0.20, 0.40, 0.50, 0.65, 0.80, 1.00, 1.50, 2.00]:
        Hd, x_of_s, *_ = dual_H_sparse(3, 3, g)
        ev, vec = eigh(Hd.toarray())
        psi_s = vec[:, 0]
        if psi_s[0] < 0: psi_s = -psi_s
        alg = loop_algebra_exact(psi_s, x_of_s, ring33, A2, B2, C2, pmask33)
        sweep_3x3.append({"g": g, "gap": float(ev[1] - ev[0]), **alg})
    out["sweep_3x3_bulk_ring"] = sweep_3x3

    # 5. Fixed-coupling equal-perimeter geometry sweep on 4x3 open lattice (dim = 4096)
    def rect_loop(Lx, x0, y0, rx, ry, hl, vl):
        links = (
            [hl[(x, y0)] for x in range(x0, x0 + rx)]
            + [vl[(x0 + rx, y)] for y in range(y0, y0 + ry)]
            + [hl[(x, y0 + ry)] for x in range(x0 + rx - 1, x0 - 1, -1)]
            + [vl[(x0, y)] for y in range(y0 + ry - 1, y0 - 1, -1)]
        )
        A = list(range(0, rx))
        B = list(range(rx, rx + ry)) + list(range(2 * rx + ry, 2 * rx + 2 * ry))
        C = list(range(rx + ry, 2 * rx + ry))
        pm = 0
        for py in range(y0, y0 + ry):
            for px in range(x0, x0 + rx):
                pm |= 1 << (py * Lx + px)
        return links, A, B, C, pm

    fixed_g_4x3 = []
    for g in [0.40, 0.60, 0.80, 1.00, 1.20]:
        Hd, x_of_s, _, hl, vl, _, _ = dual_H_sparse(4, 3, g)
        ev, vec = eigsh(Hd, k=2, which="SA")
        idx = np.argsort(ev)
        psi_s = vec[:, idx[0]]
        if psi_s[0] < 0: psi_s = -psi_s
        gap = float(ev[idx[1]] - ev[idx[0]])
        loops = {}
        for name, x0, y0, rx, ry in [
            ("3x1_P8_A3", 0, 1, 3, 1),
            ("2x2_P8_A4", 1, 0, 2, 2),
            ("4x1_P10_A4", 0, 1, 4, 1),
            ("3x2_P10_A6", 0, 0, 3, 2),
        ]:
            links, A, B, C, pm = rect_loop(4, x0, y0, rx, ry, hl, vl)
            loops[name] = loop_algebra_exact(psi_s, x_of_s, links, A, B, C, pm)
        fixed_g_4x3.append({"g": g, "gap": gap, "loops": loops})
    out["fixed_coupling_4x3"] = fixed_g_4x3

    # 6. 2x2 periodic torus Kramers-Wannier self-duality sweep
    def torus_2x2(g: float):
        def hl(x, y): return (y % 2) * 2 + (x % 2)
        def vl(x, y): return 4 + (y % 2) * 2 + (x % 2)
        pm = [(1 << hl(x, y)) | (1 << vl(x + 1, y)) | (1 << hl(x, y + 1)) | (1 << vl(x, y)) for y in range(2) for x in range(2)]
        x_of_s = [0] * 8
        for s in range(8):
            x = 0
            for p in range(3):
                if (s >> p) & 1: x ^= pm[p]
            x_of_s[s] = x
        H = np.zeros((8, 8), dtype=np.float64)
        for s in range(8):
            H[s, s] = -g * (8 - 2 * int(x_of_s[s]).bit_count())
            for p in range(3):
                H[s ^ (1 << p), s] += -1.0 / g
            H[s ^ 7, s] += -1.0 / g
        return H, x_of_s

    torus_rows = []
    gc = 1.0 / np.sqrt(2.0)
    for g in [0.10, 0.25, 0.35, 0.50, gc, 1.00, 1.0 / (2 * 0.35), 2.00, 5.00]:
        Ht, xt = torus_2x2(g)
        ev, vec = eigh(Ht)
        psi_s = vec[:, 0]
        psi_l = np.zeros(256, dtype=np.float64)
        for s in range(8): psi_l[xt[s]] = psi_s[s]
        I_tor = vn_entropy(rdm_dense(psi_l, 8, [0, 1])) + vn_entropy(rdm_dense(psi_l, 8, [2, 3])) - vn_entropy(rdm_dense(psi_l, 8, [4, 5, 6, 7]))
        _, E_tor = pure_petz_error(psi_l, 8, [0, 1], [4, 5, 6, 7], [2, 3])
        # Check exact closed-form gap
        S = 32.0 * g**2 + 8.0 / g**2
        disc = np.sqrt(max(S * S - 512.0, 0.0))
        E0_exact = -np.sqrt(S + disc)
        E1_exact = -np.sqrt(S - disc)
        torus_rows.append({
            "g": float(g), "g_dual": float(1.0 / (2.0 * g)),
            "E0": float(ev[0]), "E0_exact": float(E0_exact),
            "gap": float(ev[1] - ev[0]), "gap_exact": float(E1_exact - E0_exact),
            "I_torus": I_tor, "E_torus": E_tor,
        })
    out["torus_2x2_self_duality"] = torus_rows

    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "ed_benchmarks.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved ED benchmarks to {out_path}")
    return out


if __name__ == "__main__":
    run_benchmarks()
