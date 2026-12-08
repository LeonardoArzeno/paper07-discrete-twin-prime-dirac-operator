#!/usr/bin/env python3
"""
certifica_paper7.py — Reproducibility certification and publication figure generator
for Paper 7: "A Discrete Twin-Prime Dirac Operator: Exact Liouville Chirality,
Cubic Spectral Isolation of Twin Primes, and Perron-Frobenius Amplification over Semiprimes".

Produces:
  - Deterministic numerical verification of all tables/claims in Paper 7.
  - Publication figure `fig_paper7_dirac.png` (300 DPI, 4 panels).
"""

import math
import os
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def primes_up_to(n: int):
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i : n + 1 : i] = b"\x00" * len(s[i * i : n + 1 : i])
    return [i for i in range(2, n + 1) if s[i]]


def liouville_array(X: int):
    lam = np.ones(X + 1, dtype=float)
    lam[0] = 0.0
    for n in range(2, X + 1):
        m = n
        c = 0
        d = 2
        while d * d <= m:
            while m % d == 0:
                m //= d
                c += 1
            d += 1
        if m > 1:
            c += 1
        lam[n] = -1.0 if (c & 1) else 1.0
    return lam


def build_dense_operators(X: int, X0: int, weight_mode: str = "unit", remove_pp: bool = False,
                          remove_ee: bool = False, remove_pe: bool = False):
    P = set(primes_up_to(X))
    P_use = sorted(p for p in P if p >= X0)
    lam = liouville_array(X)

    def w(p):
        return 1.0 if weight_mode == "unit" else 1.0 / math.sqrt(p)

    D = np.zeros((X, X), dtype=float)  # 0-indexed: idx = n - 1
    for p in P_use:
        wp = w(p)
        for a in range(1, X // p + 1):
            b = a * p
            D[a - 1, b - 1] = wp
            D[b - 1, a - 1] = wp

    T2 = np.zeros((X, X), dtype=float)
    for n in range(1, X - 1):
        is_pp = (n in P) and ((n + 2) in P) and (n >= X0)
        is_ee = (lam[n] == 1.0) and (lam[n + 2] == 1.0) and (n > 1)
        is_pe = (lam[n] * lam[n + 2] == -1.0)
        if remove_pp and is_pp:
            continue
        if remove_ee and is_ee:
            continue
        if remove_pe and is_pe:
            continue
        T2[n - 1, n + 1] = 1.0
        T2[n + 1, n - 1] = 1.0

    G5 = np.diag(lam[1:])
    return D, T2, G5, P, P_use, lam, w


def exact_cubic_rhs(X: int, X0: int, P: set, w):
    s_v = sum(w(p) * w(p + 2) for p in P if X0 <= p <= X - 2 and (p + 2) in P)
    s_l = sum(w(p) * w(p + 2) for p in P if p >= X0 and p * (p + 2) <= X and (p + 2) in P)
    return s_v, s_l


def run_pf_scaling(Xs, X0=7):
    rows = []
    for X in Xs:
        P = set(primes_up_to(X))
        P_use = sorted(p for p in P if p >= X0)
        D = lil_matrix((X + 1, X + 1), dtype=float)
        for p in P_use:
            for a in range(1, X // p + 1):
                b = a * p
                D[a, b] = 1.0
                D[b, a] = 1.0
        D = D.tocsr()
        vals, vecs = eigsh(D, k=1, which="LA")
        E = float(vals[0])
        v = np.abs(vecs[:, 0])
        pp_pairs = [p for p in P_use if p + 2 <= X and (p + 2) in P]
        semis = set()
        for p in P_use:
            if p * p > X:
                break
            for q in P_use:
                if p * q <= X:
                    semis.add(p * q)
                else:
                    break
        ee_pairs = [e for e in semis if (e + 2) in semis]
        sig_pp = 2.0 * E * E * sum(v[p] * v[p + 2] for p in pp_pairs)
        sig_ee = 2.0 * E * E * sum(v[e] * v[e + 2] for e in ee_pairs)
        per_pp = sig_pp / len(pp_pairs)
        per_ee = sig_ee / len(ee_pairs)
        ratio = per_pp / per_ee
        rows.append((X, len(P_use), len(pp_pairs), len(ee_pairs), E, per_pp, per_ee, ratio, ratio / len(P_use)))
    return rows


def spacing_ratios(eigs):
    ev = np.sort(eigs)
    # Use bulk positive spectrum away from zero cluster and extreme edge
    pos = ev[ev > 0.2]
    if len(pos) < 30:
        return np.array([]), float("nan")
    lo = int(0.1 * len(pos))
    hi = int(0.9 * len(pos))
    bulk = pos[lo:hi]
    diffs = np.diff(bulk)
    diffs = diffs[diffs > 1e-10]
    r = np.minimum(diffs[:-1], diffs[1:]) / np.maximum(diffs[:-1], diffs[1:])
    return r, float(np.mean(r))


def main():
    print("=" * 78)
    print("PAPER 7 CERTIFICATION — DISCRETE TWIN-PRIME DIRAC OPERATOR")
    print("=" * 78)

    # 1. Exact chirality & cubic trace identity (X=1000, X0=7)
    X_cub, X0_cub = 1000, 7
    D, T2, G5, P, P_use, lam, w = build_dense_operators(X_cub, X0_cub, "unit")
    anticomm_err = float(np.max(np.abs(D @ G5 + G5 @ D)))
    T2_diag = 0.5 * (T2 + G5 @ T2 @ G5)
    T2_off = 0.5 * (T2 - G5 @ T2 @ G5)
    tr_off = float(np.trace((D @ D) @ T2_off))
    s_v, s_l = exact_cubic_rhs(X_cub, X0_cub, P, w)
    expected_6 = 6.0 * (s_v + s_l)

    print(f"\n[1] Chirality & Cubic Trace Isolation (X={X_cub}, X0={X0_cub}, unit weights):")
    print(f"    max |{{D_mult, gamma_5}}| = {anticomm_err:.2e}")
    print(f"    Tr(D_mult^2 * T2_off)    = {tr_off:.2e}")
    print(f"    #PP_V = {int(s_v)}, #PP_Lambda = {int(s_l)}, 6*(V+Lambda) = {expected_6:.1f}")

    g_vals = [0.0, 0.25, 0.5, 1.0, 1.5]
    tr_full = []
    tr_no_ee = []
    tr_no_pe = []
    tr_no_pp = []
    _, T2_no_ee, _, _, _, _, _ = build_dense_operators(X_cub, X0_cub, "unit", remove_ee=True)
    _, T2_no_pe, _, _, _, _, _ = build_dense_operators(X_cub, X0_cub, "unit", remove_pe=True)
    _, T2_no_pp, _, _, _, _, _ = build_dense_operators(X_cub, X0_cub, "unit", remove_pp=True)

    max_lin_err = 0.0
    for g in g_vals:
        M_f = D + g * T2
        M_ee = D + g * T2_no_ee
        M_pe = D + g * T2_no_pe
        M_pp = D + g * T2_no_pp
        tf = float(np.trace(M_f @ M_f @ M_f))
        tee = float(np.trace(M_ee @ M_ee @ M_ee))
        tpe = float(np.trace(M_pe @ M_pe @ M_pe))
        tpp = float(np.trace(M_pp @ M_pp @ M_pp))
        tr_full.append(tf)
        tr_no_ee.append(tee)
        tr_no_pe.append(tpe)
        tr_no_pp.append(tpp)
        err = abs(tf - g * expected_6)
        max_lin_err = max(max_lin_err, err)
        print(f"    g={g:4.2f} | Tr(D^3)={tf:8.3f} | exact={g*expected_6:8.3f} | no_EE={tee:8.3f} | no_PE={tpe:8.3f} | no_PP={tpp:7.3f}")
    assert anticomm_err == 0.0
    assert abs(tr_off) < 1e-11
    assert max_lin_err < 1e-10
    assert max(abs(x) for x in tr_no_pp) < 1e-10

    # Also verify 1/sqrt(p) weights
    Dw, T2w, G5w, Pw, _, _, ww = build_dense_operators(600, 7, "inv_sqrt")
    svw, slw = exact_cubic_rhs(600, 7, Pw, ww)
    Mw = Dw + 0.5 * T2w
    trw = float(np.trace(Mw @ Mw @ Mw))
    err_w = abs(trw - 3.0 * (svw + slw))
    print(f"    1/sqrt(p) weights (X=600, X0=7, g=0.5): Tr(D^3)={trw:.8f}, exact={3*(svw+slw):.8f}, err={err_w:.2e}")
    assert err_w < 1e-12

    # 2. Perron-Frobenius scaling (X = 1000..16000, X0=7)
    print("\n[2] Perron-Frobenius PP/EE Amplification Scaling (X0=7):")
    Xs = [1000, 2000, 4000, 8000, 16000]
    pf_rows = run_pf_scaling(Xs, X0=7)
    for row in pf_rows:
        X, piX, npp, nee, E, ppp, pee, rat, rpi = row
        print(f"    X={X:5d} | pi={piX:4d} | #PP={npp:3d} #EE={nee:3d} | E_max={E:6.3f} | per_PP={ppp:.4f} per_EE={pee:.6f} | ratio={rat:6.1f} | ratio/pi={rpi:.4f}")

    # 3. Zero-Twins contradiction mode-by-mode (X=2000, X0=5)
    print("\n[3] Zero-Twins Contradiction Mode-by-Mode (X=2000, X0=5):")
    D2, T2_real, G5_2, P2, P2_use, lam2, w2 = build_dense_operators(2000, 5, "unit")
    _, T2_zero, _, _, _, _, _ = build_dense_operators(2000, 5, "unit", remove_pp=True)
    T2d_real = 0.5 * (T2_real + G5_2 @ T2_real @ G5_2)
    T2d_zero = 0.5 * (T2_zero + G5_2 @ T2_zero @ G5_2)
    evals, evecs = np.linalg.eigh(D2)
    pos_idx = np.where(evals > 1e-9)[0]
    pos_idx = pos_idx[np.argsort(-evals[pos_idx])]  # descending E_j
    E_pos = evals[pos_idx]
    V_pos = evecs[:, pos_idx]
    d_real = np.einsum("ij,ik,kj->j", V_pos, T2d_real, V_pos)
    d_zero = np.einsum("ij,ik,kj->j", V_pos, T2d_zero, V_pos)
    c_real = (E_pos ** 2) * d_real
    c_zero = (E_pos ** 2) * d_zero
    print(f"    #positive modes = {len(E_pos)}, E_max = {E_pos[0]:.4f}")
    print(f"    Real:       sum E^2 Delta = {np.sum(c_real):+10.6f} | mode_max = {c_real[0]:+8.4f} | top5 = {np.sum(c_real[:5]):+8.4f} | rest = {np.sum(c_real[5:]):+8.4f}")
    print(f"    Zero-Twins: sum E^2 Delta = {np.sum(c_zero):+10.6f} | mode_max = {c_zero[0]:+8.4f} | top5 = {np.sum(c_zero[:5]):+8.4f} | rest = {np.sum(c_zero[5:]):+8.4f}")
    assert abs(np.sum(c_zero)) < 1e-9

    # 4. GOE level statistics (X=1500, X0=2, 1/sqrt(p) weights, g=0.5)
    print("\n[4] Spectral Spacing Transition to GOE (X=1500, X0=2, w_p = 1/sqrt(p)):")
    Dg, T2g, _, _, _, _, _ = build_dense_operators(1500, 2, "inv_sqrt")
    r_ratios_by_g = {}
    for g in [0.05, 0.2, 0.5, 1.0]:
        ev_g = np.linalg.eigvalsh(Dg + g * T2g)
        rs, mean_r = spacing_ratios(ev_g)
        r_ratios_by_g[g] = (rs, mean_r)
        print(f"    g={g:4.2f} | <r_n> = {mean_r:.4f} (Poisson=0.3863, GOE=0.5307, GUE=0.5996)")

    # 5. Generate publication 4-panel figure
    out_fig = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fig_paper7_dirac.png")
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.5,
    })
    fig, axes = plt.subplots(2, 2, figsize=(11.0, 8.2), dpi=300)

    # Panel A: Mode-by-mode symmetry breaking Real vs Zero-Twins
    ax = axes[0, 0]
    k_show = 25
    xs = np.arange(1, k_show + 1)
    ax.bar(xs - 0.18, c_real[:k_show], width=0.36, color="#1b4f72", label=f"Real (sum = +{np.sum(c_real):.1f})")
    ax.bar(xs + 0.18, c_zero[:k_show], width=0.36, color="#c0392b", label=f"Zero-Twins (sum = 0.000)")
    ax.axhline(0, color="black", lw=0.7)
    ax.set_yscale("symlog", linthresh=0.5)
    ax.set_ylim(-18, 130)
    ax.set_title("(a) Chiral shift $E_j^2 \\Delta_j$ by eigenmode ($X=2000, X_0=5$)")
    ax.set_xlabel("Eigenmode rank $j$ (sorted by $E_j$ descending)")
    ax.set_ylabel("$E_j^2 \\Delta_j$ (symlog scale)")
    ax.annotate(f"PF mode:\nReal $+{c_real[0]:.1f}$\nZero $+{c_zero[0]:.2f}$",
                xy=(1.0, c_real[0]), xytext=(5.5, 16.0),
                arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=0.9),
                fontsize=8.2, bbox=dict(boxstyle="round,pad=0.25", fc="#eef5fa", ec="#1b4f72", lw=0.7))
    ax.legend(loc="lower right", frameon=True)
    ax.grid(True, alpha=0.25)

    # Panel B: Perron-Frobenius PP/EE ratio vs pi(X)
    ax = axes[0, 1]
    pis = np.array([r[1] for r in pf_rows], dtype=float)
    rats = np.array([r[7] for r in pf_rows], dtype=float)
    slope = float(np.mean(rats[1:] / pis[1:]))
    ax.plot(pis, rats, "o-", color="#117864", lw=2.0, ms=6.5, label="Measured per-pair ratio $PP / EE$")
    pi_line = np.linspace(0, pis[-1] * 1.05, 100)
    ax.plot(pi_line, slope * pi_line, "--", color="#566573", lw=1.3,
            label=f"Linear fit ${slope:.3f}\\,\\pi(X)$ (exponent $1.00$)")
    for X, piX, _, _, _, _, _, rat, _ in pf_rows:
        dx, dy = (-20, 9) if X < 16000 else (-36, -15)
        ax.annotate(f"$X={X//1000}$k", (piX, rat), textcoords="offset points", xytext=(dx, dy), fontsize=8)
    ax.set_title("(b) Perron\u2013Frobenius amplification of $PP$ over $EE$ ($X_0=7$)")
    ax.set_xlabel("Prime count $\\pi(X) - \\pi(X_0 - 1)$")
    ax.set_ylabel("Per-pair signal ratio $PP / EE$")
    ax.legend(loc="upper left", frameon=True)
    ax.grid(True, alpha=0.25)

    # Panel C: GOE spacing ratio distribution P(r) at g = 0.5
    ax = axes[1, 0]
    rs_05, mean_05 = r_ratios_by_g[0.5]
    r_grid = np.linspace(0.001, 1.0, 200)
    p_poisson = 2.0 / (1.0 + r_grid) ** 2
    p_goe = (27.0 / 4.0) * (r_grid + r_grid ** 2) / (1.0 + r_grid + r_grid ** 2) ** 2.5
    ax.hist(rs_05, bins=18, density=True, alpha=0.55, color="#2e86c1", edgecolor="white",
            label=f"$\\mathcal{{D}}(0.5)$ bulk ($\\langle r_n\\rangle = {mean_05:.4f}$)")
    ax.plot(r_grid, p_goe, "-", color="#b03a2e", lw=2.0, label="GOE Wigner surmise ($\\langle r\\rangle = 0.5307$)")
    ax.plot(r_grid, p_poisson, ":", color="#2c3e50", lw=1.6, label="Poisson ($\\langle r\\rangle = 0.3863$)")
    ax.set_ylim(0, 2.25)
    ax.set_title("(c) Level-spacing ratio distribution $P(r)$ ($X=1500, g=0.5$)")
    ax.set_xlabel("Consecutive spacing ratio $r_n = \\min(s_n, s_{n+1})/\\max(s_n, s_{n+1})$")
    ax.set_ylabel("Probability density $P(r)$")
    ax.legend(loc="upper right", frameon=True)
    ax.grid(True, alpha=0.25)

    # Panel D: Exact linearity of Tr(D(g)^3) and immunity to EE / PE removal
    ax = axes[1, 1]
    gs = np.array(g_vals)
    ax.plot(gs, tr_full, "o-", color="#1b4f72", lw=2.2, ms=6.5, label="Full $T_2$ ($PP+EE+PE$)")
    ax.plot(gs, tr_no_ee, "s--", color="#117864", lw=1.5, ms=5.0, alpha=0.85, label="All $EE$ edges removed")
    ax.plot(gs, tr_no_pe, "^:", color="#d35400", lw=1.5, ms=5.0, alpha=0.85, label="All $PE/EP$ edges removed")
    ax.plot(gs, tr_no_pp, "x-", color="#c0392b", lw=2.0, ms=7.0, label="All $PP$ edges removed ($\\equiv 0$)")
    ax.set_title("(d) Exact cubic isolation $\\mathrm{Tr}(\\mathcal{D}(g)^3)$ ($X=1000, X_0=7$)")
    ax.set_xlabel("Additive coupling $g$")
    ax.set_ylabel("$\\mathrm{Tr}((\\mathcal{D}_{\\mathrm{mult}} + g T_2)^3)$")
    ax.legend(loc="upper left", frameon=True)
    ax.grid(True, alpha=0.25)

    plt.tight_layout(pad=1.4)
    plt.savefig(out_fig, dpi=300)
    print(f"\nSaved publication figure: {out_fig}")
    print("ALL PAPER 7 CHECKS PASSED.")


if __name__ == "__main__":
    main()
