#!/usr/bin/env python3
"""
Standalone generator for figures/scaled_robin_rh_diagnostic.png.

Reads ONLY repository-tracked data (data/witness.json and data/ca_profile_midpoints.csv)
and invokes the 384-bit Arb verifier routines from verification/verify_analytic_rh.py.
Outputs a crisp, palette-optimized 3-panel PNG (<= 150,000 bytes) with zero em/en dashes.
"""

import os

os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")

import csv
import io
import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.axes_grid1.inset_locator import inset_axes
import numpy as np
from PIL import Image
from flint import arb, ctx

ctx.prec = 384

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_JSON = REPO_ROOT / "data" / "witness.json"
PROFILES_CSV = REPO_ROOT / "data" / "ca_profile_midpoints.csv"
OUT_PNG = REPO_ROOT / "figures" / "scaled_robin_rh_diagnostic.png"

sys.path.insert(0, str(REPO_ROOT / "verification"))
import verify_analytic_rh as varh

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.8,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.8,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "figure.facecolor": "white",
    "axes.facecolor": "#fcfcfd",
})


def arb_to_float(x: arb) -> float:
    return float(x.mid())


def parse_arb_str(s: str) -> float:
    s = s.strip()
    if s.startswith("["):
        s = s[1:].split("+/-")[0].strip()
    return float(s)


def build_figure() -> None:
    print("Computing exact 384-bit Arb curves for scaled_robin_rh_diagnostic.png...", flush=True)

    doc = json.loads(WITNESS_JSON.read_text(encoding="utf-8"))
    heights, rows = varh.unpack_witness(doc)
    zeros = [varh.crossing_hardy_z(k) for k in heights]

    beta = arb.const_euler() + 2 - (4 * arb.pi()).log()
    lead = arb(8).sqrt() - 2
    K = arb(2).sqrt() * (2 + arb(2).log()) - 2
    C = 3 * (arb(3).root(3) - 1) / 2

    def D_base(t_val: arb, coeff: arb) -> arb:
        return (lead - beta) - (K + beta) / t_val + C * (-t_val / 6).exp() - coeff / (t_val * t_val)

    c544 = varh.q(544, 100)
    c618 = varh.q(618, 100)
    t_cells, lb_544, lb_618 = [], [], []
    for j, p, n in rows:
        left = varh.q(j, 1 << p)
        radius = varh.q(1, 2 << p)
        center = left + radius
        right = left + 2 * radius
        d1_sum = arb(0)
        d2_sum = arb(0)
        for g, weight, re_c, im_c in zeros[:n]:
            sn, cs = (g * center).sin_cos()
            v1 = (weight * (arb(1) - cs - g * radius)).lower()
            v2 = (weight * (arb(1) - re_c * cs - im_c * sn - g * radius)).lower()
            if v1 > 0:
                d1_sum += v1
            if v2 > 0:
                d2_sum += v2
        t_cells.append(arb_to_float(center))
        lb_544.append(arb_to_float((D_base(left, c544) + d1_sum + d2_sum / right).lower()))
        lb_618.append(arb_to_float((D_base(left, c618) + d1_sum + d2_sum / right).lower()))

    t_cells_arr = np.array(t_cells)
    lb_544_arr = np.array(lb_544)
    lb_618_arr = np.array(lb_618)

    # Local lower envelope in 0.5-wide bins (visual guide joining bin minima)
    bin_edges = np.linspace(21.0, 40.0, 39)
    env_t, env_544, env_618 = [], [], []
    for b0, b1 in zip(bin_edges[:-1], bin_edges[1:]):
        mask = (t_cells_arr >= b0) & (t_cells_arr <= b1)
        if np.any(mask):
            env_t.append(0.5 * (b0 + b1))
            env_544.append(float(np.min(lb_544_arr[mask])))
            env_618.append(float(np.min(lb_618_arr[mask])))

    t_tail = np.linspace(40.0, 45.0, 40)
    tail_544 = [arb_to_float(D_base(arb(f"{tv:.6f}"), c544).lower()) for tv in t_tail]
    tail_618 = [arb_to_float(D_base(arb(f"{tv:.6f}"), c618).lower()) for tv in t_tail]

    # Panel B: Signed remainder cost envelopes Q_A(t), Q_B(t) and CA profile midpoints
    an = varh.certify_analytic_remainder()
    Y = arb(10) ** 19
    h_arb = Y.log()
    h_flt = arb_to_float(h_arb)

    pi = arb.pi()
    s_sch = arb(1) / (8 * pi)
    t0 = arb(21)
    x_lbs = {2: arb(50566), 3: arb(1555), 4: arb(265), 5: arb(90)}
    fac = {
        m: arb(1) / ((arb(1) - arb(1) / x_lbs[m]) * (arb(1) - arb(1) / (2 * x_lbs[m] ** m)))
        for m in (2, 3, 4, 5)
    }
    B_m = {2: varh.q(195, 100), 3: varh.q(195, 100), 4: varh.q(206, 100), 5: varh.q(206, 100)}
    Km = {m: B_m[m] * varh.q(2 * m, 2 * m - 1) * fac[m] * arb(m).root(2 * m) for m in (2, 3, 4, 5)}
    p2_poly, _ = varh.build_layer_poly(2, t0, h_arb, lead, K, C)
    p3_coef = an["p3_coef"]
    kappa4 = an["kappa4"]
    H6_21 = an["H6_21"]
    sch38 = an["sch38"]
    schI_B = an["schI_B"]
    delta_ub = an["delta_ub"]
    U_abs_ub = an["U_abs_ub"]
    L_err_A = varh.q(145, 100)

    def Q_envelope(t_val: arb, branch: int) -> float:
        r_ev = (t_val / 2).exp()
        D_ev = s_sch * (t_val * t_val) if branch else B_m[2]
        L_ev = (D_ev + delta_ub) if branch else L_err_A
        tot = (
            -p2_poly(arb(1) / t_val)
            - p3_coef * t_val * (-t_val / 6).exp()
            + varh.q(6, 5) * H6_21 * (t_val * t_val) * (-t_val / 3).exp()
            + arb(4) * beta
            + sch38
            + (arb(1) + sum(fac[m] / m for m in (2, 3, 4))) * (t_val * t_val) * (-t_val / 2).exp()
            + (2 * pi).log() * (t_val * t_val) * (-t_val / 2).exp()
            + (schI_B if branch else arb(0))
        )
        bnd = D_ev * (t_val * t_val) / (r_ev * r_ev)
        for m in (2, 3, 4, 5):
            rate_m = varh.q(m - 1, 2 * m)
            sc = (t_val * t_val) * (-rate_m * t_val).exp()
            tot += (Km[m] - (kappa4 if m == 2 else arb(0))) * sc
            z_m = (arb(1) / (x_lbs[m] ** 2) + arb(1) / (2 * (r_ev * r_ev))) if m < 5 else (fac[5] - arb(1))
            bnd += z_m * (B_m[m] + (D_ev if branch else arb(0))) * arb(m).root(2 * m) * sc
        tot += bnd + (D_ev * D_ev) * (t_val * t_val) / r_ev
        es = D_ev / r_ev
        el = L_ev / r_ev
        m1 = L_ev / (2 * (arb(1) - el).sqrt())
        m2 = D_ev / ((arb(1) - es) * t_val)
        u_st = U_abs_ub / (r_ev * t_val)
        if branch:
            tot += delta_ub * D_ev * (t_val * t_val) / (2 * r_ev * ((arb(1) - es) ** varh.q(3, 2)))
        tot += U_abs_ub * (m1 + m2 + m1 * m2 / r_ev) * (t_val * t_val) / r_ev
        tot += (arb(1) + el).sqrt() * (delta_ub * delta_ub) * (t_val * t_val) / (2 * r_ev * ((arb(1) - es) ** 2))
        tot += (arb(1) + el).sqrt() * (arb(1) + (es / t_val if branch else arb(0))) * u_st.exp() * (U_abs_ub**2) * t_val / (2 * r_ev)
        return arb_to_float(tot)

    t_regA = np.linspace(21.0, h_flt, 80)
    q_regA = [Q_envelope(arb(f"{tv:.6f}"), 0) for tv in t_regA]
    t_regB = np.linspace(h_flt, 54.0, 35)
    q_regB = [Q_envelope(arb(f"{tv:.6f}"), 1) for tv in t_regB]

    prof_t_in, prof_q_in, prof_t_out, prof_q_out = [], [], [], []
    with PROFILES_CSV.open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            tv = parse_arb_str(row["t"])
            qm = 0.5 * (parse_arb_str(row["cost_lower"]) + parse_arb_str(row["cost_upper"]))
            if int(row["domain"]) == 1:
                prof_t_in.append(tv)
                prof_q_in.append(qm)
            else:
                prof_t_out.append(tv)
                prof_q_out.append(qm)

    # Panel C: Buthe [1427, 10^19] small-domain repair
    primes_1500 = varh.sieve_primes(1505)
    th_map = {}
    th_acc = arb(0)
    for p in primes_1500:
        th_map[p] = (th_acc, th_acc + arb(p).log())
        th_acc = th_acc + arb(p).log()

    p_before = max(p for p in primes_1500 if p <= 1400)
    p_in = [p for p in primes_1500 if 1400 < p <= 1500]
    bounds_c = [1400.0] + [float(p) for p in p_in] + [1500.0]
    segs_x, segs_y = [], []
    cur_th = th_map[p_before][1]
    for idx_s in range(len(bounds_c) - 1):
        xa, xb = bounds_c[idx_s], bounds_c[idx_s + 1]
        xs = np.linspace(xa, xb, 24)
        ys = [(x - arb_to_float(cur_th)) / math.sqrt(x) for x in xs]
        segs_x.append(xs)
        segs_y.append(ys)
        if idx_s < len(p_in):
            cur_th = th_map[p_in[idx_s]][1]

    y_1423_minus = arb_to_float((arb(1423) - th_map[1423][0]) / arb(1423).sqrt())
    y_1426_9 = arb_to_float((varh.q(14269, 10) - th_map[1423][1]) / varh.q(14269, 10).sqrt())
    y_1427_minus = arb_to_float((arb(1427) - th_map[1423][1]) / arb(1427).sqrt())

    # Assemble 3-panel figure
    fig, axes = plt.subplots(1, 3, figsize=(16.5, 5.2))
    fig.subplots_adjust(wspace=0.27, top=0.84, bottom=0.17, left=0.055, right=0.985)

    # Panel A
    ax = axes[0]
    ax.plot(t_cells_arr, lb_544_arr, "-", color="#0f766e", linewidth=0.5, alpha=0.18, zorder=2)
    ax.plot(t_cells_arr, lb_618_arr, "-", color="#d97706", linewidth=0.5, alpha=0.14, zorder=1)
    ax.plot(env_t, env_544, "-", color="#0f766e", linewidth=2.1, label="This work lower envelope (5.44/t^2)", zorder=5)
    ax.plot(t_tail, tail_544, "-", color="#0f766e", linewidth=2.1, zorder=5)
    ax.plot(env_t, env_618, "--", color="#d97706", linewidth=1.8, label="Crim comparison envelope (6.18/t^2)", zorder=4)
    ax.plot(t_tail, tail_618, "--", color="#d97706", linewidth=1.8, zorder=4)
    ax.fill_between(env_t, env_618, env_544, color="#99f6e4", alpha=0.42, zorder=3)
    ax.axhline(0.7301, color="#dc2626", linestyle="--", linewidth=1.2, label="Target 0.7301", zorder=6)
    ax.axhline(0.7299485748, color="#111827", linestyle=":", linewidth=1.1, label="A = alpha(B) = 0.72994857...", zorder=6)
    ax.axvline(40.0, color="#6b7280", linestyle=":", linewidth=1.0, alpha=0.75)
    ax.text(40.35, 0.7408, "Monotone tail\nD(40) = 0.733308\n(t >= 40)", fontsize=7.2, color="#374151", va="top",
            bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#9ca3af", alpha=0.94, lw=0.6))

    ax_ins = inset_axes(
        ax,
        width="100%",
        height="100%",
        bbox_to_anchor=(0.14, 0.52, 0.48, 0.42),
        bbox_transform=ax.transAxes,
        loc="lower left",
        borderpad=0.0,
    )
    ax_ins.plot(env_t, env_544, "-", color="#0f766e", linewidth=1.8, zorder=4)
    ax_ins.plot(env_t, env_618, "--", color="#d97706", linewidth=1.5, zorder=3)
    ax_ins.fill_between(env_t, env_618, env_544, color="#99f6e4", alpha=0.40, zorder=2)
    ax_ins.axhline(0.7301, color="#dc2626", linestyle="--", linewidth=1.0, zorder=5)
    ax_ins.axhline(0.7299485748, color="#111827", linestyle=":", linewidth=0.9, zorder=5)
    ax_ins.set_xlim(23.5, 34.0)
    ax_ins.set_ylim(0.72988, 0.73225)
    ax_ins.plot(31.59375, 0.73090767, "o", color="#0f766e", markersize=4.8, markeredgecolor="white", zorder=6)
    ax_ins.plot(25.38208, 0.73010101, "o", color="#d97706", markersize=4.8, markeredgecolor="white", zorder=6)
    ax_ins.annotate("min >= 0.73090767\n(798x margin)", xy=(31.59375, 0.730908), xytext=(27.1, 0.73158),
                    fontsize=6.9, fontweight="bold", color="#0f766e",
                    bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="#0f766e", alpha=0.95, lw=0.6),
                    arrowprops=dict(arrowstyle="->", color="#0f766e", lw=0.8))
    ax_ins.annotate("Crim min: 0.730101", xy=(25.38208, 0.730101), xytext=(23.9, 0.73048),
                    fontsize=6.8, fontweight="bold", color="#b45309",
                    bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="#d97706", alpha=0.95, lw=0.6),
                    arrowprops=dict(arrowstyle="->", color="#b45309", lw=0.8))
    ax_ins.tick_params(labelsize=6.6)
    ax_ins.set_title("Global Minima Zoom [23.5, 34]", fontsize=7.4, pad=2)

    ax.set_xlim(21.0, 45.0)
    ax.set_ylim(0.72975, 0.7422)
    ax.set_xlabel("Log parameter t = log(xi)")
    ax.set_ylabel("Certified lower bound on alpha(N(e^t))")
    ax.set_title("A. Certified alpha(N(e^t)) Lower Bound (5.44 vs 6.18)")
    ax.legend(loc="lower right", fontsize=7.2, frameon=True, facecolor="white", framealpha=0.95)

    # Panel B
    ax = axes[1]
    ax.axhline(6.18, color="#d97706", linestyle="--", linewidth=1.3, label="Crim constant 6.18")
    ax.axhline(5.44, color="#2563eb", linestyle="--", linewidth=1.4, label="Theorem 1 constant 5.44")
    ax.axhline(0.0, color="#111827", linestyle="-", linewidth=0.85, alpha=0.6)
    ax.plot(t_regA, q_regA, "-", color="#1d4ed8", linewidth=2.1, label="Regime A envelope Q_A(t) (max 5.431)")
    ax.plot(t_regB, q_regB, "-", color="#15803d", linewidth=2.2, label="Regime B envelope Q_B(t) (< -6.477)")
    ax.fill_between(t_regB, q_regB, 0.0, color="#86efac", alpha=0.28, label="Regime B surplus (> 6.47/t^2)")

    ax.scatter(prof_t_out[::6], prof_q_out[::6], s=10, color="#9ca3af", alpha=0.65, label="Stress-test CA midpoints t < 21", zorder=4)
    ax.scatter(prof_t_in[::2], prof_q_in[::2], s=13, color="#dc2626", alpha=0.88, label="In-domain CA midpoints t >= 21 (241 nodes)", zorder=5)

    ax.axvline(21.0, color="#374151", linestyle=":", linewidth=1.0)
    ax.axvline(h_flt, color="#15803d", linestyle=":", linewidth=1.1)
    ax.annotate("Regime A max:\n5.4312 < 5.44", xy=(21.0, 5.4312), xytext=(22.9, 2.1),
                fontsize=7.6, fontweight="bold", color="#1d4ed8",
                bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#1d4ed8", alpha=0.92, lw=0.6),
                arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=0.85))
    ax.annotate("Regime B (t > h = 43.75):\nQ < -6.4774 (strict surplus)", xy=(h_flt, -6.4774), xytext=(28.0, -4.1),
                fontsize=7.6, fontweight="bold", color="#15803d",
                bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#15803d", alpha=0.92, lw=0.6),
                arrowprops=dict(arrowstyle="->", color="#15803d", lw=0.85))
    ax.annotate("In-domain CA enclosure:\nQ in [-6.685, -6.633]", xy=(21.03, -6.66), xytext=(24.8, -8.0),
                fontsize=7.6, fontweight="bold", color="#b91c1c",
                bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#b91c1c", alpha=0.92, lw=0.6),
                arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=0.85))

    ax.set_xlim(20.0, 53.5)
    ax.set_ylim(-8.8, 7.2)
    ax.set_xlabel("Log parameter t = log(xi)")
    ax.set_ylabel("Signed remainder cost Q(t)")
    ax.set_title("B. Signed Cost Q(t) Envelope vs Actual CA Profiles")
    ax.legend(loc="upper right", fontsize=7.0, frameon=True, facecolor="white", framealpha=0.95)

    # Panel C
    ax = axes[2]
    ax.axvspan(1423.0, 1427.0, color="#fecaca", alpha=0.55, label="Buthe v2 eq. (1.6) gap (1423, 1427)", zorder=1)
    for idx_s, (xs, ys) in enumerate(zip(segs_x, segs_y)):
        ax.plot(xs, ys, "-", color="#1f2937", linewidth=1.25, label="(x - theta(x)) / sqrt(x)" if idx_s == 0 else None, zorder=3)
    ax.axhline(2.06, color="#7c3aed", linestyle="--", linewidth=1.2, label="Repaired [90, 10^19] bound: 2.06")
    ax.axhline(1.95, color="#dc2626", linestyle="--", linewidth=1.3, label="Repaired [1427, 10^19] bound: 1.95")
    ax.axhline(1.93722, color="#15803d", linestyle=":", linewidth=1.2, label="Max on [1427, 10^7]: 1.9372 (at 19373-)")

    ax.plot(1423.0, y_1423_minus, "o", color="#7c3aed", markersize=5.0, zorder=5)
    ax.plot(1426.9, y_1426_9, "o", color="#dc2626", markersize=6.0, markeredgecolor="black", markeredgewidth=0.6, zorder=6)
    ax.plot(1427.0, y_1427_minus, "o", color="white", markeredgecolor="#dc2626", markersize=5.6, markeredgewidth=1.3, zorder=6)

    ax.annotate(f"1423- max: {y_1423_minus:.4f}\n(< 2.06)", xy=(1423.0, y_1423_minus), xytext=(1401.2, 2.085),
                fontsize=7.2, fontweight="bold", color="#6d28d9",
                arrowprops=dict(arrowstyle="->", color="#6d28d9", lw=0.8))
    ax.annotate(
        f"x=1426.9: {y_1426_9:.4f} > 1.95\n(prior: teorth/IEANTN #283;\n1427- limit: {y_1427_minus:.4f})",
        xy=(1426.9, y_1426_9), xytext=(1440.0, 1.995),
        fontsize=7.1, fontweight="bold", color="#b91c1c",
        bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="#dc2626", alpha=0.94, lw=0.6),
        arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=0.8),
    )
    ax.text(1498.0, 1.74, "All CA layers safe:\nx3(e^21) = 1555.79 > 1427\nx5(e^21) = 90.52 > 90",
            ha="right", va="center", fontsize=7.3, fontweight="bold", color="#065f46",
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#ecfdf5", edgecolor="#10b981", lw=0.85, alpha=0.95))

    ax.set_xlim(1400.0, 1500.0)
    ax.set_ylim(1.02, 2.19)
    ax.set_xlabel("Argument x")
    ax.set_ylabel("(x - theta(x)) / sqrt(x)")
    ax.set_title("C. Buthe [1427, 10^19] Small-Domain Repair")
    ax.legend(loc="lower left", fontsize=7.0, frameon=True, facecolor="white", framealpha=0.95)

    fig.suptitle(
        "Crim-Free Global Sharp Scaled Robin Theorem under RH (n > M, Unique Equality at B = A004490(46))",
        fontsize=12.0, fontweight="bold", y=0.955,
    )
    fig.text(
        0.5, 0.025,
        "Conditional on RH using published classical results + 384-bit Arb certificates (M = 35468006523084668025340848000, A = alpha(B) = 0.72994857...). "
        "Crim comparison: https://hexagonmath.org/2611.00182v1. Buthe 1426.9 prior disclosure: teorth/IEANTN #283 (Nov 2026).",
        ha="center", va="center", fontsize=7.7, color="#374151",
    )

    # Render to PNG buffer and optimize palette without dithering to stay <= 150,000 bytes
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=150)
    plt.close(fig)
    buf.seek(0)
    im = Image.open(buf).convert("RGB")
    q_im = im.quantize(colors=96, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
    OUT_PNG.parent.mkdir(parents=True, exist_ok=True)
    q_im.save(OUT_PNG, format="PNG", optimize=True)
    sz = OUT_PNG.stat().st_size
    print(f"Saved {OUT_PNG} ({im.size[0]}x{im.size[1]}, {sz} bytes)", flush=True)
    if sz > 150000:
        raise RuntimeError(f"Figure exceeded 150,000 byte cap: {sz} bytes")


if __name__ == "__main__":
    build_figure()
