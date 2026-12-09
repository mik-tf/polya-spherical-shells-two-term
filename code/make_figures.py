#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI figures for:
  - Main paper: figures/fig1_telescoping_quadrature.png
                figures/fig2_uniform_two_term_dimensions.png
  - Companion visual intro: figures/fig_intro_shell_gap.png
"""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy import special, optimize

OUT_DIR = os.path.join(os.path.dirname(__file__), "..", "figures")
RES_JSON = os.path.join(os.path.dirname(__file__), "..", "results", "verification_summary.json")
os.makedirs(OUT_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 9.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
})

NAVY = "#1B365D"
TEAL = "#0E7C7B"
AMBER = "#D97706"
CRIMSON = "#B91C1C"
SLATE = "#475569"
LIGHT_BG = "#F8FAFC"


def G_fn(L, z):
    if z >= L:
        return 0.0
    if z <= 0.0:
        return L / math.pi
    return (math.sqrt(L * L - z * z) - z * math.acos(z / L)) / math.pi


def int_G_from(L, a):
    if a >= L:
        return 0.0
    if a <= 0.0:
        return L * L / 8.0
    return ((0.25 * L * L + 0.5 * a * a) * math.acos(a / L) - 0.75 * a * math.sqrt(L * L - a * a)) / math.pi


def A_fn(K, mu, z):
    return G_fn(K, z) - G_fn(mu, z)


def int_A_from(K, mu, a):
    return int_G_from(K, a) - int_G_from(mu, a)


def inv_A(K, mu, t):
    T = (K - mu) / math.pi
    if t <= 0.0:
        return K
    if t >= T:
        return 0.0
    lo, hi = 0.0, K
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if A_fn(K, mu, mid) > t:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def int_x_0_to(K, mu, t):
    xt = inv_A(K, mu, t)
    return t * xt + int_A_from(K, mu, xt)


def Q_n_fn(K, mu, n):
    s = sum(inv_A(K, mu, j - 0.25) for j in range(1, n + 1))
    return 2.0 * int_x_0_to(K, mu, n) - 2.0 * s - n


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    fig.patch.set_facecolor("white")

    # Left panel: x(t) for rho = 0.65, T = 5.2
    rho = 0.65
    T = 5.2
    K = math.pi * T / (1.0 - rho)
    mu = rho * K
    c = A_fn(K, mu, mu)
    ts = np.linspace(0.0, T, 400)
    xs = np.array([inv_A(K, mu, float(t)) for t in ts])

    mask_out = ts <= c
    mask_in = ts >= c
    ax1.plot(ts[mask_out], xs[mask_out], color=NAVY, lw=2.3, label=r"Outer branch (convex, $x > \mu$)")
    ax1.plot(ts[mask_in], xs[mask_in], color=TEAL, lw=2.3, label=r"Inner branch (concave, $x < \mu$)")

    # Shade cells and mark quadrature nodes j - 1/4
    n_cells = 5
    for j in range(1, n_cells + 1):
        tj = j - 0.25
        xj = inv_A(K, mu, tj)
        # horizontal bar at x(j - 1/4) over [j-1, j]
        col = AMBER if (j - 1 < c < j) else (NAVY if j <= c else TEAL)
        ax1.hlines(xj, j - 1, j, colors=col, linestyles="--", lw=1.2, alpha=0.85)
        ax1.plot(tj, xj, "o", color=col, ms=5.0, zorder=5)
        # shade [j-1, j] lightly for crossing cell
        if j - 1 < c < j:
            ax1.axvspan(j - 1, j, color=AMBER, alpha=0.14, label=r"Unique crossing cell $k_0$")

    ax1.axvline(c, color=CRIMSON, ls=":", lw=1.5)
    ax1.axhline(mu, color=SLATE, ls=":", lw=1.1, alpha=0.75)
    ax1.annotate(r"Interface $c = A(\mu)$", xy=(c, mu), xytext=(c + 0.35, mu + 5.5),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.1),
                 fontsize=9.2, color=CRIMSON)
    ax1.text(0.15, mu + 1.0, r"$x = \mu$", color=SLATE, fontsize=9.0)
    ax1.set_xlabel(r"Radial action level $t$")
    ax1.set_ylabel(r"Inverse action $x(t) = A^{-1}(t)$")
    ax1.set_title(r"Inverse-action quadrature cells ($\rho = 0.65,\, T = 5.2$)")
    ax1.set_xlim(0, T + 0.15)
    ax1.set_ylim(0, K * 1.04)
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92)
    ax1.grid(alpha=0.22)

    # Right panel: min_{T, n} Q_n / (K - x(n)) vs rho in [0, 0.99]
    rhos = np.concatenate([np.linspace(0.0, 0.84, 30), np.linspace(0.85, 0.99, 16)])
    emp_mins = []
    T_grid = [0.76, 0.82, 0.88, 0.92, 1.0, 1.25, 1.5, 1.745, 2.0, 2.745, 4.0, 8.0, 16.0]
    for r in rhos:
        mval = 1e9
        for Tv in T_grid:
            Kv = math.pi * Tv / (1.0 - r)
            muv = r * Kv
            nmax = math.ceil(Tv + 0.25) - 1
            for nv in set([1, 2, max(1, nmax - 1), nmax]):
                if nv < 1 or nv > nmax:
                    continue
                qn = Q_n_fn(Kv, muv, nv)
                den = Kv - inv_A(Kv, muv, nv)
                if den > 0:
                    mval = min(mval, qn / den)
        emp_mins.append(mval)

    ax2.plot(rhos, emp_mins, color=NAVY, lw=2.3, label=r"Empirical $\inf_{T,n}\, Q_n / (K - x(n))$")
    ax2.axhline(1.0 / 220.0, color=CRIMSON, ls="--", lw=1.8, label=r"Certified uniform floor $c_0 = 1/220$")
    ax2.axvline(0.85, color=AMBER, ls=":", lw=1.5)
    ax2.text(0.42, 0.042, "Regime II\n(moderate / small hole)", ha="center", color=SLATE, fontsize=8.8)
    ax2.text(0.925, 0.042, "Regime I\n(thin)", ha="center", color=AMBER, fontsize=8.8)
    ax2.set_yscale("log")
    ax2.set_ylim(2e-3, 0.35)
    ax2.set_xlim(0.0, 1.0)
    ax2.set_xlabel(r"Radius ratio $\rho = r/R$")
    ax2.set_ylabel(r"Normalized quadrature deficit $Q_n / (K - x(n))$")
    ax2.set_title("Uniform positivity across all radius ratios")
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92)
    ax2.grid(alpha=0.22, which="both")

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_telescoping_quadrature.png")
    plt.savefig(out)
    plt.close(fig)
    print("Wrote", out)


def make_fig2():
    with open(RES_JSON) as f:
        data = json.load(f)
    kappas = {int(k): float(v["lo"]) for k, v in data["kappa_d"].items()}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    fig.patch.set_facecolor("white")

    # Left panel: R * C(d, r, R) = kappa_d / (1 - rho^d) vs rho
    rhos = np.linspace(0.0, 0.94, 250)
    colors = {2: NAVY, 3: TEAL, 4: AMBER, 5: CRIMSON}
    for d in [2, 3, 4, 5]:
        kap = (2.0 / 225.0) if d == 2 else kappas[d]
        vals = kap / (1.0 - rhos**d)
        lbl = f"$d = {d}$" + (r" ($\kappa_2 = 2/225$)" if d == 2 else f" ($\\kappa_{d} > {kap:.4f}$)")
        ax1.plot(rhos, vals, color=colors[d], lw=2.2, label=lbl)

    ax1.set_yscale("log")
    ax1.set_xlim(0.0, 0.95)
    ax1.set_ylim(5e-3, 0.5)
    ax1.set_xlabel(r"Radius ratio $\rho = r/R$")
    ax1.set_ylabel(r"Dimensionless constant $R \cdot C(d, r, R)$")
    ax1.set_title(r"Uniform thin-shell blow-up ($1/(R-r)$) and ball limit")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92)
    ax1.grid(alpha=0.22, which="both")
    ax1.annotate(r"Ball limit $\rho \to 0^+$", xy=(0.02, 0.0095), xytext=(0.18, 0.0072),
                 arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.0), fontsize=8.8, color=SLATE)
    ax1.annotate(r"Thin-shell gain $\propto (R-r)^{-1}$", xy=(0.90, 0.12), xytext=(0.50, 0.24),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.0), fontsize=8.8, color=CRIMSON)

    # Right panel: kappa_d vs d (certified intervals) + 3pi/4 ceiling + 1/115 floor
    ds = sorted(kappas.keys())
    ks_lo = [kappas[d] for d in ds]
    ax2.plot(ds, ks_lo, "o-", color=NAVY, lw=2.1, ms=5.5, label=r"Certified $\kappa_d$ (Theorem 2)")
    ax2.axhline(0.75 * math.pi, color=TEAL, ls="--", lw=1.6, label=r"Asymptotic ceiling $3\pi/4 \approx 2.356$")
    ax2.axhline(1.0 / 115.0, color=CRIMSON, ls=":", lw=1.8, label=r"Universal floor $1/115 \approx 0.00870$")
    ax2.set_yscale("log")
    ax2.set_xlim(1, 52)
    ax2.set_ylim(5e-3, 4.0)
    ax2.set_xlabel(r"Ambient dimension $d$")
    ax2.set_ylabel(r"Explicit constant $\kappa_d$")
    ax2.set_title(r"Dimension growth of $\kappa_d$ from $d = 2$ to $d = 50$")
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92)
    ax2.grid(alpha=0.22, which="both")

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_uniform_two_term_dimensions.png")
    plt.savefig(out)
    plt.close(fig)
    print("Wrote", out)


def exact_annulus_eigenvalues(rho, lam_max):
    """Compute exact Dirichlet eigenvalues of A(rho, 1) <= lam_max via Bessel cross-product roots."""
    kmax = math.sqrt(lam_max)
    eigs = []
    # For each angular order m = 0, 1, 2, ... find zeros of J_m(k) Y_m(rho*k) - Y_m(k) J_m(rho*k) = 0 in (0, kmax]
    for m in range(0, int(kmax) + 5):
        def f(k):
            return float(special.jv(m, k) * special.yv(m, rho * k) - special.yv(m, k) * special.jv(m, rho * k))
        # Scan grid in k with step <= 0.15 * pi / (1 - rho)
        dk = min(0.25, 0.18 * math.pi / (1.0 - rho))
        ks = np.arange(max(0.5, m * 0.95), kmax + dk, dk)
        if len(ks) < 2:
            continue
        vals = [f(float(k)) for k in ks]
        roots = []
        for i in range(len(ks) - 1):
            if vals[i] * vals[i + 1] < 0:
                try:
                    rt = optimize.brentq(f, float(ks[i]), float(ks[i + 1]), xtol=1e-11)
                    if rt <= kmax:
                        roots.append(rt * rt)
                except ValueError:
                    pass
        mult = 1 if m == 0 else 2
        for r2 in roots:
            for _ in range(mult):
                eigs.append(r2)
    eigs.sort()
    return np.array(eigs)


def make_fig_intro():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    fig.patch.set_facecolor("white")

    # Left panel: Exact Dirichlet Weyl gap (|A|/(4*pi))*Lambda - N_D(Lambda) on log scale for A(0.5, 1)
    # showing it NEVER touches zero and stays strictly above our certified sqrt(Lambda) barrier!
    rho = 0.5
    lam_max = 600.0
    eigs = exact_annulus_eigenvalues(rho, lam_max)
    area = math.pi * (1.0 - rho * rho)
    perim = 2.0 * math.pi * (1.0 + rho)
    C_cert = (2.0 / 225.0) / (1.0 - rho * rho)

    # Evaluate gap right AT every eigenvalue (where the staircase jumps up and gap hits local minima!)
    lams_eval = np.linspace(1.0, lam_max, 800)
    # Also include exact eigenvalues so every local dip is captured accurately
    lams_all = np.sort(np.unique(np.concatenate([lams_eval, eigs])))
    lams_all = lams_all[(lams_all >= 20.0) & (lams_all <= lam_max)]
    counts = np.searchsorted(eigs, lams_all, side="right")
    gaps = (area / (4.0 * math.pi)) * lams_all - counts
    cert_floor = (area / (4.0 * math.pi)) * C_cert * np.sqrt(lams_all)
    weyl_2term = (perim / (4.0 * math.pi)) * np.sqrt(lams_all)

    ax1.plot(lams_all, gaps, color=NAVY, lw=1.6, label=r"Exact gap $\frac{|A|}{4\pi}\Lambda - N_D(\Lambda)$")
    ax1.plot(lams_all, weyl_2term, color=SLATE, ls="--", lw=1.5, label=r"Asymptotic boundary trend $\frac{|\partial A|}{4\pi}\sqrt{\Lambda}$")
    ax1.plot(lams_all, cert_floor, color=CRIMSON, lw=2.0, label=r"Certified safety floor (Theorem 2)")
    ax1.fill_between(lams_all, 1e-2, cert_floor, color=CRIMSON, alpha=0.14)
    ax1.set_yscale("log")
    ax1.set_xlim(20, lam_max)
    ax1.set_ylim(1.5e-2, 45.0)
    ax1.set_xlabel(r"Frequency level $\Lambda$")
    ax1.set_ylabel(r"Margin below Weyl line (log scale)")
    ax1.set_title(r"Washer-shaped drum ($\rho = 1/2$): a growing safety cushion")
    ax1.legend(loc="center right", bbox_to_anchor=(0.98, 0.44), frameon=True, facecolor="white", framealpha=0.96, fontsize=8.4)
    ax1.grid(alpha=0.22, which="both")

    # Right panel: Visual geometry of thin ring vs tiny pinhole + certified safety margin C(2, r, 1)
    rhos = np.linspace(0.0, 0.92, 250)
    C_vals = (2.0 / 225.0) / (1.0 - rhos**2)
    ax2.plot(rhos, C_vals, color=TEAL, lw=2.6, label=r"Certified shift $C(2, r, 1) = \frac{2/225}{1 - \rho^2}$")
    ax2.fill_between(rhos, 0, C_vals, color=TEAL, alpha=0.14)
    ax2.axhline(2.0 / 225.0, color=SLATE, ls=":", lw=1.5, label=r"Pinhole / disk floor $2/225 \approx 0.00889$")

    # Two clean inset mini-diagrams placed in the upper white space
    th = np.linspace(0, 2 * math.pi, 200)
    ax_in1 = ax2.inset_axes([0.08, 0.54, 0.27, 0.34])
    ax_in1.fill(np.cos(th), np.sin(th), color=NAVY, alpha=0.22)
    ax_in1.plot(np.cos(th), np.sin(th), color=NAVY, lw=1.4)
    ax_in1.fill(0.12 * np.cos(th), 0.12 * np.sin(th), color="white")
    ax_in1.plot(0.12 * np.cos(th), 0.12 * np.sin(th), color=NAVY, lw=1.2)
    ax_in1.set_aspect("equal")
    ax_in1.axis("off")
    ax_in1.set_title("Small hole\n(safe floor)", fontsize=8.4, color=NAVY)

    ax_in2 = ax2.inset_axes([0.46, 0.54, 0.27, 0.34])
    ax_in2.fill(np.cos(th), np.sin(th), color=TEAL, alpha=0.26)
    ax_in2.plot(np.cos(th), np.sin(th), color=TEAL, lw=1.4)
    ax_in2.fill(0.82 * np.cos(th), 0.82 * np.sin(th), color="white")
    ax_in2.plot(0.82 * np.cos(th), 0.82 * np.sin(th), color=TEAL, lw=1.4)
    ax_in2.set_aspect("equal")
    ax_in2.axis("off")
    ax_in2.set_title("Thin ring\n(growing gap)", fontsize=8.4, color=TEAL)

    ax2.set_xlim(0.0, 0.93)
    ax2.set_ylim(0.0, 0.072)
    ax2.set_xlabel(r"Hole-to-outer radius ratio $\rho = r/R$")
    ax2.set_ylabel(r"Guaranteed safety shift $C(2, r, 1)$")
    ax2.set_title("Every shape from pinhole to razor-thin ring is covered")
    ax2.legend(loc="center left", bbox_to_anchor=(0.02, 0.34), frameon=True, facecolor="white", framealpha=0.94, fontsize=8.5)
    ax2.grid(alpha=0.22)

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig_intro_shell_gap.png")
    plt.savefig(out)
    plt.close(fig)
    print("Wrote", out)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig_intro()
