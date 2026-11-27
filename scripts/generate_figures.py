"""
Publication-grade 300-DPI figure generator for Paper 118:
  1. figures/fig1_euclidean_vs_minkowski_canonical_bodies.png
     (Left: Exact Euclidean 8*int h_{tilde S} vs exact Minkowski shadow-boundary length L_S across
      canonical 3D bodies from cert16, with horizontal covering thresholds 2m = 8, 10, 12 (c <= 6, 7, 8).
      Right: Exact d-dimensional Theorem 5.3 ceiling d*kappa_d and normalized ratio d*kappa_d/sqrt(d) -> sqrt(2/pi)
      for d = 2..12 from cert03.)
  2. figures/fig2_epsilon_cube_stability_and_zonotope_ladder.png
     (Left: Exact epsilon-rounded cube K_eps = (1-eps)[-1,1]^3 + eps*B^3 showing linear mean width 12-4*eps,
      sharp AHZ covering jump 8 -> 7 at eps = 1/2, and Levi's smooth bound c(K_eps) <= 4.
      Right: Quantitative cube-rigidity stability defect eta(K_eps) = 4*eps vs Theorem 1(a) lower bound
      M^3 / 9 = ((sqrt 3 - 1)*eps)^3 / 9 and canonical Platonic/zonotope checkpoints.)

Author: Lluis Eriksson
License: CC-BY-4.0 / MIT
"""

from fractions import Fraction
import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.8,
    "axes.titlesize": 10.8,
    "axes.labelsize": 9.8,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.2,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.9,
})


def mid(iv):
    return 0.5 * (float(Fraction(iv["lo"])) + float(Fraction(iv["hi"])))


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.7), dpi=300)

    # Panel (a): Canonical 3D bodies Euclidean 8*int h_S vs Minkowski L_S (cert16)
    c16 = json.loads((CERT_DIR / "cert16_master_canonical_bodies_comparison.json").read_text(encoding="utf-8"))
    # Select 8 distinct canonical bodies (drop duplicate cuboctahedron since identical to tetrahedron, label jointly)
    label_map = {
        "Cube [-1,1]^3": "Cube\n(zono, k=3)",
        "Regular Octahedron": "Octahedron",
        "Hexagonal Prism": "Hex Prism\n(zono, k=4)",
        "Regular Tetrahedron": "Tetrahedron /\nCuboctahedron",
        "Rhombic Dodecahedron": "Rhomb. Dod.\n/ Trunc. Oct.",
        "Regular Dodecahedron": "Dodecahedron",
        "Regular Icosahedron": "Icosahedron",
        "Unit Ball B^3": "Unit Ball\n$B^3$",
    }
    rows = [r for r in c16["cases"] if r["body"] in label_map]
    labels = [label_map[r["body"]] for r in rows]
    euc_vals = [mid(r["euclidean_8_int_hS"]) for r in rows]
    mink_vals = [mid(r["minkowski_L_S"]) for r in rows]

    x = np.arange(len(labels))
    w = 0.36
    b1 = ax1.bar(x - w / 2, euc_vals, width=w, color="#0d6efd", edgecolor="#212529", linewidth=0.7,
                 label=r"Euclidean $8\int_{S^2} h_{\widetilde{S}}\,d\tilde{\sigma}$ (AHZ Lem. 6.4(iii))")
    b2 = ax1.bar(x + w / 2, mink_vals, width=w, color="#198754", edgecolor="#212529", linewidth=0.7,
                 label=r"Minkowski $\overline{L}_S$ (AHZ Lem. 6.4(iii))")

    ax1.axhline(12.0, color="#dc3545", linestyle="--", linewidth=1.1, label=r"Thresholds $2m = 12, 10, 8$ ($c \leq 8, 7, 6$)")
    ax1.axhline(10.0, color="#fd7e14", linestyle="--", linewidth=1.1)
    ax1.axhline(8.0, color="#6f42c1", linestyle="--", linewidth=1.1)
    ax1.text(7.42, 12.12, r"$c \leq 8$", fontsize=7.6, color="#dc3545", ha="right", fontweight="bold")
    ax1.text(7.42, 10.12, r"$c \leq 7$", fontsize=7.6, color="#d95f02", ha="right", fontweight="bold")
    ax1.text(7.42, 8.12, r"$c \leq 6$", fontsize=7.6, color="#6f42c1", ha="right", fontweight="bold")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, rotation=24, ha="right", fontsize=7.8)
    ax1.set_ylim(0, 15.6)
    ax1.set_ylabel("Shadow-boundary length bound")
    ax1.set_title("(a) Euclidean vs. Minkowski Shadow Lengths (3D Bodies)")
    ax1.grid(True, axis="y", alpha=0.22, linestyle="--")
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.4)

    # Panel (b): Exact d-dimensional Theorem 5.3 ceiling d*kappa_d and ratio over sqrt(d) (cert03)
    c03 = json.loads((CERT_DIR / "cert03_d_dimensional_john_mean_width_constants.json").read_text(encoding="utf-8"))
    ds = [r["d"] for r in c03["cases"]]
    dks = [mid(r["d_kappa_d"]) for r in c03["cases"]]
    ratios = [mid(r["d_kappa_d_over_sqrt_d"]) for r in c03["cases"]]

    ax2.plot(ds, dks, marker="o", color="#0d6efd", linewidth=2.1,
             label=r"Exact ceiling $d\,\kappa_d = \frac{d\,\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d+1)/2)}$")
    ax2.plot(ds, ratios, marker="s", color="#198754", linestyle="--", linewidth=1.9,
             label=r"Normalized $d\,\kappa_d / \sqrt{d}$")
    ax2.axhline(math.sqrt(2.0 / math.pi), color="#6c757d", linestyle=":", linewidth=1.4,
                label=r"Asymptotic limit $\sqrt{2/\pi} \approx 0.7979$")
    ax2.scatter([3], [1.5], color="#dc3545", s=65, zorder=6)
    ax2.annotate(
        r"AHZ Thm. 5.3 ($d=3$): $3\kappa_3 = 3/2$",
        xy=(3, 1.5), xytext=(4.5, 1.32),
        arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.2),
        fontsize=8.0, color="#b02a37",
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#dc3545", alpha=0.93),
    )

    ax2.set_xticks(ds)
    ax2.set_ylim(0.65, 3.05)
    ax2.set_xlabel(r"Dimension $d$")
    ax2.set_ylabel("Mean-width constant")
    ax2.set_title(r"(b) Exact $d$-Dimensional John Mean-Width Ceiling")
    ax2.grid(True, alpha=0.25, linestyle="--")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_euclidean_vs_minkowski_canonical_bodies.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.6), dpi=300)

    # Panel (a): Epsilon-rounded cube K_eps = (1-eps)[-1,1]^3 + eps*B^3 transition (cert11)
    eps_grid = np.linspace(0.0, 1.0, 200)
    mw8 = 12.0 - 4.0 * eps_grid
    ax1.plot(eps_grid, mw8, color="#0d6efd", linewidth=2.3,
             label=r"$8\int_{S^2} h_{K_\varepsilon}\,d\tilde{\sigma} = 12 - 4\varepsilon$")
    ax1.axhline(10.0, color="#fd7e14", linestyle="--", linewidth=1.3,
                label=r"$c \leq 7$ threshold ($8\int h < 10$)")
    ax1.axhline(8.0, color="#6f42c1", linestyle=":", linewidth=1.3,
                label=r"$c \leq 6$ threshold ($8\int h < 8$)")
    ax1.axvline(0.5, color="#dc3545", linestyle="-.", linewidth=1.3)
    ax1.scatter([0.5], [10.0], color="#dc3545", s=60, zorder=6)

    ax1.fill_between(eps_grid, 7.2, 12.6, where=(eps_grid <= 0.5), color="#dc3545", alpha=0.06)
    ax1.fill_between(eps_grid, 7.2, 12.6, where=(eps_grid >= 0.5), color="#198754", alpha=0.07)
    ax1.text(0.24, 8.65, "AHZ ladder:\n$c(K_\\varepsilon) \\leq 8$\n(Levi smooth: $c \\leq 4$)",
             ha="center", fontsize=8.0, color="#842029",
             bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#dc3545", alpha=0.92))
    ax1.text(0.76, 11.15, "AHZ ladder:\n$c(K_\\varepsilon) \\leq 7$\n(exact jump at $\\varepsilon = 1/2$)",
             ha="center", fontsize=8.0, color="#0f5132",
             bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#198754", alpha=0.92))

    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(7.4, 12.55)
    ax1.set_xlabel(r"Rounding parameter $\varepsilon \in [0, 1]$ ($K_\varepsilon = (1-\varepsilon)[-1,1]^3 + \varepsilon B^3$)")
    ax1.set_ylabel(r"Euclidean shadow-length bound $8\int_{S^2} h_{K_\varepsilon}\,d\tilde{\sigma}$")
    ax1.set_title(r"(a) Exact $\varepsilon$-Rounded Cube Transition ($\varepsilon = 1/2$)")
    ax1.grid(True, alpha=0.24, linestyle="--")
    ax1.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.6)

    # Panel (b): Quantitative stability defect eta vs M^3 / 9 lower bound (log-log)
    eps_pos = np.logspace(-2.0, 0.0, 200)
    eta_lin = 4.0 * eps_pos
    M_eps = (math.sqrt(3.0) - 1.0) * eps_pos
    lb_cubic = (M_eps ** 3) / 9.0

    ax2.loglog(M_eps, eta_lin, color="#0d6efd", linewidth=2.2,
               label=r"$K_\varepsilon$: actual defect $\eta = 4\varepsilon = \frac{4}{\sqrt{3}-1}\,d_H$")
    ax2.loglog(M_eps, lb_cubic, color="#dc3545", linestyle="--", linewidth=2.1,
               label=r"Theorem 1(a) universal LB: $\eta \geq d_H(\widetilde{S}, Z)^3 / 9$")

    # Plot canonical non-cube bodies (lower-bounded by contact defect M_c <= d_H)
    c05 = json.loads((CERT_DIR / "cert05_regular_octahedron_regime_jump.json").read_text(encoding="utf-8"))
    c07 = json.loads((CERT_DIR / "cert07_rhombic_dodecahedron_and_truncated_octahedron.json").read_text(encoding="utf-8"))
    c08 = json.loads((CERT_DIR / "cert08_dodecahedron_icosahedron_exact_bounds.json").read_text(encoding="utf-8"))
    pts = [
        ("Octahedron", 0.5, 12.0 - mid(c05["euclidean_8_int_hS"]), "#6f42c1", (-76, -12)),
        ("Rhomb. Dod.", 0.5, 12.0 - mid(c07["rhombic_dodecahedron"]["euclidean_4_sqrt6"]), "#198754", (-98, 10)),
        ("Dodecahedron", (math.sqrt(5) - 1) / 2, 12.0 - mid(c08["dodecahedron"]["euclidean_8_int_hS"]), "#fd7e14", (-95, 19)),
        ("Ball $B^3$", math.sqrt(3) - 1, 4.0, "#212529", (-46, -18)),
    ]
    for name, m_val, eta_val, col, offset in pts:
        ax2.scatter([m_val], [eta_val], color=col, s=55, zorder=6, edgecolor="white", linewidth=0.7)
        ax2.annotate(name, xy=(m_val, eta_val), xytext=offset, textcoords="offset points",
                     fontsize=7.6, color=col, fontweight="bold",
                     arrowprops=dict(arrowstyle="-", color=col, lw=0.8))

    ax2.set_ylim(1.5e-8, 60.0)
    ax2.set_xlabel(r"Hausdorff defect $d_H(\widetilde{S}, Z)$ (contact LB $M_c$ for polytopes)")
    ax2.set_ylabel(r"Mean-width rigidity defect $\eta(K) = 12 - 8\int_{S^2} h_{\widetilde{S}}\,d\tilde{\sigma}$")
    ax2.set_title(r"(b) Quantitative Cube-Rigidity Stability ($\eta \geq d_H^3 / 9$)")
    ax2.grid(True, which="both", alpha=0.22, linestyle="--")
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_epsilon_cube_stability_and_zonotope_ladder.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print(f"FIGURES GENERATED IN {FIG_DIR}")
