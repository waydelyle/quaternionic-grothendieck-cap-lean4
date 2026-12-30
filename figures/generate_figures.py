#!/usr/bin/env python3
"""Generate publication-quality figures for the quaternionic and vector-valued
Grothendieck constant lower-bound repository.

Outputs (saved alongside this script):
  - fig1_kgh_gap_closure.png
  - fig2_vector_grothendieck_landscape.png
"""

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def bbt_bound(d, n):
    """Exact Briet-Buhrman-Toner (2011) P_1-only lower bound for K_G(d -> n)."""
    if d is None:
        ratio = math.gamma((n + 1) / 2.0) / math.gamma(n / 2.0)
        return n / (2.0 * ratio * ratio)
    e_r = (
        math.gamma(d / 2.0)
        * math.gamma((n + 1) / 2.0)
        / (math.gamma((d + 1) / 2.0) * math.gamma(n / 2.0))
    )
    return n / (d * e_r * e_r)


def make_fig1():
    bbt = 32.0 / (9.0 * math.pi)
    fll = 1.216786403
    gap = fll - bbt

    entries = [
        ("Briet-Buhrman-Toner (2011)\n32 / (9 pi) [Baseline]", bbt, "#7f8c8d", "0.0%"),
        ("Davie-Reeds Companion (2026)\nZenodo 25768065 / Lean KG_H_ge_fs8", 1.17839, "#5c7cfa", f"{(1.17839 - bbt) / gap * 100:.1f}%"),
        ("Lean 4.36.0 Cubic (Theorem 4)\n640 / (171 pi) [Unconditional]", 640.0 / (171.0 * math.pi), "#2b8a3e", f"{(640.0 / (171.0 * math.pi) - bbt) / gap * 100:.1f}%"),
        ("Arb CAP 1-Cell (Theorem 6)\n64 / (17 pi) [Moment-Free]", 64.0 / (17.0 * math.pi), "#0c8599", f"{(64.0 / (17.0 * math.pi) - bbt) / gap * 100:.1f}%"),
        ("Arb CAP 80-Cell (Theorem 6)\n128 / (3 pi (12 - 0.69))", 128.0 / (3.0 * math.pi * (12.0 - 0.69)), "#1971c2", f"{(128.0 / (3.0 * math.pi * (12.0 - 0.69)) - bbt) / gap * 100:.1f}%"),
        ("Arb CAP Full (Theorem A)\nP1 - (4/5) P3 + Cubic Chaos", 1.2106, "#c92a2a", f"{(1.2106 - bbt) / gap * 100:.1f}%"),
    ]

    fig, ax = plt.subplots(figsize=(8.6, 4.9), dpi=140)
    y_pos = np.arange(len(entries))

    # Shaded regions
    ax.axvspan(bbt, 1.2106, color="#e7f5ff", alpha=0.65, zorder=0, label="Closed classical gap (92.7%)")
    ax.axvspan(1.2106, fll, color="#fff3bf", alpha=0.95, zorder=0, label="Remaining unknown gap (0.00619)")

    ax.axvline(bbt, color="#495057", linestyle=":", linewidth=1.2, zorder=1)
    ax.axvline(fll, color="#212529", linestyle="--", linewidth=1.5, zorder=2)

    for i, (label, val, color, pct) in enumerate(entries):
        ax.hlines(i, bbt, val, color=color, linewidth=4.2, zorder=3)
        ax.scatter([val], [i], color=color, s=75, zorder=4, edgecolors="white", linewidth=0.9)
        txt = f"{val:.5f}  ({pct})" if i > 0 else f"{val:.5f}"
        if i in (4, 5):
            x_text = val - 0.0018
            ha = "right"
            y_off = 0.28
        elif i == 3:
            x_text = val - 0.0018
            ha = "right"
            y_off = 0.28
        else:
            x_text = val + 0.0015
            ha = "left"
            y_off = 0.0
        ax.text(
            x_text,
            i + y_off,
            txt,
            va="center",
            ha=ha,
            fontsize=8.4,
            fontweight="bold" if i in (2, 5) else "normal",
            color="#212529",
        )

    ax.text(
        fll + 0.0015,
        2.6,
        "Friedland-Lai-Lim\nUpper Bound\n1.21679",
        fontsize=8.2,
        fontweight="bold",
        color="#212529",
        va="center",
        ha="left",
    )

    ax.annotate(
        "Only 0.00619\nremaining",
        xy=(1.2137, 4.65),
        xytext=(1.158, 4.36),
        fontsize=8.2,
        fontweight="bold",
        color="#b02a37",
        ha="center",
        arrowprops=dict(arrowstyle="->", color="#b02a37", lw=1.25, connectionstyle="arc3,rad=-0.06"),
        bbox=dict(boxstyle="round,pad=0.28", fc="#fff9db", ec="#e67700", lw=0.85),
    )

    ax.set_yticks(y_pos)
    ax.set_yticklabels([e[0] for e in entries], fontsize=8.3)
    ax.set_xlim(1.127, 1.238)
    ax.set_ylim(-0.6, len(entries) - 0.20)
    ax.set_xlabel("Quaternionic Grothendieck Constant $K_G^{\\mathbb{H}}$", fontsize=9.5, fontweight="bold")
    ax.set_title("Quaternionic Grothendieck Constant $K_G^{\\mathbb{H}}$: Closing 92.7% of the Classical Gap", fontsize=10.5, fontweight="bold", pad=10)
    ax.grid(axis="x", linestyle="-", alpha=0.22)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.tight_layout(rect=[0.0, 0.055, 1.0, 1.0])
    fig.text(
        0.5,
        0.018,
        "Gap closure to Friedland-Lai-Lim (1.21679): 92.7% from BBT (1.13177), 87.4% from composition bound (1.16751), 83.9% from Davie-Reeds (1.17839).",
        ha="center",
        va="center",
        fontsize=7.6,
        color="#495057",
    )
    out_path = OUT_DIR / "fig1_kgh_gap_closure.png"
    fig.savefig(out_path, dpi=140)
    plt.close(fig)
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.8), dpi=135)

    # Panel (a): K_G(3->2) and K_G(4->2) comparison
    items_a = [
        ("Hughes Lean (Dec 2026)", 1.09336, "#868e96"),
        ("DVP Lasserre-SDP (2026)", 1.10280, "#495057"),
        ("Thm 5 Radial CAP", 1.10665, "#1c7ed6"),
        ("Thm B Arb CAP [Best]", 1.11420, "#c92a2a"),
        ("", np.nan, "none"),
        ("Lean 4.36.0 (KG42)", 1.15259, "#2b8a3e"),
        ("Thm 5 Radial CAP", 1.15796, "#1c7ed6"),
        ("Thm C Arb CAP [Best Cert.]", 1.16400, "#d9480f"),
        ("DVP Heuristic 120-cell (2026)", 1.17410, "#868e96"),
        ("Bene-Vertesi Ceiling", 1.18655924, "#5f3dc4"),
    ]
    y_a = np.arange(len(items_a))
    for i, (lbl, val, col) in enumerate(items_a):
        if np.isnan(val):
            continue
        if "Ceiling" in lbl:
            ax1.scatter([val], [i], marker="D", color=col, s=55, zorder=4)
            ax1.hlines(i, 1.08, val, color=col, linestyle="--", linewidth=1.2, alpha=0.65)
            x_off = 0.0035
        elif "Heuristic" in lbl:
            ax1.barh(i, val - 1.08, left=1.08, height=0.62, color=col, alpha=0.55, edgecolor="#495057", hatch="//", linewidth=0.7)
            x_off = 0.0018
        else:
            ax1.barh(i, val - 1.08, left=1.08, height=0.62, color=col, alpha=0.88, edgecolor="none")
            x_off = 0.0018
        ax1.text(val + x_off, i, f"{val:.5f}", va="center", ha="left", fontsize=7.6,
                 fontweight="bold" if ("Best" in lbl) else "normal")

    ax1.axhline(4.0, color="#adb5bd", linestyle="-", linewidth=0.8)
    ax1.text(1.083, 3.55, "$K_G(3 \\to 2)$", fontsize=8.5, fontweight="bold", color="#212529")
    ax1.text(1.083, 9.45, "$K_G(4 \\to 2)$", fontsize=8.5, fontweight="bold", color="#212529")
    ax1.set_yticks([i for i, x in enumerate(items_a) if x[0]])
    ax1.set_yticklabels([x[0] for x in items_a if x[0]], fontsize=7.7)
    ax1.set_xlim(1.08, 1.205)
    ax1.set_ylim(-0.6, 9.9)
    ax1.set_xlabel("Constant Value", fontsize=9.0, fontweight="bold")
    ax1.set_title("(a) $K_G(3 \\to 2)$ and $K_G(4 \\to 2)$ Benchmarks", fontsize=9.6, fontweight="bold")
    ax1.grid(axis="x", alpha=0.22)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel (b): Certified lower bounds vs BBT baseline across (d -> n)
    cases = [
        ("4 -> 3", 4, 3, 1.05752),
        ("inf -> 8", None, 8, 1.10681),
        ("3 -> 2*", 3, 2, 1.11420),
        ("4 -> 2*", 4, 2, 1.16400),
        ("5 -> 2", 5, 2, 1.19418),
        ("inf -> 4", None, 4, 1.19594),
        ("6 -> 2", 6, 2, 1.21923),
        ("inf -> 3", None, 3, 1.25087),
        ("inf -> 2", None, 2, 1.35474),
    ]
    y_b = np.arange(len(cases))
    bbts = [bbt_bound(d, n) for _, d, n, _ in cases]
    ours = [v for _, _, _, v in cases]

    for i, (lbl, _, _, v) in enumerate(cases):
        b = bbts[i]
        ax2.hlines(i, b, v, color="#1971c2", linewidth=3.0, zorder=2)
        ax2.scatter([b], [i], color="#868e96", s=45, zorder=3, label="BBT (2011) P1 baseline" if i == 0 else None)
        ax2.scatter([v], [i], color="#c92a2a" if "*" in lbl else "#1971c2", s=55, zorder=4,
                    label="Thm B / C (full CAP)" if lbl == "3 -> 2*" else ("Thm 5 (radial CAP)" if i == 0 else None))
        ax2.text(v + 0.006, i, f"{v:.4f} (+{v - b:.4f})", va="center", ha="left", fontsize=7.5, color="#212529")

    ax2.set_yticks(y_b)
    ax2.set_yticklabels([c[0] for c in cases], fontsize=8.0)
    ax2.set_xlim(1.02, 1.448)
    ax2.set_xlabel("Certified Lower Bound on $K_G(d \\to n)$", fontsize=9.0, fontweight="bold")
    ax2.set_title("(b) Interval-Certified $K_G(d \\to n)$ vs BBT Baseline", fontsize=9.6, fontweight="bold")
    ax2.grid(axis="x", alpha=0.22)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.4)

    fig.tight_layout(rect=[0.0, 0.055, 1.0, 1.0])
    fig.text(
        0.5,
        0.015,
        "Notation guard: $K_G(\\infty \\to n) \\neq K_G(n) = K_G(n \\to 1)$.  *Full spherical harmonic dual CAP (Theorems B and C); others use radial weights (Theorem 5).",
        ha="center",
        va="center",
        fontsize=7.8,
        color="#495057",
    )
    out_path = OUT_DIR / "fig2_vector_grothendieck_landscape.png"
    fig.savefig(out_path, dpi=135)
    plt.close(fig)
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
