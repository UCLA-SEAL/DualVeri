"""
Paper-ready coverage figure (PDF, LaTeX-compatible).

Produces a 1×3 row: Line | Branch | Method coverage.
Y-axis labels omitted; right-side % ticks shown without text.

Usage:
    python plot_paper.py
    python plot_paper.py --out my_figure.pdf
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker

_DIR = Path(__file__).resolve().parent
_BASELINES = _DIR.parents[1] / "baselines"
_BASELINE_RESULTS = {
    "CometFuzz": _BASELINES / "CometFuzz/results/comet_coverage/coverage_results.json",
    "LLM-PBT": _BASELINES / "LLM-PBT/results/b1_plan_55_medium_dedup/coverage/coverage_results.json",
}

# ── Display names & aesthetics ────────────────────────────────────────────────
_SERIES = [
    # (json_dir,       display_name,   color,       linestyle, zorder)
    ("PS1",          "HOE",          "#1f77b4",   "-",        3),
    ("PS2",          "UDF",          "#ff7f0e",   "-",        3),
    ("PS3",          "AggDecomp",    "#2ca02c",   "-",        3),
    ("PS5",          "Subsump",      "#9467bd",   "-",        3),
    ("CometFuzz",    "CometFuzz",    "#555555",   (0,(5,2)),  2),
    ("LLM-PBT",       "LLM-PBT",     "#e377c2",  (0,(2,2)),  2),
]

_ALPHA_FILL = 0.08
PLOT_RESIDUAL_RISK = False


def _load(dirname: str, results_dir: Path | None = None) -> dict | None:
    if results_dir is None:
        f = _BASELINE_RESULTS.get(dirname, _DIR / dirname / "coverage_results.json")
    else:
        f = results_dir / dirname / "coverage_results.json"
    if not f.exists():
        print(f"[WARN] {f} not found — skipping")
        return None
    return json.loads(f.read_text())


def _xs(tl): return [e["n_cumulative"] for e in tl]
def _ys(tl, key): return [e[key] for e in tl]


def plot_paper(out_pdf: Path, results_dir: Path | None = None) -> None:
    series = []
    for dirname, name, color, ls, zo in _SERIES:
        d = _load(dirname, results_dir)
        if d is None:
            continue
        series.append((name, d, color, ls, zo))
    if not series:
        raise SystemExit("Run the coverage replay and processing commands before plotting.")

    # ── Figure setup ─────────────────────────────────────────────────────────
    plt.rcParams.update({
        "font.family":       "DejaVu Sans",
        "font.size":         11,
        "axes.titlesize":    13,
        "axes.labelsize":    11,
        "xtick.labelsize":   10,
        "ytick.labelsize":   10,
        "legend.fontsize":   10,
        "figure.dpi":        150,
        "pdf.fonttype":      42,
        "ps.fonttype":       42,
    })

    TICK_COLOR = "#999999"
    nrows = 2 if PLOT_RESIDUAL_RISK else 1
    fig, axes = plt.subplots(nrows, 3, figsize=(14, 3.0 if nrows == 1 else 6))
    fig.subplots_adjust(hspace=0.42, wspace=0.08)
    if nrows == 1:
        axes = axes[None, :]

    # ── Row 0: Line, Branch, Method coverage ─────────────────────────────────
    cov_cols = [
        ("cum_line_covered",   "line_total",   "Line coverage"),
        ("cum_probe_covered",  None,            "Branch coverage"),
        ("cum_method_covered", "method_total",  "Method coverage"),
    ]

    for col, (cov_key, total_key, title) in enumerate(cov_cols):
        ax = axes[0, col]
        ax.set_title(title, fontweight="bold")
        ax.set_xlabel("")
        ax.set_ylabel("")
        ax.grid(True, linestyle="--", alpha=0.3, linewidth=0.6)
        ax.yaxis.set_major_formatter(mticker.FuncFormatter(lambda v, _: f"{int(v):,}"))
        # Left y-axis: labels inside, gray, close to tick marks
        ax.tick_params(axis="y", direction="in", length=4, pad=-4,
                       labelcolor=TICK_COLOR)
        ax.tick_params(axis="x", labelcolor=TICK_COLOR)
        for lbl in ax.yaxis.get_majorticklabels():
            lbl.set_horizontalalignment("left")

        for name, data, color, ls, zo in series:
            tl = data["timeline"]
            xs = _xs(tl)
            ys = _ys(tl, cov_key)
            lw = 1.8 if zo == 3 else 1.4
            ax.fill_between(xs, ys, alpha=_ALPHA_FILL, color=color)
            ax.plot(xs, ys, color=color, linewidth=lw, linestyle=ls,
                    label=name, zorder=zo)

        if col == 2:
            ax.legend(loc="lower right", framealpha=0.85, edgecolor="none",
                      fontsize=10)

        if total_key:
            ax2 = ax.twinx()
            ax2.set_ylabel("")
            ax2.yaxis.set_major_formatter(mticker.FormatStrFormatter("%.0f%%"))
            for name, data, color, ls, zo in series:
                tl = data["timeline"]
                total = tl[-1].get(total_key, 1) or 1
                xs = _xs(tl)
                ys_pct = [e[cov_key] / total * 100 for e in tl]
                ax2.plot(xs, ys_pct, linewidth=0)
            ax2.set_ylim(0, None)
            if col == 2:
                # 3rd subplot: % labels outside (clear of legend)
                ax2.tick_params(axis="y", direction="out", labelright=True,
                                pad=3, labelcolor=TICK_COLOR)
            else:
                # Other subplots: % labels inside, gray, close to tick marks
                ax2.tick_params(axis="y", direction="in", length=4, pad=-4,
                                labelright=True, labelcolor=TICK_COLOR)
                for lbl in ax2.yaxis.get_majorticklabels():
                    lbl.set_horizontalalignment("right")

    # ── Row 1: Good-Turing residual risk (disabled) ───────────────────────────
    if PLOT_RESIDUAL_RISK:
        risk_cols = [
            ("residual_risk_line",   "Line coverage"),
            ("residual_risk_probe",  "Branch coverage"),
            ("residual_risk_method", "Method coverage"),
        ]
        for col, (risk_key, title) in enumerate(risk_cols):
            ax = axes[1, col]
            ax.set_title(f"{title} — residual risk", fontweight="bold")
            ax.set_xlabel("Cumulative test executions")
            ax.set_ylabel("")
            ax.grid(True, linestyle="--", alpha=0.3, linewidth=0.6)

            for name, data, color, ls, zo in series:
                tl = data["timeline"]
                xs = _xs(tl)[1:]
                ys = _ys(tl, risk_key)[1:]
                lw = 1.8 if zo == 3 else 1.4
                ax.fill_between(xs, ys, alpha=_ALPHA_FILL, color=color)
                ax.plot(xs, ys, color=color, linewidth=lw, linestyle=ls,
                        label=name, zorder=zo)

            ax.set_yscale("log")
            ax.yaxis.set_major_formatter(
                mticker.FuncFormatter(lambda v, _: f"{v:.2g}")
            )
            ax.legend(loc="upper right", framealpha=0.85, edgecolor="none")

    fig.supxlabel("Cumulative test executions", fontsize=12, y=-0.04)
    plt.savefig(str(out_pdf), dpi=200, bbox_inches="tight")
    print(f"[plot_paper] → {out_pdf}")
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default=str(_DIR / "coverage_paper.png"))
    parser.add_argument("--results-dir", type=Path)
    args = parser.parse_args()
    plot_paper(Path(args.out), args.results_dir)


if __name__ == "__main__":
    main()
