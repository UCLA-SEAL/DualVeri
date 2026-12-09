"""
API coverage line plot.
X-axis: k = number of synthesis samples used per property (1..20).
Y-axis: cumulative unique expression ops / DataFrame operators across
        first 100 properties × first k samples each.
For LLM-PBT: static count (flat line), since tests have fixed code.
"""
import argparse
import re
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

BASE_PS  = Path(__file__).resolve().parents[3] / "property-card-generation"
BASE_COV = Path(__file__).resolve().parent
OUT      = BASE_COV / "api_coverage_line.png"

N_PROPS  = 100   # first 100 properties per family
K_MAX    = 20    # samples per property

# ── helpers ──────────────────────────────────────────────────────────────────

_F_CALL     = re.compile(r'\bF\.([A-Za-z_][A-Za-z0-9_]*)\s*\(')
_DF_CALL    = re.compile(
    r'\.(agg|alias|asc|cache|checkpoint|coalesce|collect|count|'
    r'createDataFrame|createOrReplaceTempView|crossJoin|cube|'
    r'desc|distinct|drop|dropDuplicates|dropna|endswith|except_all|'
    r'exceptAll|fillna|filter|first|foreach|groupBy|head|'
    r'intersect|intersectAll|isin|join|like|limit|na|orderBy|'
    r'otherwise|over|persist|printSchema|repartition|replace|'
    r'rlike|rollup|sample|select|selectExpr|show|sort|sortWithinPartitions|'
    r'startswith|subtract|summary|take|toDF|toPandas|union|unionAll|'
    r'unionByName|unpivot|where|withColumn|withColumnRenamed|'
    r'withColumns|withMetadata|withWatermark)\s*\('
)

def parse_batch(path: Path):
    """
    Return list of (expr_funcs: frozenset, df_ops: frozenset) per test block.
    Handles two formats:
      - PS2 style: separated by 'def test_' function definitions
      - PS1/PS3/PS5 style: separated by '# ── test_X ──' comment markers
    """
    src = path.read_text(errors="replace")

    if re.search(r'^def test_', src, re.MULTILINE):
        parts = re.split(r'\n(?=def test_)', src)
        blocks = [p for p in parts if p.startswith("def test_")]
    else:
        parts = re.split(r'\n# ── test_\d+ ──\n', src)
        blocks = parts[1:]

    results = []
    for block in blocks:
        sql = frozenset(_F_CALL.findall(block))
        df  = frozenset(m.group(1) for m in _DF_CALL.finditer(block))
        results.append((sql, df))
    return results

def coverage_curve(ps_dir: str, generated_root: Path = BASE_PS):
    """Return (expr_by_k, df_by_k) lists indexed [0..K_MAX-1]."""
    rounds = sorted((generated_root / ps_dir / "generated").glob("round_*/batch_test.py"))[:N_PROPS]
    if not rounds:
        raise SystemExit(f"No generated batch tests for {ps_dir}. Run property-card generation first.")
    per_round = [parse_batch(batch) for batch in rounds]

    expr_by_k, df_by_k = [], []
    for k in range(1, K_MAX + 1):
        expr_union, df_union = set(), set()
        for funcs in per_round:
            for sql, df in funcs[:k]:
                expr_union.update(sql)
                df_union.update(df)
        expr_by_k.append(len(expr_union))
        df_by_k.append(len(df_union))
    return expr_by_k, df_by_k

def llm_pbt_static(results_dir: Path):
    """Return (n_expr, n_df) as scalars from LLM-PBT trial files."""
    trial_files = sorted(results_dir.glob("trial_*/code.py"))[:N_PROPS]
    if not trial_files:
        raise SystemExit(f"No generated LLM-PBT tests found in {results_dir}.")
    expr_union, df_union = set(), set()
    for trial in trial_files:
        src = trial.read_text(errors="replace")
        expr_union.update(_F_CALL.findall(src))
        df_union.update(m.group(1) for m in _DF_CALL.finditer(src))
    return len(expr_union), len(df_union)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline-dir", type=Path, required=True)
    parser.add_argument("--generated-root", type=Path, default=BASE_PS)
    parser.add_argument("--out", type=Path, default=OUT)
    args = parser.parse_args()

    # ── compute ───────────────────────────────────────────────────────────────────
    print("Computing PS curves…")
    PS_CONFIG = [
        ("PS1", "HOE",       "#1f77b4"),
        ("PS2", "UDF",       "#ff7f0e"),
        ("PS3", "AggDecomp", "#2ca02c"),
        ("PS5", "Subsump",   "#9467bd"),
    ]

    curves = {}
    for ps, label, _ in PS_CONFIG:
        print(f"  {ps}…")
        curves[label] = coverage_curve(ps, args.generated_root)

    print("Computing LLM-PBT static…")
    ff_expr, ff_df = llm_pbt_static(args.baseline_dir)
    print(f"  LLM-PBT: expr={ff_expr}, df={ff_df}")

    ks = list(range(1, K_MAX + 1))

    # ── plot ─────────────────────────────────────────────────────────────────────
    plt.rcParams.update({
        "font.family":    "DejaVu Sans",
        "font.size":      10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "figure.dpi":     150,
    })

    fig, (ax_expr, ax_df) = plt.subplots(1, 2, figsize=(9, 2.9))

    COLOR = {label: col for _, label, col in PS_CONFIG}
    FF_COLOR = "#e377c2"

    for label, (expr_curve, df_curve) in curves.items():
        ax_expr.plot(ks, expr_curve, label=label, color=COLOR[label], linewidth=1.8)
        ax_df.plot(ks,  df_curve,   label=label, color=COLOR[label], linewidth=1.8)

    # LLM-PBT flat line
    ax_expr.axhline(ff_expr, color=FF_COLOR, linewidth=1.5, linestyle="--", label="LLM-PBT")
    ax_df.axhline(ff_df,     color=FF_COLOR, linewidth=1.5, linestyle="--", label="LLM-PBT")

    for ax, title, ylabel in [
        (ax_expr, "Unique Expression Ops", "Distinct expression ops"),
        (ax_df,   "Unique DataFrame Ops",  "Distinct operators"),
    ]:
        ax.set_xlabel("Synthesis samples per property (k)")
        ax.set_ylabel(ylabel)
        ax.set_title(title, fontweight="bold")
        ax.set_xlim(1, K_MAX)
        ax.set_xticks([1, 5, 10, 15, 20])
        ax.legend(fontsize=9, loc="upper right", bbox_to_anchor=(1.0, 0.88))
        ax.grid(linestyle="--", alpha=0.35, linewidth=0.6)
        ax.spines[["top", "right"]].set_visible(False)

    fig.tight_layout(pad=1.0)
    fig.savefig(args.out, dpi=200, bbox_inches="tight")
    print(f"Saved {args.out}")


if __name__ == "__main__":
    main()
