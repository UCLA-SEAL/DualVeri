"""
Post-process per-test JaCoCo .exec files into a coverage + Good-Turing timeline.

Usage:
    python compute.py --ps PS3
    python compute.py --ps PS3 --out PS3/coverage_results.json

Output: coverage_results.json with per-test timeline entries including:
  - cum_line_pct, cum_method_pct        (cumulative coverage %)
  - residual_risk_line, residual_risk_probe  (Good-Turing f1/n)
  - n_clusters_*                          (number of singleton-introducing tests)

x-axis: n_cumulative increments by 1 per expected test slot, even for empty/missing execs.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

from parse_exec_binary import parse_exec

_SCRIPT_DIR = Path(__file__).resolve().parent
_REPO_ROOT  = _SCRIPT_DIR.parent.parent.parent
_JACOCOCLI  = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacococli.jar"
_JAVA = (
    shutil.which("java")
    or str(Path(os.environ.get("CONDA_PREFIX", "")) / "bin" / "java")
    or "java"
)

# ---------------------------------------------------------------------------
# JaCoCo report helpers
# ---------------------------------------------------------------------------

def _find_spark_jars() -> list[str]:
    try:
        import pyspark
        import glob
        jars_dir = Path(pyspark.__file__).parent / "jars"
        return (
            glob.glob(str(jars_dir / "spark-catalyst*.jar")) +
            glob.glob(str(jars_dir / "spark-sql_*.jar"))
        )
    except ImportError:
        return []


def _jacoco_report(exec_file: str, jars: list[str], csv_out: str, xml_out: str) -> bool:
    cmd = [_JAVA, "-jar", str(_JACOCOCLI), "report", exec_file]
    for j in jars:
        cmd += ["--classfiles", j]
    cmd += ["--csv", csv_out, "--xml", xml_out]
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if r.returncode != 0:
        print(f"  [WARN] jacoco report failed: {r.stderr.decode()[:200]}")
        return False
    return True


def _parse_csv(csv_path: str) -> dict:
    lc = lm = bc = bm = mc = mm = 0
    with open(csv_path, newline="") as f:
        for row in csv.DictReader(f):
            lc += int(row.get("LINE_COVERED",   0))
            lm += int(row.get("LINE_MISSED",    0))
            bc += int(row.get("BRANCH_COVERED", 0))
            bm += int(row.get("BRANCH_MISSED",  0))
            mc += int(row.get("METHOD_COVERED", 0))
            mm += int(row.get("METHOD_MISSED",  0))
    tl, tb, tm = lc + lm, bc + bm, mc + mm
    return {
        "line_covered": lc,   "line_total": tl,
        "line_pct":     round(lc / tl * 100, 2) if tl else 0.0,
        "branch_covered": bc, "branch_total": tb,
        "branch_pct":     round(bc / tb * 100, 2) if tb else 0.0,
        "method_covered": mc, "method_total": tm,
        "method_pct":     round(mc / tm * 100, 2) if tm else 0.0,
    }


def _parse_xml_elements(xml_path: str) -> tuple[set, set]:
    lines: set = set()
    methods: set = set()
    root = ET.parse(xml_path).getroot()
    for pkg in root.iter("package"):
        pn = pkg.get("name", "")
        for sf in pkg.iter("sourcefile"):
            sn = sf.get("name", "")
            for line in sf.iter("line"):
                if int(line.get("ci", 0)) > 0:
                    lines.add((pn, sn, int(line.get("nr", 0))))
        for cls in pkg.iter("class"):
            cn = cls.get("name", "")
            for meth in cls.iter("method"):
                for counter in meth.iter("counter"):
                    if counter.get("type") == "METHOD" and int(counter.get("covered", 0)) > 0:
                        methods.add((pn, cn, meth.get("name", ""), meth.get("desc", "")))
    return lines, methods


# ---------------------------------------------------------------------------
# Good-Turing coverage state
# ---------------------------------------------------------------------------

class CoverageState:
    """Tracks s1 (singletons) and s2+ (multi-covered) elements for Good-Turing."""

    def __init__(self):
        self.s1:  set = set()
        self.s2p: set = set()
        self._elem_to_test: dict = {}
        self._cluster_sizes: dict = {}
        self.n_clusters: int = 0
        self._counter: int = 0

    def update(self, elements):
        tid = self._counter
        self._counter += 1
        new_singletons = 0
        for e in elements:
            if e in self.s2p:
                pass
            elif e in self.s1:
                t_prev = self._elem_to_test.pop(e)
                self.s1.discard(e)
                self.s2p.add(e)
                self._cluster_sizes[t_prev] -= 1
                if self._cluster_sizes[t_prev] == 0:
                    del self._cluster_sizes[t_prev]
                    self.n_clusters -= 1
            else:
                self.s1.add(e)
                self._elem_to_test[e] = tid
                new_singletons += 1
        if new_singletons > 0:
            self._cluster_sizes[tid] = new_singletons
            self.n_clusters += 1

    @property
    def f1(self) -> int:
        return len(self.s1)

    @property
    def total_covered(self) -> int:
        return len(self.s1) + len(self.s2p)


# ---------------------------------------------------------------------------
# Enumerate expected exec files
# ---------------------------------------------------------------------------

def _find_exec_slots(dumps_dir: Path, n_tests: int) -> list[tuple[int, int, Path | None]]:
    """Return (round, test, path_or_None) for all expected exec slots in order."""
    done_rounds = sorted(
        int(f.stem.split("_")[1])
        for f in dumps_dir.glob("round_*.done")
        if f.stem.count("_") == 1
    )
    slots = []
    for rn in done_rounds:
        for ti in range(n_tests):
            f = dumps_dir / f"round_{rn:03d}_test_{ti:02d}.exec"
            slots.append((rn, ti, f if f.exists() else None))
    return slots


# ---------------------------------------------------------------------------
# Main compute pass
# ---------------------------------------------------------------------------

def compute(dumps_dir: Path, out_json: Path, n_tests: int) -> None:
    jars = _find_spark_jars()
    if not jars:
        print("[ERROR] No Spark jars found.", file=sys.stderr)
        sys.exit(1)
    if not _JACOCOCLI.exists():
        print(f"[ERROR] jacococli.jar not found: {_JACOCOCLI}", file=sys.stderr)
        sys.exit(1)

    slots = _find_exec_slots(dumps_dir, n_tests)
    if not slots:
        print(f"[ERROR] No completed rounds found in {dumps_dir}", file=sys.stderr)
        sys.exit(1)

    print(f"[compute] {len(slots)} test slots across {len(set(s[0] for s in slots))} rounds")

    line_st   = CoverageState()
    method_st = CoverageState()
    probe_st  = CoverageState()
    n_cumul   = 0
    timeline  = []

    # We need totals from a non-empty exec for denominator
    line_total = method_total = None

    for round_num, test_idx, exec_path in slots:
        n_cumul += 1
        label = f"R{round_num:03d}_t{test_idx:02d}"

        # Empty / missing exec → still advance n_cumulative
        is_empty = (exec_path is None) or (exec_path.stat().st_size == 0)

        if is_empty:
            print(f"  {label}: empty exec — advancing n_cumulative only")
            line_st.update(set())
            method_st.update(set())
            probe_st.update(set())
            entry = _make_entry(
                round_num, test_idx, n_cumul,
                line_st, method_st, probe_st,
                line_total, method_total,
                agg={}, status="empty",
            )
            timeline.append(entry)
            continue

        # Process exec file
        agg: dict = {}
        line_elems: set = set()
        method_elems: set = set()
        probe_elems: set = set()

        with tempfile.TemporaryDirectory() as tmp:
            csv_out = os.path.join(tmp, "report.csv")
            xml_out = os.path.join(tmp, "report.xml")
            ok = _jacoco_report(str(exec_path), jars, csv_out, xml_out)
            if ok:
                agg = _parse_csv(csv_out)
                line_elems, method_elems = _parse_xml_elements(xml_out)
                if line_total is None and agg.get("line_total", 0) > 0:
                    line_total   = agg["line_total"]
                    method_total = agg["method_total"]

        probe_elems = parse_exec(exec_path)

        line_st.update(line_elems)
        method_st.update(method_elems)
        probe_st.update(probe_elems)

        entry = _make_entry(
            round_num, test_idx, n_cumul,
            line_st, method_st, probe_st,
            line_total, method_total,
            agg=agg, status="ok",
        )
        timeline.append(entry)
        print(
            f"  {label}: cum_line={entry['cum_line_pct']:5.2f}%"
            f"  cum_method={entry['cum_method_pct']:5.2f}%"
            f"  risk_line={entry['residual_risk_line']:.3f}"
            f"  risk_probe={entry['residual_risk_probe']:.3f}"
        )

    summary = {
        "n_rounds":      len(set(s[0] for s in slots)),
        "n_tests_total": n_cumul,
        "n_tests_per_round": n_tests,
        "timeline": timeline,
    }
    out_json.write_text(json.dumps(summary, indent=2))
    print(f"\n[compute] → {out_json}")

    if timeline:
        fin = timeline[-1]
        print(f"Final ({n_cumul} test execs):")
        print(f"  Line   {fin['cum_line_covered']:>6}/{fin.get('line_total', '?'):>6}"
              f"  ({fin['cum_line_pct']:.2f}%)  f1={fin['f1_line']}  risk={fin['residual_risk_line']:.3f}")
        print(f"  Method {fin['cum_method_covered']:>6}/{fin.get('method_total', '?'):>6}"
              f"  ({fin['cum_method_pct']:.2f}%)  f1={fin['f1_method']}  risk={fin['residual_risk_method']:.3f}")
        print(f"  Probe  {fin['cum_probe_covered']:>6}  f1={fin['f1_probe']}  risk={fin['residual_risk_probe']:.3f}")


def _make_entry(
    round_num, test_idx, n_cumul,
    line_st, method_st, probe_st,
    line_total, method_total,
    agg, status,
) -> dict:
    lt = line_total   or agg.get("line_total",   0) or 1
    mt = method_total or agg.get("method_total", 0) or 1
    return {
        "round":       round_num,
        "test":        test_idx,
        "n_cumulative": n_cumul,
        "status":      status,
        **{k: agg.get(k, 0) for k in ("line_covered", "line_total", "line_pct",
                                       "branch_covered", "branch_total", "branch_pct",
                                       "method_covered", "method_total", "method_pct")},
        "cum_line_covered":   line_st.total_covered,
        "cum_line_pct":       round(line_st.total_covered   / lt * 100, 2),
        "cum_method_covered": method_st.total_covered,
        "cum_method_pct":     round(method_st.total_covered / mt * 100, 2),
        "cum_probe_covered":  probe_st.total_covered,
        "f1_line":   line_st.f1,
        "f1_method": method_st.f1,
        "f1_probe":  probe_st.f1,
        "residual_risk_line":   line_st.f1   / n_cumul,
        "residual_risk_method": method_st.f1 / n_cumul,
        "residual_risk_probe":  probe_st.f1  / n_cumul,
        "n_clusters_line":   line_st.n_clusters,
        "n_clusters_method": method_st.n_clusters,
        "n_clusters_probe":  probe_st.n_clusters,
        "residual_risk_prob_line":   line_st.n_clusters   / n_cumul,
        "residual_risk_prob_method": method_st.n_clusters / n_cumul,
        "residual_risk_prob_probe":  probe_st.n_clusters  / n_cumul,
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ps",       default="PS3")
    parser.add_argument("--n-tests",  type=int, default=5)
    parser.add_argument("--dumps-dir", type=Path)
    parser.add_argument("--out",      default=None)
    args = parser.parse_args()

    dumps_dir = args.dumps_dir or _SCRIPT_DIR / args.ps / "dumps"
    out_json  = Path(args.out) if args.out else _SCRIPT_DIR / args.ps / "coverage_results.json"

    if not dumps_dir.is_dir():
        print(f"[ERROR] dumps dir not found: {dumps_dir}", file=sys.stderr)
        sys.exit(1)

    compute(dumps_dir, out_json, args.n_tests)


if __name__ == "__main__":
    main()
