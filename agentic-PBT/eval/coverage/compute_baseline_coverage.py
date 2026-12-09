"""
Post-process per-run JaCoCo .exec files for C1 baseline into a coverage +
Good-Turing timeline with one data point per trial (aggregating all N runs).

Usage:
    conda run -n pyspark-4.1.1 python3 compute_baseline_coverage.py \\
        --results-dir results/b1_plan_55_medium_oldprompt \\
        [--n-runs 5] \\
        [--out results/b1_plan_55_medium_oldprompt/coverage/coverage_results.json]

Timeline granularity: one entry per trial (one exec file per trial; all N_RUNS
seeds ran in a single JVM). n_cumulative increments by N_RUNS per trial.

This matches mp-inst-agent/compute_coverage.py (one entry per round).
"""

import argparse
import csv
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

from parse_exec_binary import parse_exec

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

_SCRIPT_DIR  = Path(__file__).resolve().parent
_REPO_ROOT   = _SCRIPT_DIR.parents[2]
_JACOCOCLI   = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacococli.jar"
_JAVA        = shutil.which("java") or "java"


def _find_spark_jars() -> list[str]:
    try:
        import pyspark
        jars_dir = Path(pyspark.__file__).parent / "jars"
        return (
            glob.glob(str(jars_dir / "spark-catalyst*.jar")) +
            glob.glob(str(jars_dir / "spark-sql_*.jar"))
        )
    except ImportError:
        return []


# ---------------------------------------------------------------------------
# JaCoCo report helpers (copied from mp-inst-agent/compute_coverage.py)
# ---------------------------------------------------------------------------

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
    line_c = line_m = br_c = br_m = meth_c = meth_m = 0
    with open(csv_path, newline="") as f:
        for row in csv.DictReader(f):
            line_c  += int(row.get("LINE_COVERED",   0))
            line_m  += int(row.get("LINE_MISSED",    0))
            br_c    += int(row.get("BRANCH_COVERED", 0))
            br_m    += int(row.get("BRANCH_MISSED",  0))
            meth_c  += int(row.get("METHOD_COVERED", 0))
            meth_m  += int(row.get("METHOD_MISSED",  0))
    tl, tb, tm = line_c + line_m, br_c + br_m, meth_c + meth_m
    return {
        "line_covered":   line_c, "line_total":   tl,
        "line_pct":       round(line_c / tl  * 100, 2) if tl  else 0.0,
        "branch_covered": br_c,   "branch_total": tb,
        "branch_pct":     round(br_c  / tb  * 100, 2) if tb  else 0.0,
        "method_covered": meth_c, "method_total": tm,
        "method_pct":     round(meth_c / tm  * 100, 2) if tm  else 0.0,
    }


def _parse_xml_elements(xml_path: str) -> tuple[set, set]:
    lines: set[tuple] = set()
    methods: set[tuple] = set()
    tree = ET.parse(xml_path)
    root = tree.getroot()
    for pkg in root.iter("package"):
        pkg_name = pkg.get("name", "")
        for sf in pkg.iter("sourcefile"):
            sf_name = sf.get("name", "")
            for line in sf.iter("line"):
                if int(line.get("ci", 0)) > 0:
                    lines.add((pkg_name, sf_name, int(line.get("nr", 0))))
        for cls in pkg.iter("class"):
            cls_name = cls.get("name", "")
            for meth in cls.iter("method"):
                for counter in meth.iter("counter"):
                    if counter.get("type") == "METHOD" and int(counter.get("covered", 0)) > 0:
                        methods.add((pkg_name, cls_name, meth.get("name", ""), meth.get("desc", "")))
    return lines, methods


# ---------------------------------------------------------------------------
# ProofAuthor's s1/s2+ tracking
# ---------------------------------------------------------------------------

class CoverageState:
    """Tracks singleton (s1) and multi-covered (s2p) element sets.

    Also tracks singleton clusters: a cluster is the set of singletons introduced
    by the same test. n_clusters = number of tests that still have >= 1 singleton.
    residual_risk_prob = n_clusters / n  is the probability the next test covers
    at least one new element (Good-Turing, bounded to [0, 1]).
    """

    def __init__(self):
        self.s1:  set = set()
        self.s2p: set = set()
        self._element_to_test: dict = {}
        self._cluster_sizes:   dict = {}
        self.n_clusters: int = 0
        self._test_counter: int = 0

    def update(self, new_elements):
        test_id = self._test_counter
        self._test_counter += 1
        new_singletons = 0
        for e in new_elements:
            if e in self.s2p:
                pass
            elif e in self.s1:
                t_prime = self._element_to_test.pop(e)
                self.s1.discard(e)
                self.s2p.add(e)
                self._cluster_sizes[t_prime] -= 1
                if self._cluster_sizes[t_prime] == 0:
                    del self._cluster_sizes[t_prime]
                    self.n_clusters -= 1
            else:
                self.s1.add(e)
                self._element_to_test[e] = test_id
                new_singletons += 1
        if new_singletons > 0:
            self._cluster_sizes[test_id] = new_singletons
            self.n_clusters += 1

    @property
    def f1(self) -> int:
        return len(self.s1)

    @property
    def total_covered(self) -> int:
        return len(self.s1) + len(self.s2p)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def run(results_dir: Path, out_json: Path) -> None:
    jars = _find_spark_jars()
    if not jars:
        print("[ERROR] No Spark jars found. Run inside the pyspark-4.1.1 conda env.", file=sys.stderr)
        sys.exit(1)
    if not _JACOCOCLI.exists():
        print(f"[ERROR] jacococli.jar not found at {_JACOCOCLI}.", file=sys.stderr)
        sys.exit(1)

    cov_dir = results_dir / "coverage"

    # Find per-seed exec files: cov_trial_NNN_seed_KK.exec
    all_exec_files = sorted(cov_dir.glob("cov_trial_*_seed_*.exec"))
    if not all_exec_files:
        print(f"[ERROR] No cov_trial_NNN_seed_KK.exec files found in {cov_dir}", file=sys.stderr)
        sys.exit(1)

    # Parse and sort by (trial_idx, seed_idx)
    parsed: list[tuple[int, int, Path]] = []
    for ef in all_exec_files:
        parts = ef.stem.split("_")  # ["cov", "trial", "NNN", "seed", "KK"]
        try:
            trial_idx = int(parts[2])
            seed_idx  = int(parts[4])
            parsed.append((trial_idx, seed_idx, ef))
        except (IndexError, ValueError):
            continue
    parsed.sort()

    print(f"Processing {len(parsed)} .exec files ...")

    line_state   = CoverageState()
    method_state = CoverageState()
    probe_state  = CoverageState()
    n_cumulative = 0
    timeline     = []

    for trial_idx, seed_idx, ef in parsed:
        print(f"  Trial {trial_idx:03d} seed {seed_idx:02d} ...", end="", flush=True)

        agg: dict = {}
        with tempfile.TemporaryDirectory() as tmp:
            csv_out = os.path.join(tmp, "report.csv")
            xml_out = os.path.join(tmp, "report.xml")
            ok = _jacoco_report(str(ef), jars, csv_out, xml_out)
            if ok:
                agg = _parse_csv(csv_out)
                line_elems, method_elems = _parse_xml_elements(xml_out)

        if not agg:
            print(" SKIPPED (jacoco report failed)")
            continue

        probe_elems = parse_exec(str(ef))
        line_state.update(line_elems)
        method_state.update(method_elems)
        probe_state.update(probe_elems)

        n_cumulative += 1

        line_total   = agg.get("line_total", 1)
        method_total = agg.get("method_total", 1)
        cum_line_pct   = round(line_state.total_covered   / line_total   * 100, 2) if line_total   else 0.0
        cum_method_pct = round(method_state.total_covered / method_total * 100, 2) if method_total else 0.0

        entry = {
            "trial":            trial_idx,
            "seed":             seed_idx,
            "n_cumulative":     n_cumulative,
            **agg,
            "cum_line_covered":   line_state.total_covered,
            "cum_line_pct":       cum_line_pct,
            "cum_method_covered": method_state.total_covered,
            "cum_method_pct":     cum_method_pct,
            "cum_probe_covered":  probe_state.total_covered,
            "f1_line":          line_state.f1,
            "f1_method":        method_state.f1,
            "f1_probe":         probe_state.f1,
            "residual_risk_line":   line_state.f1   / n_cumulative,
            "residual_risk_method": method_state.f1 / n_cumulative,
            "residual_risk_probe":  probe_state.f1  / n_cumulative,
            "n_clusters_line":   line_state.n_clusters,
            "n_clusters_method": method_state.n_clusters,
            "n_clusters_probe":  probe_state.n_clusters,
            "residual_risk_prob_line":   line_state.n_clusters   / n_cumulative,
            "residual_risk_prob_method": method_state.n_clusters / n_cumulative,
            "residual_risk_prob_probe":  probe_state.n_clusters  / n_cumulative,
        }
        timeline.append(entry)

        print(
            f" cum_line={cum_line_pct:5.2f}%  cum_method={cum_method_pct:5.2f}%"
            f"  risk_line={entry['residual_risk_line']:.2f}"
            f"  risk_probe={entry['residual_risk_probe']:.2f}"
        )

    summary = {
        "n_trials":      len(set(e["trial"] for e in timeline)),
        "n_tests_total": n_cumulative,
        "timeline":      timeline,
    }
    out_json.write_text(json.dumps(summary, indent=2))
    print(f"\nWritten to {out_json}")

    if timeline:
        final = timeline[-1]
        print(f"\nFinal summary ({n_cumulative} test executions):")
        print(f"  Line   (cumul): {final['cum_line_covered']:>6}/{final['line_total']:>6} ({final['cum_line_pct']}%)  f1={final['f1_line']}  residual_risk={final['residual_risk_line']:.2f}")
        print(f"  Method (cumul): {final['cum_method_covered']:>6}/{final['method_total']:>6} ({final['cum_method_pct']}%)  f1={final['f1_method']}  residual_risk={final['residual_risk_method']:.2f}")
        print(f"  Branch/probe  : {final['cum_probe_covered']:>6} probes  f1={final['f1_probe']}  residual_risk={final['residual_risk_probe']:.2f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--results-dir", default="results/b1_plan_55_medium")
    parser.add_argument("--out",         default=None)
    args = parser.parse_args()

    results_dir = Path(args.results_dir)
    cov_dir     = results_dir / "coverage"
    out_json    = Path(args.out) if args.out else cov_dir / "coverage_results.json"

    if not results_dir.is_dir():
        print(f"[ERROR] results-dir not found: {results_dir}", file=sys.stderr)
        sys.exit(1)

    run(results_dir, out_json)
