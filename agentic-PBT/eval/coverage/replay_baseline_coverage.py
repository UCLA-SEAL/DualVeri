"""
Replay C1 baseline trial code.py files with JaCoCo instrumentation.

Each trial's code.py is a Hypothesis-based PySpark property test with one
@given-decorated function. We run it N_RUNS times (default 5) with different
hypothesis seeds. Each seed gets its own .exec file via JaCoCo TCP dump+reset,
so coverage is tracked at 1-seed granularity for Good-Turing analysis.

Usage:
    python replay_baseline_coverage.py \\
        [--results-dir results/b1_plan_55_medium] \\
        [--n-runs 5] \\
        [--trials LO HI]        # inclusive range (default: all) \\
        [--timeout 240]         # seconds per trial (all seeds) \\
        [--skip-existing]       # skip trials where all seed execs already exist \\
        [--no-compute]          # skip compute_baseline_coverage step at end
"""

import argparse
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# Paths / constants
# ---------------------------------------------------------------------------

_SCRIPT_DIR      = Path(__file__).parent
_REPO_ROOT       = _SCRIPT_DIR.resolve().parents[2]

JACOCO_AGENT     = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacocoagent.jar"
JACOCO_CLI       = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacococli.jar"
INCLUDES         = "org.apache.spark.sql.catalyst.*:org.apache.spark.sql.execution.*"
CONDA_ENV        = "pyspark-4.1.1"
TIMEOUT_S        = 240
N_RUNS           = 5
JACOCO_PORT      = 6300
_SIGTERM_GRACE_S = 15


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _find_trials(results_dir: Path, lo: int, hi: int) -> list[tuple[int, Path]]:
    result = []
    for d in sorted(results_dir.glob("trial_*")):
        try:
            idx = int(d.name.split("_")[1])
        except (IndexError, ValueError):
            continue
        if lo <= idx <= hi:
            cp = d / "code.py"
            if cp.exists():
                result.append((idx, cp))
    return result


# Harness: single JVM for all N seeds; JaCoCo runs as TCP server so we can
# dump+reset after each seed to produce one exec file per seed.
_HARNESS_TEMPLATE = """\
import importlib.util, sys, os, subprocess
from pyspark.sql import SparkSession as _SS

_JACOCOCLI  = {jacococli!r}
_PORT       = {port}
_EXEC_DIR   = {exec_dir!r}
_TRIAL      = {trial}
_SEEDS      = {seeds!r}
_CLEAN_ENV  = {{k: v for k, v in os.environ.items() if k != "JAVA_TOOL_OPTIONS"}}

# Pre-create SparkSession with small partition count.
# Test's getOrCreate() will reuse this session.
_SS.builder.master("local[2]") \\
    .config("spark.sql.shuffle.partitions", "2") \\
    .config("spark.default.parallelism", "2") \\
    .config("spark.ui.enabled", "false") \\
    .getOrCreate()

# Suppress spark.stop() so the JVM / JaCoCo agent stays alive across seeds.
_real_stop = _SS.stop
_SS.stop = lambda self: None

spec = importlib.util.spec_from_file_location("_trial_test", {code_py!r})
mod  = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
test_fn = next(v for k, v in vars(mod).items() if k.startswith("test_"))

for _k in _SEEDS:
    try:
        test_fn._hypothesis_internal_use_seed = _k
        test_fn()
        print(f"[seed {{_k}}] PASS")
    except Exception as _e:
        print(f"[seed {{_k}}] FAIL: {{str(_e)[:80]}}")
    finally:
        test_fn.__dict__.pop("_hypothesis_internal_use_seed", None)

    # Dump coverage for this seed and reset counters for the next seed.
    _exec_file = f"{{_EXEC_DIR}}/cov_trial_{{_TRIAL:03d}}_seed_{{_k:02d}}.exec"
    _r = subprocess.run(
        ["java", "-jar", _JACOCOCLI, "dump",
         "--address", "localhost", "--port", str(_PORT),
         "--destfile", _exec_file, "--reset"],
        capture_output=True, text=True, timeout=30, env=_CLEAN_ENV,
    )
    if _r.returncode != 0:
        print(f"[seed {{_k}}] dump failed: {{_r.stderr[-150:]}}")

# Restore stop and flush final coverage.
_SS.stop = _real_stop
try:
    _SS.builder.getOrCreate().stop()
except Exception:
    pass

sys.exit(0)
"""


def _run_trial(trial_idx: int, code_py: Path, cov_dir: Path, n_runs: int,
               timeout_s: int) -> tuple[str, int]:
    """
    Run all n_runs seeds in ONE JVM. Each seed writes its own exec file via
    JaCoCo TCP dump+reset.

    Returns (status, n_exec_created) where status is "ok", "timeout", or "fail".
    """
    harness = _HARNESS_TEMPLATE.format(
        jacococli=str(JACOCO_CLI),
        port=JACOCO_PORT,
        exec_dir=str(cov_dir),
        trial=trial_idx,
        code_py=str(code_py),
        seeds=list(range(n_runs)),
    )
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", prefix="baseline_harness_", delete=False
    ) as fh:
        fh.write(harness)
        harness_path = fh.name

    jopt = (
        f"-javaagent:{JACOCO_AGENT}"
        f"=output=tcpserver,port={JACOCO_PORT}"
        f",includes={INCLUDES}"
    )
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = jopt

    proc = subprocess.Popen(
        [sys.executable, harness_path],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        env=env,
        start_new_session=True,
    )
    timed_out = False
    try:
        proc.wait(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            pgid = os.getpgid(proc.pid)
            os.killpg(pgid, signal.SIGTERM)
            try:
                proc.wait(timeout=_SIGTERM_GRACE_S)
            except subprocess.TimeoutExpired:
                os.killpg(pgid, signal.SIGKILL)
                proc.wait()
        except ProcessLookupError:
            pass

    Path(harness_path).unlink(missing_ok=True)

    n_exec = sum(
        1 for k in range(n_runs)
        if (cov_dir / f"cov_trial_{trial_idx:03d}_seed_{k:02d}.exec").exists()
    )

    if timed_out:
        return "timeout", n_exec
    if n_exec == 0:
        return "fail", 0
    return "ok", n_exec


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--results-dir", required=True)
    parser.add_argument("--n-runs",      type=int, default=N_RUNS)
    parser.add_argument("--trials",      nargs=2, type=int, metavar=("LO", "HI"),
                        default=None)
    parser.add_argument("--timeout",     type=int, default=TIMEOUT_S)
    parser.add_argument("--skip-existing", action="store_true",
                        help="Skip trial if all seed execs already exist")
    parser.add_argument("--no-compute",  action="store_true")
    args = parser.parse_args()

    results_dir = Path(args.results_dir)
    cov_dir     = results_dir / "coverage"
    cov_dir.mkdir(parents=True, exist_ok=True)

    for jar in (JACOCO_AGENT, JACOCO_CLI):
        if not jar.exists():
            print(f"[ERROR] Not found: {jar}", file=sys.stderr)
            sys.exit(1)

    lo, hi = args.trials if args.trials else (0, 9999)
    trials = _find_trials(results_dir, lo, hi)
    if not trials:
        print(f"[ERROR] No code.py files found in {results_dir}")
        sys.exit(1)

    print(f"Replaying {len(trials)} trials × {args.n_runs} seeds = "
          f"{len(trials)} JVM invocations, {len(trials)*args.n_runs} exec files")
    print(f"  results-dir : {results_dir}")
    print(f"  timeout     : {args.timeout}s per trial")
    print(f"  jacoco port : {JACOCO_PORT}")
    print(f"  includes    : {INCLUDES}\n")

    n_ok = n_timeout = n_fail = n_skip = 0
    run_outcomes: list[dict] = []
    t0_total = time.time()

    for trial_idx, code_py in trials:
        all_exist = all(
            (cov_dir / f"cov_trial_{trial_idx:03d}_seed_{k:02d}.exec").exists()
            for k in range(args.n_runs)
        )
        if args.skip_existing and all_exist:
            print(f"  Trial {trial_idx:03d}  SKIP (all {args.n_runs} execs exist)")
            n_skip += 1
            run_outcomes.append({"trial": trial_idx, "status": "skipped_existing"})
            continue

        t0 = time.time()
        print(f"  Trial {trial_idx:03d}  seeds 0-{args.n_runs-1} ...", end="", flush=True)
        status, n_exec = _run_trial(trial_idx, code_py, cov_dir,
                                    n_runs=args.n_runs, timeout_s=args.timeout)
        elapsed = round(time.time() - t0, 1)

        if status == "ok":
            print(f"  OK  ({elapsed}s, {n_exec}/{args.n_runs} execs)", flush=True)
            n_ok += 1
            run_outcomes.append({"trial": trial_idx, "status": "ok",
                                 "elapsed_s": elapsed, "n_exec": n_exec})
        elif status == "timeout":
            print(f"  TIMEOUT ({elapsed}s, {n_exec}/{args.n_runs} execs)", flush=True)
            n_timeout += 1
            run_outcomes.append({"trial": trial_idx, "status": "timeout",
                                 "elapsed_s": elapsed, "n_exec": n_exec})
        else:
            print(f"  FAIL ({elapsed}s, 0 execs)", flush=True)
            n_fail += 1
            run_outcomes.append({"trial": trial_idx, "status": "fail",
                                 "elapsed_s": elapsed})

    total_elapsed = round(time.time() - t0_total, 1)
    print(f"\nDone: {n_ok} OK, {n_timeout} timeout, {n_fail} fail, {n_skip} skipped"
          f"  ({total_elapsed}s total)")

    meta_path = cov_dir / "replay_metadata.json"
    existing: dict = {}
    if meta_path.exists():
        try:
            for e in json.loads(meta_path.read_text()):
                existing[e["trial"]] = e
        except Exception:
            pass
    for e in run_outcomes:
        existing[e["trial"]] = e
    meta_path.write_text(json.dumps(
        sorted(existing.values(), key=lambda e: e["trial"]), indent=2))
    print(f"Metadata written to {meta_path}")

    if not args.no_compute and (n_ok > 0 or n_skip > 0):
        print(f"\nRunning compute_baseline_coverage.py ...")
        subprocess.run(
            [sys.executable, str(_SCRIPT_DIR / "compute_baseline_coverage.py"),
             "--results-dir", str(results_dir)],
            check=True,
        )


if __name__ == "__main__":
    main()
