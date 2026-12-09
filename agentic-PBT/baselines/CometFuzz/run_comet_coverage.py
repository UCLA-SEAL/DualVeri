"""Instrument PySpark and replay CometFuzz SQL queries against its Parquet data."""

import argparse
import json
import os
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# Paths / constants
# ---------------------------------------------------------------------------

_SCRIPT_DIR = Path(__file__).resolve().parent
_REPO_ROOT  = _SCRIPT_DIR.parents[2]          # <root>/agentic-PBT/baselines/CometFuzz -> <root>

JACOCO_AGENT = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacocoagent.jar"
JACOCO_CLI   = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacococli.jar"
INCLUDES     = "org.apache.spark.sql.catalyst.*:org.apache.spark.sql.execution.*"
JACOCO_PORT  = 6300
_SIGTERM_GRACE_S = 20

# The coverage processor treats the queries as one round.
_ROUND = 1


# ---------------------------------------------------------------------------
# Harness (runs inside the instrumented JVM subprocess)
# ---------------------------------------------------------------------------

_HARNESS_TEMPLATE = """\
import sys, os, threading, subprocess, time

_JACOCOCLI  = {jacococli!r}
_PORT       = {port}
_OUT_DIR    = {out_dir!r}
_ROUND      = "{round_num:03d}"
_TIMEOUT_S  = {timeout_s}
_CLEAN_ENV  = {{k: v for k, v in os.environ.items() if k != "JAVA_TOOL_OPTIONS"}}

QUERIES = {queries!r}

# ------------------------------------------------------------------
# Spark session with reduced parallelism for speed
# ------------------------------------------------------------------
from pyspark.sql import SparkSession

spark = (
    SparkSession.builder
    .appName("CometFuzz-Coverage")
    .master("local[2]")
    .config("spark.sql.shuffle.partitions", "2")
    .config("spark.default.parallelism",    "2")
    .config("spark.ui.enabled",             "false")
    .config("spark.driver.memory",          "4g")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")

# Register parquet tables as temp views
_data_dir = {data_dir!r}
for _tbl in ("test0", "test1", "test2"):
    _path = os.path.join(_data_dir, _tbl + ".parquet")
    if os.path.exists(_path):
        spark.read.parquet(_path).createOrReplaceTempView(_tbl)
    else:
        print(f"[WARN] Table {{_tbl}} not found at {{_path}}", flush=True)

# ------------------------------------------------------------------
# Per-query runner with timeout via thread + cancelAllJobs
# ------------------------------------------------------------------

def _run_query(q):
    err = [None]
    done = [False]
    def _worker():
        try:
            spark.sql(q).collect()
        except Exception as e:
            err[0] = e
        finally:
            done[0] = True
    t = threading.Thread(target=_worker, daemon=True)
    t.start()
    t.join(_TIMEOUT_S)
    if not done[0]:
        spark.sparkContext.cancelAllJobs()
        t.join(5)
        return "timeout"
    if err[0]:
        return f"error: {{str(err[0])[:100]}}"
    return "ok"


def _jacoco_dump(exec_path):
    r = subprocess.run(
        ["java", "-jar", _JACOCOCLI, "dump",
         "--address", "localhost", "--port", str(_PORT),
         "--destfile", exec_path, "--reset"],
        capture_output=True, text=True, timeout=30, env=_CLEAN_ENV,
    )
    if r.returncode != 0:
        print(f"  [WARN] jacoco dump failed: {{r.stderr[-150:]}}", flush=True)
        return False
    return True


# ------------------------------------------------------------------
# Main loop
# ------------------------------------------------------------------

os.makedirs(_OUT_DIR, exist_ok=True)
meta = []

for _i, _q in enumerate(QUERIES):
    _exec_path = os.path.join(_OUT_DIR, f"round_{{_ROUND}}_test_{{_i:02d}}.exec")
    _t0 = time.time()
    _status = _run_query(_q)
    _elapsed = round(time.time() - _t0, 2)
    _ok = _jacoco_dump(_exec_path)
    print(f"  [{{_i:03d}}] {{_status:<50}} {{_elapsed:5.1f}}s  dump={{_ok}}", flush=True)
    meta.append({{"query_idx": _i, "status": _status, "elapsed_s": _elapsed, "exec_ok": _ok}})

spark.stop()

import json
_meta_path = os.path.join(_OUT_DIR, "run_metadata.json")
open(_meta_path, "w").write(json.dumps(meta, indent=2))
print(f"\\nDone. Metadata -> {{_meta_path}}", flush=True)
sys.exit(0)
"""


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _load_queries(queries_file: Path, n: int) -> list[str]:
    queries = []
    with open(queries_file) as f:
        for line in f:
            line = line.strip()
            if line:
                queries.append(line)
            if len(queries) >= n:
                break
    return queries


def _count_existing_execs(out_dir: Path, n: int) -> int:
    return sum(
        1 for i in range(n)
        if (out_dir / f"round_{_ROUND:03d}_test_{i:02d}.exec").exists()
    )


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--queries-file", default=str(_SCRIPT_DIR / "comet_data/queries.sql"))
    parser.add_argument("--data-dir",     default=str(_SCRIPT_DIR / "comet_data"))
    parser.add_argument("--out-dir",      default=str(_SCRIPT_DIR / "results/comet_coverage"))
    parser.add_argument("--n-queries",    type=int, default=500)
    parser.add_argument("--timeout",      type=int, default=60,
                        help="Per-query timeout in seconds (default: 60)")
    parser.add_argument("--no-compute",  action="store_true",
                        help="Skip compute_coverage.py step at the end")
    args = parser.parse_args()

    queries_file = Path(args.queries_file).resolve()
    data_dir     = Path(args.data_dir).resolve()
    out_dir      = Path(args.out_dir).resolve()

    for jar in (JACOCO_AGENT, JACOCO_CLI):
        if not jar.exists():
            print(f"[ERROR] Not found: {jar}", file=sys.stderr)
            sys.exit(1)
    if not queries_file.exists():
        print(f"[ERROR] queries file not found: {queries_file}", file=sys.stderr)
        sys.exit(1)

    queries = _load_queries(queries_file, args.n_queries)
    if not queries:
        print("[ERROR] No queries loaded.", file=sys.stderr)
        sys.exit(1)

    out_dir.mkdir(parents=True, exist_ok=True)
    n_existing = _count_existing_execs(out_dir, len(queries))

    print(f"CometFuzz coverage run")
    print(f"  queries     : {len(queries)} (from {queries_file})")
    print(f"  data dir    : {data_dir}")
    print(f"  out dir     : {out_dir}/")
    print(f"  timeout     : {args.timeout}s per query")
    print(f"  jacoco port : {JACOCO_PORT}")
    print(f"  includes    : {INCLUDES}")
    if n_existing:
        print(f"  existing    : {n_existing}/{len(queries)} exec files (will be overwritten)")
    print()

    harness_code = _HARNESS_TEMPLATE.format(
        jacococli=str(JACOCO_CLI),
        port=JACOCO_PORT,
        out_dir=str(out_dir),
        round_num=_ROUND,
        timeout_s=args.timeout,
        queries=queries,
        data_dir=str(data_dir),
    )

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", prefix="comet_harness_", delete=False
    ) as fh:
        fh.write(harness_code)
        harness_path = fh.name

    # Fail fast if the JaCoCo TCP port is already bound (leftover from a
    # previous crashed run).  The JaCoCo agent opens the server, so if
    # the port is already in use the harness will silently fail to dump.
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as _s:
        _s.settimeout(1)
        if _s.connect_ex(("localhost", JACOCO_PORT)) == 0:
            print(
                f"[ERROR] Port {JACOCO_PORT} is already in use. "
                "A previous JaCoCo server may still be running. "
                "Kill it (e.g. `lsof -ti:{JACOCO_PORT} | xargs kill`) and retry.",
                file=sys.stderr,
            )
            sys.exit(1)

    jopt = (
        f"-javaagent:{JACOCO_AGENT}"
        f"=output=tcpserver,port={JACOCO_PORT}"
        f",includes={INCLUDES}"
    )
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = jopt

    t0 = time.time()
    proc = subprocess.Popen(
        [sys.executable, harness_path],
        stdout=sys.stdout,
        stderr=sys.stderr,
        env=env,
        start_new_session=True,
    )
    try:
        proc.wait()
    except KeyboardInterrupt:
        print("\n[INFO] Interrupted — killing harness ...", file=sys.stderr)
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
    elapsed = round(time.time() - t0, 1)
    n_done = _count_existing_execs(out_dir, len(queries))
    print(f"\nHarness finished in {elapsed}s — {n_done}/{len(queries)} exec files in {out_dir}/")

    if not args.no_compute and n_done > 0:
        (out_dir / f"round_{_ROUND:03d}.done").touch()
        compute_script = _REPO_ROOT / "agentic-PBT/eval/coverage/compute.py"
        subprocess.run(
            [sys.executable, str(compute_script),
             "--dumps-dir", str(out_dir), "--n-tests", str(len(queries)),
             "--out", str(out_dir / "coverage_results.json")],
            check=True,
        )


if __name__ == "__main__":
    main()
