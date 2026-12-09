"""Run generated Spark batches and save one JaCoCo .exec file per test."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

_SCRIPT_DIR  = Path(__file__).resolve().parent
_REPO_ROOT   = _SCRIPT_DIR.parent.parent.parent      # agentic-PBT/../..  = V/
_JACOCO_AGENT = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacocoagent.jar"
_JACOCO_CLI   = _REPO_ROOT / "pbt-core/spark-jacoco/lib/jacococli.jar"
_PS_ROOT      = _REPO_ROOT / "property-card-generation"   # PS1..PS5 discovery runs

INCLUDES   = "org.apache.spark.sql.catalyst.*:org.apache.spark.sql.execution.*"
CONDA_ENV  = "pyspark-4.1.1"
JAVA       = shutil.which("java") or "java"

# ---------------------------------------------------------------------------
# Batch-test parsing
# ---------------------------------------------------------------------------

_TEST_MARKER = "# ── test_"


def _is_ps2_format(batch_py: Path) -> bool:
    """PS2 format: shared module-level SparkSession + def test_N(): functions."""
    text = batch_py.read_text()
    return "def test_0():" in text and _TEST_MARKER not in text


def extract_test_blocks(batch_py: Path, n: int) -> list[str]:
    """Return first `n` test blocks from batch_test.py (between marker lines)."""
    lines = batch_py.read_text().splitlines()
    blocks: list[list[str]] = []
    current: list[str] | None = None
    for line in lines:
        if line.startswith("_n_pass ="):
            break
        if line.startswith(_TEST_MARKER):
            if current is not None:
                blocks.append("\n".join(current))
            current = [line]
            if len(blocks) >= n:
                break
        elif current is not None:
            current.append(line)
    if current is not None and len(blocks) < n:
        blocks.append("\n".join(current))
    return blocks[:n]


def extract_ps2_preamble(batch_py: Path) -> str:
    """Return everything up to (not including) the final test-call loop.

    Drops the `for _i, _fn in enumerate([...` runner and everything after it,
    so the harness can insert its own per-test calls with dump+reset.
    """
    lines = batch_py.read_text().splitlines()
    cut = len(lines)
    for i, line in enumerate(lines):
        if line.startswith("for _i, _fn in enumerate("):
            cut = i
            break
    return "\n".join(lines[:cut])


def patch_master_local2(code: str) -> str:
    """Ensure .master('local[2]') is set in every SparkSession builder chain.

    Handles three cases:
    1. Already has .master('local[2]') — no-op.
    2. Has .master(<other>) — replaces the value with 'local[2]'.
    3. No .master() at all — injects before .getOrCreate()).
    """
    import re
    # Case 1: already correct
    if '.master("local[2]")' in code or ".master('local[2]')" in code:
        return code
    # Case 2: has master with wrong value — replace
    patched, n = re.subn(r'\.master\(["\'][^"\']*["\']\)', '.master("local[2]")', code)
    if n:
        return patched
    # Case 3: no master at all — inject before .getOrCreate())
    patched = code.replace('.getOrCreate())', '.master("local[2]").getOrCreate())')
    if 'local[2]' not in patched:
        print("[WARN] patch_master_local2: pattern not found — SparkSession may use local[*]")
    return patched


# ---------------------------------------------------------------------------
# Harness generation
# ---------------------------------------------------------------------------

def build_harness(
    round_num: int,
    test_blocks: list[str],
    out_dir: Path,
    port: int,
    timeout_dump: int,
) -> str:
    """Build a self-contained Python harness script for one round."""
    header = f"""\
# Auto-generated replay harness — round {round_num:03d}
import subprocess as _sub, time as _time, json as _json, os as _os, shutil as _shutil
import sys as _sys, traceback as _tb
_JACOCOCLI  = {str(_JACOCO_CLI)!r}
_JACOCO_AGT = {str(_JACOCO_AGENT)!r}
_PORT      = {port}
_OUT_DIR   = {str(out_dir)!r}
_ROUND     = '{round_num:03d}'
_TIMEOUT_DUMP = {timeout_dump}
_timings   = []
_RESULTS   = []   # referenced by batch_test.py blocks

# Ensure pbt and pbt-core modules are importable (batch_test.py header sets this too)
_pbtcore = {str(_REPO_ROOT / "pbt-core")!r}
if _pbtcore not in _sys.path:
    _sys.path.insert(0, _pbtcore)

# Fix JAVA_HOME (conda env may point to a stale symlink) and load JaCoCo agent
_java_bin = _shutil.which('java')
if _java_bin:
    _os.environ['JAVA_HOME'] = str(_os.path.dirname(_os.path.dirname(_java_bin)))
_os.environ['JAVA_TOOL_OPTIONS'] = (
    f'-javaagent:{{_JACOCO_AGT}}=output=tcpserver,port={port},includes={INCLUDES}'
)
_JAVA = _java_bin or 'java'
_CLEAN_ENV = {{k: v for k, v in _os.environ.items() if k != 'JAVA_TOOL_OPTIONS'}}

def _dump_reset(_i):
    _out = _os.path.join(_OUT_DIR, f'round_{{_ROUND}}_test_{{_i:02d}}.exec')
    _t = _time.time()
    try:
        _r = _sub.run(
            [_JAVA, '-jar', _JACOCOCLI, 'dump',
             '--address', 'localhost', '--port', str(_PORT),
             '--destfile', _out, '--reset'],
            capture_output=True, timeout=_TIMEOUT_DUMP, env=_CLEAN_ENV,
        )
        _ok = _r.returncode == 0
        if not _ok:
            print(f'[dump_{{_i}}] WARN jacoco dump failed: {{_r.stderr.decode()[:120]}}', flush=True)
            open(_out, 'wb').close()
    except Exception as _e:
        print(f'[dump_{{_i}}] WARN dump exception: {{_e}}', flush=True)
        open(_out, 'wb').close()
        _ok = False
    return _ok, _time.time() - _t

"""
    parts = [header]

    for i, raw_block in enumerate(test_blocks):
        block = patch_master_local2(raw_block)
        parts.append(f"# ════ test_{i} ════")
        parts.append(f"_t0_{i} = _time.time()")
        parts.append(block)
        parts.append(f"_elapsed_test_{i} = _time.time() - _t0_{i}")
        parts.append(f"_dump_ok_{i}, _dump_s_{i} = _dump_reset({i})")
        parts.append(
            f"print(f'[timing] test_{i}: "
            f"test={{_elapsed_test_{i}:.2f}}s  dump={{_dump_s_{i}:.2f}}s  dump_ok={{_dump_ok_{i}}}', flush=True)"
        )
        parts.append(
            f"_timings.append({{'test': {i}, 'test_s': round(_elapsed_test_{i},3), "
            f"'dump_s': round(_dump_s_{i},3), 'dump_ok': _dump_ok_{i}}})"
        )
        parts.append("")

    # Write timing summary to disk
    summary_path = str(out_dir / f"round_{round_num:03d}_timings.json")
    parts.append(f"_summary_path = {summary_path!r}")
    parts.append("with open(_summary_path, 'w') as _f:")
    parts.append("    _json.dump({'timings': _timings}, _f, indent=2)")
    parts.append(f"print('[harness] round {round_num:03d} done', flush=True)")

    return "\n".join(parts)


def build_harness_ps2(
    round_num: int,
    preamble: str,
    n_tests: int,
    out_dir: Path,
    port: int,
    timeout_dump: int,
) -> str:
    """Build harness for PS2-format batch_test.py (shared SparkSession + def test_N)."""
    header = f"""\
# Auto-generated replay harness (PS2 format) — round {round_num:03d}
import subprocess as _sub, time as _time, json as _json, os as _os, shutil as _shutil
import sys as _sys
_sys.path.insert(0, {str(_REPO_ROOT / "pbt-core")!r})
_JACOCOCLI  = {str(_JACOCO_CLI)!r}
_JACOCO_AGT = {str(_JACOCO_AGENT)!r}
_PORT      = {port}
_OUT_DIR   = {str(out_dir)!r}
_ROUND     = '{round_num:03d}'
_TIMEOUT_DUMP = {timeout_dump}
_timings   = []
_RESULTS   = []

# Fix JAVA_HOME and load JaCoCo agent before SparkSession starts
_java_bin = _shutil.which('java')
if _java_bin:
    _os.environ['JAVA_HOME'] = str(_os.path.dirname(_os.path.dirname(_java_bin)))
_os.environ['JAVA_TOOL_OPTIONS'] = (
    f'-javaagent:{{_JACOCO_AGT}}=output=tcpserver,port={port},includes={INCLUDES}'
)
_JAVA = _java_bin or 'java'
_CLEAN_ENV = {{k: v for k, v in _os.environ.items() if k != 'JAVA_TOOL_OPTIONS'}}

def _dump_reset(_i):
    _out = _os.path.join(_OUT_DIR, f'round_{{_ROUND}}_test_{{_i:02d}}.exec')
    _t = _time.time()
    try:
        _r = _sub.run(
            [_JAVA, '-jar', _JACOCOCLI, 'dump',
             '--address', 'localhost', '--port', str(_PORT),
             '--destfile', _out, '--reset'],
            capture_output=True, timeout=_TIMEOUT_DUMP, env=_CLEAN_ENV,
        )
        _ok = _r.returncode == 0
        if not _ok:
            print(f'[dump_{{_i}}] WARN jacoco dump failed: {{_r.stderr.decode()[:120]}}', flush=True)
            open(_out, 'wb').close()
    except Exception as _e:
        print(f'[dump_{{_i}}] WARN dump exception: {{_e}}', flush=True)
        open(_out, 'wb').close()
        _ok = False
    return _ok, _time.time() - _t

"""
    patched_preamble = patch_master_local2(preamble)
    parts = [header, patched_preamble, ""]

    for i in range(n_tests):
        parts.append(f"# ════ test_{i} ════")
        parts.append(f"_t0_{i} = _time.time()")
        parts.append(f"try:")
        parts.append(f"    test_{i}()")
        parts.append(f"    print('[test_{i}] PASS', flush=True)")
        parts.append(f"except Exception as _e_{i}:")
        parts.append(f"    print(f'[test_{i}] FAIL: {{_e_{i}}}', flush=True)")
        parts.append(f"_elapsed_test_{i} = _time.time() - _t0_{i}")
        parts.append(f"_dump_ok_{i}, _dump_s_{i} = _dump_reset({i})")
        parts.append(
            f"print(f'[timing] test_{i}: "
            f"test={{_elapsed_test_{i}:.2f}}s  dump={{_dump_s_{i}:.2f}}s  dump_ok={{_dump_ok_{i}}}', flush=True)"
        )
        parts.append(
            f"_timings.append({{'test': {i}, 'test_s': round(_elapsed_test_{i},3), "
            f"'dump_s': round(_dump_s_{i},3), 'dump_ok': _dump_ok_{i}}})"
        )
        parts.append("")

    summary_path = str(out_dir / f"round_{round_num:03d}_timings.json")
    parts.append(f"_summary_path = {summary_path!r}")
    parts.append("with open(_summary_path, 'w') as _f:")
    parts.append("    _json.dump({'timings': _timings}, _f, indent=2)")
    parts.append(f"print('[harness] round {round_num:03d} done', flush=True)")

    return "\n".join(parts)


# ---------------------------------------------------------------------------
# Resumable check
# ---------------------------------------------------------------------------

def is_round_done(round_num: int, out_dir: Path, n_tests: int) -> bool:
    """True if all expected .exec files exist (even if zero-byte = failed test)
    AND the .done marker exists."""
    marker = out_dir / f"round_{round_num:03d}.done"
    if not marker.exists():
        return False
    for i in range(n_tests):
        f = out_dir / f"round_{round_num:03d}_test_{i:02d}.exec"
        if not f.exists():
            return False
    return True


def mark_round_done(round_num: int, out_dir: Path) -> None:
    (out_dir / f"round_{round_num:03d}.done").touch()


# ---------------------------------------------------------------------------
# Run one round
# ---------------------------------------------------------------------------

def run_round(
    round_num: int,
    batch_py: Path,
    out_dir: Path,
    port: int,
    n_tests: int,
    timeout_round: int,
    timeout_dump: int,
) -> dict:
    """Run one round with JaCoCo.  Always produces .exec placeholders + marks done."""
    out_dir.mkdir(parents=True, exist_ok=True)
    t_start = time.time()

    # Compile-check batch_test.py first
    src = batch_py.read_text()
    try:
        compile(src, str(batch_py), "exec")
    except SyntaxError as e:
        print(f"  [R{round_num:03d}] SyntaxError in batch_test.py: {e} — skipping exec, producing empty execs")
        for i in range(n_tests):
            (out_dir / f"round_{round_num:03d}_test_{i:02d}.exec").write_bytes(b"")
        mark_round_done(round_num, out_dir)
        return {"round": round_num, "status": "syntax_error", "elapsed": 0.0}

    if _is_ps2_format(batch_py):
        preamble = extract_ps2_preamble(batch_py)
        harness_code = build_harness_ps2(round_num, preamble, n_tests, out_dir, port, timeout_dump)
    else:
        blocks = extract_test_blocks(batch_py, n_tests)
        if len(blocks) < n_tests:
            print(f"  [R{round_num:03d}] only {len(blocks)} blocks found (expected {n_tests})")
        while len(blocks) < n_tests:
            blocks.append(f"# ── test_{len(blocks)} ── (not found)\npass")
        harness_code = build_harness(round_num, blocks, out_dir, port, timeout_dump)

    # Run harness in subprocess; JAVA_HOME + JAVA_TOOL_OPTIONS are fixed inside the harness
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", prefix=f"harness_r{round_num:03d}_", delete=False
    ) as tf:
        tf.write(harness_code)
        harness_path = tf.name

    status = "ok"
    try:
        proc = subprocess.Popen(
            ["conda", "run", "--no-capture-output", "-n", CONDA_ENV, "python3", harness_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        log_lines: list[str] = []
        try:
            stdout, _ = proc.communicate(timeout=timeout_round)
            log_lines = stdout.splitlines() if stdout else []
        except subprocess.TimeoutExpired:
            print(f"  [R{round_num:03d}] TIMEOUT after {timeout_round}s — killing")
            proc.kill()
            try:
                stdout, _ = proc.communicate(timeout=5)
                log_lines = stdout.splitlines() if stdout else []
            except Exception:
                pass
            status = "timeout"

        for ln in log_lines:
            print(f"    {ln}")

        if proc.returncode not in (0, None) and status == "ok":
            status = "proc_error"
            print(f"  [R{round_num:03d}] process exit code {proc.returncode}")

    except Exception as exc:
        print(f"  [R{round_num:03d}] exception launching harness: {exc}")
        status = "launch_error"

    finally:
        os.unlink(harness_path)

    # Ensure all exec placeholders exist (so n_cumulative always advances)
    for i in range(n_tests):
        f = out_dir / f"round_{round_num:03d}_test_{i:02d}.exec"
        if not f.exists():
            print(f"  [R{round_num:03d}] test_{i}: no exec produced — writing placeholder")
            f.write_bytes(b"")

    mark_round_done(round_num, out_dir)
    elapsed = time.time() - t_start
    print(f"  [R{round_num:03d}] done  status={status}  elapsed={elapsed:.1f}s")
    return {"round": round_num, "status": status, "elapsed": elapsed}


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def _find_rounds(generated_dir: Path, lo: int, hi: int) -> list[tuple[int, Path]]:
    result = []
    for d in sorted(generated_dir.glob("round_*")):
        try:
            n = int(d.name.split("_")[1])
        except (IndexError, ValueError):
            continue
        if lo <= n <= hi:
            bp = d / "batch_test.py"
            if bp.exists():
                result.append((n, bp))
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ps",             default="PS3",       help="PS subdirectory or comma-separated list (PS3,PS5)")
    parser.add_argument("--rounds",         nargs=2, type=int,   default=[1, 9999],  metavar=("LO", "HI"))
    parser.add_argument("--n-tests",        type=int,            default=5)
    parser.add_argument("--port",           type=int,            default=6300,
                                            help="TCP port for JaCoCo agent; parallel PSes use port, port+2, …")
    parser.add_argument("--timeout-round",  type=int,            default=200)
    parser.add_argument("--timeout-test",   type=int,            default=60,  help="unused directly; affects total timeout")
    parser.add_argument("--timeout-dump",   type=int,            default=10)
    parser.add_argument("--skip-existing",  action="store_true", default=True)
    parser.add_argument("--no-skip",        dest="skip_existing", action="store_false")
    args = parser.parse_args()

    # Parallel mode: --ps PS3,PS5  →  run each PS in its own thread with port, port+2, …
    ps_list = [p.strip() for p in args.ps.split(",") if p.strip()]
    if len(ps_list) > 1:
        import threading
        threads = []
        for i, ps in enumerate(ps_list):
            port = args.port + i * 2
            t = threading.Thread(
                target=_run_ps,
                args=(ps, args, port),
                name=f"replay-{ps}",
                daemon=True,
            )
            threads.append(t)
        print(f"[replay] parallel mode — {len(ps_list)} PSes: {ps_list}")
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        return

    _run_ps(args.ps, args, args.port)


def _run_ps(ps: str, args, port: int) -> None:

    ps_dir       = _PS_ROOT / ps
    generated    = ps_dir / "generated"
    dumps_dir    = _SCRIPT_DIR / ps / "dumps"
    dumps_dir.mkdir(parents=True, exist_ok=True)

    if not _JACOCO_AGENT.exists():
        print(f"[ERROR] JaCoCo agent not found: {_JACOCO_AGENT}", file=sys.stderr)
        sys.exit(1)
    if not generated.is_dir():
        print(f"[ERROR] generated dir not found: {generated}", file=sys.stderr)
        sys.exit(1)

    rounds = _find_rounds(generated, args.rounds[0], args.rounds[1])
    if not rounds:
        raise SystemExit(f"No batch_test.py inputs found in {generated}. Run property-card generation first.")
    print(f"[replay] PS={ps}  rounds found={len(rounds)}  n_tests={args.n_tests}  port={port}")
    print(f"[replay] dumps → {dumps_dir}")

    # Write settings note
    import datetime
    settings = {
        "ps": ps,
        "rounds": args.rounds,
        "n_tests_per_round": args.n_tests,
        "port": port,
        "timeout_round_s": args.timeout_round,
        "timeout_dump_s": args.timeout_dump,
        "skip_existing": args.skip_existing,
        "jacoco_includes": INCLUDES,
        "conda_env": CONDA_ENV,
        "started_at": datetime.datetime.now().isoformat(timespec="seconds"),
    }
    settings_path = _SCRIPT_DIR / ps / "settings.json"
    settings_path.parent.mkdir(parents=True, exist_ok=True)
    with settings_path.open("w") as _sf:
        json.dump(settings, _sf, indent=2)
    print(f"[replay] settings → {settings_path}")

    results = []
    for round_num, batch_py in rounds:
        if args.skip_existing and is_round_done(round_num, dumps_dir, args.n_tests):
            print(f"  [R{round_num:03d}] skip (already done)")
            results.append({"round": round_num, "status": "skipped"})
            continue

        print(f"\n[replay] Round {round_num:03d}  ({batch_py.name})")
        res = run_round(
            round_num, batch_py, dumps_dir,
            port=port,
            n_tests=args.n_tests,
            timeout_round=args.timeout_round,
            timeout_dump=args.timeout_dump,
        )
        results.append(res)

    summary_path = dumps_dir / "replay_summary.json"
    with summary_path.open("w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[replay] summary → {summary_path}")


if __name__ == "__main__":
    main()
