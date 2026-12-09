"""Test execution for agentic-PBT.

Runs generated batch_test.py via conda environment (same pattern as mp-inst-agent).
Returns structured RunResult with per-test pass/fail info.
"""

import json
import os
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class TestResult:
    n_tests: int
    n_pass: int
    elapsed_s: float
    failures: list[dict] = field(default_factory=list)
    timeout: bool = False
    stdout: str = ""
    stderr: str = ""

    @property
    def all_passed(self) -> bool:
        return self.n_tests > 0 and self.n_pass == self.n_tests and not self.timeout

    @property
    def status(self) -> str:
        if self.timeout:
            return "timeout"
        if self.n_tests == 0:
            return "runtime_error"
        if self.all_passed:
            return "passed"
        return "failed"


def run_batch_test(
    batch_code: str,
    conda_env: str,
    timeout_s: int = 300,
) -> TestResult:
    """Run a batch_test.py string in the given conda environment."""

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", prefix="pbtest_", delete=False
    ) as fh:
        fh.write(batch_code)
        tmp_py = fh.name

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".json", prefix="pbres_", delete=False
    ) as fh:
        tmp_json = fh.name

    env = os.environ.copy()
    env["_BATCH_RESULTS_JSON"] = tmp_json

    t0 = time.time()
    try:
        proc = subprocess.run(
            ["conda", "run", "--no-capture-output", "-n", conda_env,
             "python3", tmp_py],
            capture_output=True, text=True, timeout=timeout_s, env=env,
        )
        elapsed = time.time() - t0
    except subprocess.TimeoutExpired:
        elapsed = time.time() - t0
        Path(tmp_py).unlink(missing_ok=True)
        Path(tmp_json).unlink(missing_ok=True)
        return TestResult(n_tests=0, n_pass=0, elapsed_s=elapsed, timeout=True,
                          failures=[{"index": -1, "traceback": f"TIMEOUT after {timeout_s}s"}])
    finally:
        Path(tmp_py).unlink(missing_ok=True)

    try:
        raw_results: list[dict] = json.loads(Path(tmp_json).read_text())
    except Exception:
        raw_results = []
    Path(tmp_json).unlink(missing_ok=True)

    failures = [r for r in raw_results if r.get("status") == "FAIL"]
    n_pass = sum(1 for r in raw_results if r.get("status") == "PASS")

    if not raw_results and proc.returncode != 0:
        # Parse stderr for error info
        err_lines = [
            l for l in proc.stderr.splitlines()
            if any(k in l for k in ("Error", "Traceback", "assert", "line "))
        ]
        failures = [{"index": -1, "traceback": "\n".join(err_lines[-25:])}]

    n_total = len(raw_results) if raw_results else (0 if proc.returncode != 0 else 0)

    return TestResult(
        n_tests=n_total,
        n_pass=n_pass,
        elapsed_s=elapsed,
        failures=failures,
        stdout=proc.stdout[-3000:],
        stderr=proc.stderr[-1000:],
    )


def compute_coverage(batch_code: str, col_types: list[str]) -> dict:
    """Static analysis of generated test code for coverage reporting."""
    code = batch_code.lower()
    return {
        "col_types": col_types,
        "null_in_generator": "none" in code or "nonetype" in code,
        "nan_in_generator": "nan" in code or "float('nan')" in code,
        "inf_in_generator": "inf" in code,
    }
