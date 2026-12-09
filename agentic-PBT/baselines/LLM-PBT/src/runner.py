"""Execute a generated test string and capture the outcome."""

import ast
import re
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path
from typing import TypedDict


class RunResult(TypedDict):
    code: str           # the extracted Python source
    syntax_ok: bool
    import_ok: bool
    runtime_ok: bool
    failure_type: str   # "" | "syntax" | "import" | "runtime"
    error_msg: str


_CODE_FENCE = re.compile(r"```(?:python)?\s*\n(.*?)```", re.DOTALL)
_FENCE_OPEN = re.compile(r"^```(?:python)?\s*\n", re.MULTILINE)


def extract_code(raw: str) -> str:
    """Pull the first fenced code block.

    Handles three cases:
    - Properly fenced (opening + closing ```) → extract content
    - Opening fence but no closing fence (truncated) → strip the fence line
    - No fence at all → return as-is
    """
    if not raw.strip():
        return ""
    m = _CODE_FENCE.search(raw)
    if m:
        return m.group(1).strip()
    # Opening fence without closing — strip the fence header line
    m2 = _FENCE_OPEN.match(raw.strip())
    if m2:
        return raw.strip()[m2.end():].strip()
    return raw.strip()


def _find_test_functions(code: str) -> list[str]:
    """Return names of top-level functions starting with 'test_'."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return []
    return [
        node.name
        for node in ast.walk(tree)
        if isinstance(node, ast.FunctionDef) and node.name.startswith("test_")
    ]


def _strip_main_guards(code: str) -> str:
    """Remove top-level if __name__ == "__main__" blocks before adding harness."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return code

    def is_main_guard(node: ast.AST) -> bool:
        if not isinstance(node, ast.If):
            return False
        test = node.test
        if isinstance(test, ast.Compare) and len(test.ops) == 1 and len(test.comparators) == 1:
            left = test.left
            right = test.comparators[0]
            if isinstance(test.ops[0], (ast.Eq, ast.Is)):
                return (
                    isinstance(left, ast.Name)
                    and left.id == "__name__"
                    and isinstance(right, ast.Constant)
                    and right.value == "__main__"
                ) or (
                    isinstance(right, ast.Name)
                    and right.id == "__name__"
                    and isinstance(left, ast.Constant)
                    and left.value == "__main__"
                )
        return False

    ranges = [
        (node.lineno, node.end_lineno)
        for node in tree.body
        if is_main_guard(node) and node.end_lineno is not None
    ]
    if not ranges:
        return code

    lines = code.splitlines()
    removed = set()
    for start, end in ranges:
        removed.update(range(start, end + 1))
    return "\n".join(
        line
        for lineno, line in enumerate(lines, start=1)
        if lineno not in removed
    ).strip()


def _make_harness(test_names: list[str]) -> str:
    """Call each test function directly (no pytest needed)."""
    calls = "\n".join(f"        {name}()" for name in test_names)
    return (
        "\nif __name__ == '__main__':\n"
        "    import sys\n"
        "    try:\n"
        f"{calls}\n"
        "        print('ALL PASSED')\n"
        "        sys.exit(0)\n"
        "    except Exception as _e:\n"
        "        import traceback; traceback.print_exc()\n"
        "        sys.exit(1)\n"
    )


def run_generated_test(code: str, timeout: int = 120) -> RunResult:
    code = _strip_main_guards(code)
    result: RunResult = {
        "code": code,
        "syntax_ok": False,
        "import_ok": False,
        "runtime_ok": False,
        "failure_type": "",
        "error_msg": "",
    }

    # 1. Syntax check
    try:
        compile(code, "<generated>", "exec")
        result["syntax_ok"] = True
    except SyntaxError as exc:
        result["failure_type"] = "syntax"
        result["error_msg"] = str(exc)
        return result

    test_names = _find_test_functions(code)
    harness = _make_harness(test_names) if test_names else textwrap.dedent("""
if __name__ == "__main__":
    print("NO test_ FUNCTIONS FOUND")
    import sys; sys.exit(1)
""")

    # 2. Write to temp file and run via subprocess so PySpark can init properly
    with tempfile.NamedTemporaryFile(
        suffix=".py", mode="w", delete=False, dir="/tmp"
    ) as f:
        f.write(code + "\n" + harness)
        tmp_path = Path(f.name)

    try:
        proc = subprocess.run(
            [sys.executable, str(tmp_path)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        stderr = proc.stderr
        stdout = proc.stdout

        if proc.returncode == 0:
            result["import_ok"] = True
            result["runtime_ok"] = True
        else:
            combined = stderr + stdout
            # Only classify as import failure if a ModuleNotFoundError/ImportError
            # appears BEFORE any Hypothesis or Spark output (i.e. at import time).
            first_500 = combined[:500]
            if "ModuleNotFoundError" in first_500 or (
                "ImportError" in first_500
                and "hypothesis" not in first_500.lower()
                and "Falsifying" not in combined
            ):
                result["failure_type"] = "import"
            else:
                result["import_ok"] = True
                result["failure_type"] = "runtime"
            result["error_msg"] = (stderr + stdout)[-2000:]
    except subprocess.TimeoutExpired:
        result["import_ok"] = True
        result["failure_type"] = "runtime"
        result["error_msg"] = f"Timeout after {timeout}s"
    finally:
        tmp_path.unlink(missing_ok=True)

    return result
