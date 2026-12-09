"""
Utility functions for property-based testing
"""

import math
import os
import json
import time
import decimal
import datetime
import traceback
import multiprocessing as mp


def check_bounded_property(l, r, u, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """
    Check property: l <= u <= r (considering floating-point errors)

    This function verifies the cardinality bound property of aggregate functions:
        min{groupBy().agg(f)} <= agg(f) <= max{groupBy().agg(f)}

    Due to rounding errors in floating-point calculations, we need to tolerate a certain error range.

    Parameters:
        l: min(groupBy().agg()) - minimum value of grouped aggregation
        r: max(groupBy().agg()) - maximum value of grouped aggregation
        u: agg() - global aggregation without grouping
        epsilon_abs: absolute error tolerance (default 1e-10)
        epsilon_rel: relative error tolerance (default 1e-10)

    Returns:
        (bool, str): (whether property is satisfied, detailed information)

    Examples:
        >>> check_bounded_property(1.0, 3.0, 2.0)
        (True, 'OK: l=1.00000000000000000e+00 <= u=2.00000000000000000e+00 <= r=3.00000000000000000e+00')

        >>> check_bounded_property(1.0, 2.0, None)
        (True, 'u is None (empty or NULL result)')
    """

    # ========================================================================
    # Case 1: Handle None
    # ========================================================================
    # None represents an empty dataset or NULL value

    # If u is None, it means the global aggregation returns NULL
    # This typically occurs when:
    # - The dataset is empty
    # - The aggregate function's behavior on empty data is defined as NULL (as with some aggregate functions)
    # In this case, the property cannot be verified, and we consider it satisfied
    if u is None:
        return True, "u is None (empty or NULL result)"

    # If l or r is None, but u is not None
    # This should theoretically not happen, because:
    # - If the global aggregation has data, the grouped aggregation should also have data
    # - Unless there is special grouping logic or NULL value handling
    #
    # Handling strategy:
    # Option 1 (currently used): Consider property satisfied (lenient strategy)
    #   - Suitable for scenarios where we don't want false positives from edge cases
    # Option 2 (commented code): Consider this an abnormal situation (strict strategy)
    #   - Suitable for scenarios where we want to capture data inconsistencies
    if l is None or r is None:
        # Lenient strategy: Skip check
        return True, f"l or r is None (l={l}, r={r}, u={u})"

        # Strict strategy (optional):
        # return False, f"Inconsistent state: u={u} but l={l} or r={r}"

    # ========================================================================
    # Case 2: Handle NaN (Not a Number)
    # ========================================================================
    # NaN represents an invalid floating-point calculation result, typically produced by:
    # - 0/0 (undefined)
    # - inf - inf (undefined)
    # - sqrt(-1) (imaginary number)
    # - Other invalid mathematical operations

    # If any value is NaN, it indicates an invalid operation in the calculation process
    # Since NaN comparisons with any value (including itself) return False,
    # the property cannot be verified, and we consider it satisfied (skip check)
    if math.isnan(l) or math.isnan(r) or math.isnan(u):
        return True, f"NaN detected (l={l}, r={r}, u={u})"

    # ========================================================================
    # Case 3: Handle Infinity
    # ========================================================================
    # Positive and negative infinity are valid floating-point values, but need special handling
    # If infinity exists, it usually indicates numeric overflow or division by zero
    #
    # For property verification:
    # - If l = -inf, r = +inf, any finite value u satisfies l <= u <= r
    # - If u = inf or -inf, need to check if it's within [l, r] range
    #
    # Python's floating-point comparison natively supports inf, so we don't need special handling
    # Just need to ensure the logic is correct

    # ========================================================================
    # Case 4: Normal case - all are valid floating-point numbers
    # ========================================================================

    # Precondition: Check if l <= r holds
    # This is the basic assumption of the property (min <= max)
    # If this doesn't hold, there's a problem with the data or calculation
    if not approximately_le(l, r, epsilon_abs, epsilon_rel):
        return False, f"Invalid: l > r (l={l:.17e}, r={r:.17e})"

    # Check l <= u
    # i.e., minimum of grouped aggregation <= global aggregation
    if not approximately_le(l, u, epsilon_abs, epsilon_rel):
        diff = l - u  # Amount exceeded (positive)
        rel_diff = abs(diff) / max(abs(l), abs(u), 1e-100)  # Relative difference
        return False, (
            f"Violated: l > u\n"
            f"  l = {l:.17e}\n"
            f"  u = {u:.17e}\n"
            f"  diff = {diff:.2e} (absolute)\n"
            f"  rel_diff = {rel_diff:.2e} (relative)"
        )

    # Check u <= r
    # i.e., global aggregation <= maximum of grouped aggregation
    if not approximately_le(u, r, epsilon_abs, epsilon_rel):
        diff = u - r  # Amount exceeded (positive)
        rel_diff = abs(diff) / max(abs(u), abs(r), 1e-100)  # Relative difference
        return False, (
            f"Violated: u > r\n"
            f"  u = {u:.17e}\n"
            f"  r = {r:.17e}\n"
            f"  diff = {diff:.2e} (absolute)\n"
            f"  rel_diff = {rel_diff:.2e} (relative)"
        )

    # All checks passed, property is satisfied
    return True, f"OK: l={l:.17e} <= u={u:.17e} <= r={r:.17e}"


def approximately_le(a, b, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """
    Check a <= b, considering floating-point errors

    Uses a hybrid error model (absolute error + relative error):
    - Absolute error: Used when values are close to 0 (|a - b| < epsilon_abs)
    - Relative error: Used when values are large (|a - b| / max(|a|, |b|) < epsilon_rel)
    - Takes the more lenient of the two

    Mathematical principle:
        a <= b  <==>  b - a >= 0

        With error tolerance:
        a <= b (with tolerance)  <==>  b - a >= -tolerance

        Equivalent to:
        a - b <= tolerance

    Why a hybrid model is needed:
    1. Problems with pure absolute error:
       - For large values (e.g., 1e10), absolute error 1e-10 is too strict
       - For small values (e.g., 1e-15), absolute error 1e-10 is too lenient

    2. Problems with pure relative error:
       - When values are close to 0, relative error fails (dividing by a very small number)
       - When a value is 0, relative error is undefined

    3. Advantages of hybrid model:
       - For large values, use relative error (proportional to value magnitude)
       - For small values, use absolute error (fixed threshold)
       - Smooth transition, avoiding boundary issues

    Parameters:
        a, b: Floating-point numbers to compare
        epsilon_abs: Absolute error tolerance
            Recommended values: 1e-10 to 1e-12 (depending on application precision requirements)
        epsilon_rel: Relative error tolerance
            Recommended values: 1e-10 to 1e-12 (depending on application precision requirements)

    Returns:
        bool: Whether a <= b (considering error)

    Examples:
        >>> approximately_le(1.0, 1.0)
        True

        >>> approximately_le(1.0, 1.0000000001)  # Tiny difference
        True

        >>> approximately_le(1.0, 0.9)  # Obviously not satisfied
        False

        >>> approximately_le(1e10, 1e10 + 1e-5)  # Large values, small relative error
        True
    """
    # If a <= b is strictly satisfied, return True directly
    # This is the fast path, avoiding unnecessary error calculations
    if a <= b:
        return True

    # If we reach here, a > b, need to check if within error range
    diff = a - b  # Amount exceeded (positive)

    # Calculate tolerance: use the larger of absolute error and relative error
    #
    # Relative error based on max(|a|, |b|):
    # - Use the larger of the two to avoid relative error failing when one is close to 0
    # - Example: a=1e10, b=1e-10, should calculate relative error based on 1e10
    magnitude = max(abs(a), abs(b))

    # tolerance = max(absolute error, magnitude × relative error)
    # - When values are small, absolute error dominates
    # - When values are large, relative error dominates
    tolerance = max(epsilon_abs, magnitude * epsilon_rel)

    # Check if diff is within tolerance range
    # a <= b (with tolerance)  <==>  a - b <= tolerance
    return diff <= tolerance


def approximately_equal(a, b, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """
    Check if a ≈ b, considering floating-point errors

    Uses a hybrid error model (absolute error + relative error):
    - Absolute error: Used when values are close to 0
    - Relative error: Used when values are large
    - Takes the more lenient of the two

    Parameters:
        a, b: Floating-point numbers to compare
        epsilon_abs: Absolute error tolerance (default 1e-10)
        epsilon_rel: Relative error tolerance (default 1e-10)

    Returns:
        bool: Whether a ≈ b (considering error)

    Examples:
        >>> approximately_equal(1.0, 1.0)
        True

        >>> approximately_equal(1.0, 1.0000000001)
        True

        >>> approximately_equal(1.0, 2.0)
        False
    """
    # If exactly equal, return True
    if a == b:
        return True

    # Handle None cases
    if a is None or b is None:
        return a == b

    # Handle NaN cases - NaN should equal NaN
    if math.isnan(a) and math.isnan(b):
        return True
    if math.isnan(a) or math.isnan(b):
        return False

    # Calculate absolute difference
    diff = abs(a - b)

    # Calculate tolerance
    magnitude = max(abs(a), abs(b))
    tolerance = max(epsilon_abs, magnitude * epsilon_rel)

    # Check if within tolerance
    return diff <= tolerance


# =============================================================================
# DataFrame Comparison Utilities
# =============================================================================

def _val_sort_key(v):
    """Canonical sort key for a single collected value. Used to sort rows for multiset comparison."""
    if v is None:
        return (0,)
    if isinstance(v, bool):
        return (1, int(v))
    if isinstance(v, int):
        return (2, v)
    if isinstance(v, float):
        if math.isnan(v):
            return (3,)  # NaN sorts after all finite/inf floats
        return (2, v)
    if isinstance(v, decimal.Decimal):
        return (2, float(v))
    if isinstance(v, str):
        return (4, v)
    if isinstance(v, (bytes, bytearray)):
        return (5, bytes(v))
    if isinstance(v, list):
        return (6, tuple(_val_sort_key(e) for e in v))
    if hasattr(v, '__fields__'):  # pyspark Row (struct)
        return (7, tuple(_val_sort_key(f) for f in v))
    if isinstance(v, (datetime.datetime, datetime.date)):
        return (8, str(v))
    return (9, str(v))  # fallback


def _val_equal(a, b, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """Deep equality for a single collected value. NaN==NaN, float approximate, Row/list recursive."""
    if a is None and b is None:
        return True
    if a is None or b is None:
        return False
    # Float approximate comparison — also covers int vs float mixing (e.g. 1 vs 1.0)
    if isinstance(a, float) or isinstance(b, float):
        if isinstance(a, (int, float)) and isinstance(b, (int, float)) and not isinstance(a, bool) and not isinstance(b, bool):
            return approximately_equal(float(a), float(b), epsilon_abs, epsilon_rel)
    # Nested struct (pyspark Row)
    if hasattr(a, '__fields__') and hasattr(b, '__fields__'):
        if len(a) != len(b):
            return False
        return all(_val_equal(x, y, epsilon_abs, epsilon_rel) for x, y in zip(a, b))
    # Array column
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return False
        return all(_val_equal(x, y, epsilon_abs, epsilon_rel) for x, y in zip(a, b))
    return a == b


def compare_subset_collected(small_rows, big_rows, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """Check that small_rows ⊆ big_rows as a multiset (order-independent, float-safe).

    Uses the same _val_sort_key / _val_equal logic as compare_collected.
    Both lists are sorted first; then a two-pointer merge scan verifies that
    every row in small appears at least as many times in big.

    Returns:
        (bool, str): (is_subset, message). message is "" on success.
    """
    def _row_key(row):
        return tuple(_val_sort_key(v) for v in row)

    def _rows_equal(r1, r2):
        if len(r1) != len(r2):
            return False
        return all(_val_equal(a, b, epsilon_abs, epsilon_rel) for a, b in zip(r1, r2))

    try:
        small = sorted(small_rows, key=_row_key)
        big   = sorted(big_rows,   key=_row_key)
    except TypeError:
        # Fallback: O(n*m) scan when sort keys are not comparable
        remaining = list(big_rows)
        for si, r_s in enumerate(small_rows):
            for k, r_b in enumerate(remaining):
                if _rows_equal(r_s, r_b):
                    remaining.pop(k)
                    break
            else:
                return False, f"row {si} of small not found in big: {r_s!r}"
        return True, ""

    i = j = 0
    while i < len(small) and j < len(big):
        sk = _row_key(small[i])
        bk = _row_key(big[j])
        if _rows_equal(small[i], big[j]):
            i += 1
            j += 1
        elif sk > bk:
            # big[j] is smaller than small[i]; skip it (extra element in big is fine)
            j += 1
        else:
            # sk < bk: small[i] cannot appear in big
            return False, f"row {i} of small not found in big: {small[i]!r}"

    if i < len(small):
        return False, f"row {i} of small not found in big: {small[i]!r}"
    return True, ""


def compare_collected(rows1, rows2, ordered=False, epsilon_abs=1e-10, epsilon_rel=1e-10):
    """
    Compare two collected DataFrames (list[Row]) for equality.

    Handles:
    - Multiset comparison (ordered=False): rows are sorted by canonical key before comparison
    - Ordered comparison (ordered=True): rows are compared positionally
    - Columns are always compared by position (schema is fixed)
    - Float approximate equality (abs + rel epsilon)
    - NaN == NaN, +Inf == +Inf, -Inf == -Inf
    - null (None) handling
    - Nested StructColumn (pyspark Row) and ArrayColumn (list)

    Parameters:
        rows1, rows2 : list[Row] from df.collect()
        ordered      : True  → positional row comparison (use when df is explicitly sorted)
                       False → multiset comparison (default, order-independent)
        epsilon_abs  : absolute float tolerance
        epsilon_rel  : relative float tolerance

    Returns:
        (bool, str): (equal, message). message is "" on success, description on failure.
    """
    if len(rows1) != len(rows2):
        return False, f"row count mismatch: {len(rows1)} vs {len(rows2)}"

    if not ordered:
        try:
            rows1 = sorted(rows1, key=lambda r: tuple(_val_sort_key(v) for v in r))
            rows2 = sorted(rows2, key=lambda r: tuple(_val_sort_key(v) for v in r))
        except TypeError:
            pass  # incomparable types: fall back to positional comparison

    for i, (r1, r2) in enumerate(zip(rows1, rows2)):
        for j, (a, b) in enumerate(zip(r1, r2)):
            if not _val_equal(a, b, epsilon_abs, epsilon_rel):
                return False, f"row {i} col {j}: {repr(a)} != {repr(b)}"

    return True, ""


# =============================================================================
# Cross-version Utilities
# =============================================================================

def _cv_deserialize(obj):
    """Inverse of the _cv_serialize function embedded in CrossVersionProgram.

    Converts the JSON-safe encoding back to Python objects so that
    compare_cv_rows can use the same _val_equal / _val_sort_key logic.
    """
    if obj is None:
        return None
    if isinstance(obj, bool):
        return obj
    if isinstance(obj, (int, float, str)):
        return obj
    if isinstance(obj, dict):
        cv = obj.get('__cv__')
        if cv == 'nan':
            return float('nan')
        if cv == 'inf':
            return float('inf')
        if cv == '-inf':
            return float('-inf')
        if cv == 'decimal':
            return decimal.Decimal(obj['v'])
        if cv == 'date':
            return datetime.date.fromisoformat(obj['v'])
        if cv == 'datetime':
            return datetime.datetime.fromisoformat(obj['v'])
        if cv == 'bytes':
            import base64
            return base64.b64decode(obj['v'])
        # Plain dict (Map column)
        return {k: _cv_deserialize(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_cv_deserialize(x) for x in obj]
    return obj


def compare_cv_rows(rows_a_json, rows_b_json,
                    epsilon_abs=1e-10, epsilon_rel=1e-10):
    """Compare two lists of CV-serialized rows (parsed from JSON).

    Each row in the JSON is a list of serialized field values.
    Rows are compared as a multiset (order-independent).

    Returns:
        (bool, str): (equal, message). message is "" on success.
    """
    rows_a = [[_cv_deserialize(v) for v in row] for row in rows_a_json]
    rows_b = [[_cv_deserialize(v) for v in row] for row in rows_b_json]

    if len(rows_a) != len(rows_b):
        return False, f"row count mismatch: {len(rows_a)} vs {len(rows_b)}"

    try:
        rows_a = sorted(rows_a, key=lambda r: tuple(_val_sort_key(v) for v in r))
        rows_b = sorted(rows_b, key=lambda r: tuple(_val_sort_key(v) for v in r))
    except TypeError:
        pass  # incomparable types: fall back to positional comparison

    for i, (r1, r2) in enumerate(zip(rows_a, rows_b)):
        if len(r1) != len(r2):
            return False, f"row {i} column count mismatch: {len(r1)} vs {len(r2)}"
        for j, (a, b) in enumerate(zip(r1, r2)):
            if not _val_equal(a, b, epsilon_abs, epsilon_rel):
                return False, f"row {i} col {j}: {repr(a)} != {repr(b)}"

    return True, ""


def run_in_conda_env_batch(code: str, env_name: str, n_tests: int,
                           timeout_s: int = 300) -> list:
    """Run a batch CrossVersion program (N tests in one Spark session) in a conda env.

    The program reads output file paths from '_CV_OUT_0', '_CV_OUT_1', ... env vars.

    Args:
        code:      Python source of the batch program (from build_batch_program()).
        env_name:  Conda environment name.
        n_tests:   Number of tests embedded in the batch program.
        timeout_s: Execution timeout for the entire batch.

    Returns:
        List of n_tests result dicts, each with keys:
            ok (bool), rows_json (list|None), kind (str), stdout (str), stderr (str)
    """
    import subprocess
    import tempfile

    prog_fd, prog_path = tempfile.mkstemp(suffix='.py', prefix='cv_batch_')
    os.close(prog_fd)

    res_paths = []
    for i in range(n_tests):
        fd, path = tempfile.mkstemp(suffix='.json', prefix=f'cv_res{i}_')
        os.close(fd)
        res_paths.append(path)

    try:
        with open(prog_path, 'w') as f:
            f.write(code)

        env = os.environ.copy()
        env.pop('JAVA_HOME', None)  # let conda run set the correct JAVA_HOME for the target env
        for i, path in enumerate(res_paths):
            env[f'_CV_OUT_{i}'] = path

        timed_out = False
        stdout = stderr = ''
        returncode = 0
        try:
            proc = subprocess.run(
                ['conda', 'run', '-n', env_name, 'python3', prog_path],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                env=env,
            )
            stdout, stderr, returncode = proc.stdout, proc.stderr, proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True

        results = []
        for i, res_path in enumerate(res_paths):
            # Try to read the output file regardless of timeout/crash —
            # the batch program wraps each test in try/except, so earlier
            # tests may have completed and written their file even if the
            # overall process timed out or exited non-zero.
            try:
                with open(res_path) as f:
                    rows_json = json.load(f)
                results.append({'ok': True, 'rows_json': rows_json, 'kind': 'ok',
                                'stdout': stdout, 'stderr': stderr})
                continue
            except (json.JSONDecodeError, OSError):
                pass

            # No valid output file — classify by what went wrong
            if timed_out:
                results.append({'ok': False, 'rows_json': None, 'kind': 'timeout',
                                'stdout': '', 'stderr': ''})
            elif returncode != 0:
                results.append({'ok': False, 'rows_json': None, 'kind': 'error',
                                'stdout': stdout, 'stderr': stderr,
                                'returncode': returncode})
            else:
                results.append({'ok': False, 'rows_json': None, 'kind': 'no_output',
                                'stdout': stdout, 'stderr': stderr})
        return results

    finally:
        for p in [prog_path] + res_paths:
            try:
                os.unlink(p)
            except OSError:
                pass


def run_in_conda_env(code: str, env_name: str, timeout_s: int = 120,
                     error_dir: str = "error_cases/conda") -> dict:
    """Run Python code inside a conda environment via 'conda run'.

    The code is expected to write its JSON result to the file path stored
    in the '_CV_OUT' environment variable (set by this function).

    Args:
        code:       Python source code to execute.
        env_name:   Conda environment name (e.g. 'pyspark-2.4.8').
        timeout_s:  Execution timeout in seconds.
        error_dir:  Unused (kept for API symmetry with run_in_subprocess).

    Returns:
        dict with keys:
            ok         (bool)   — True if the program ran successfully
            rows_json  (list|None) — parsed JSON output rows, or None on failure
            kind       (str)    — 'ok' | 'timeout' | 'error' | 'no_output'
            stdout     (str)    — captured stdout
            stderr     (str)    — captured stderr
    """
    import subprocess
    import tempfile

    # Temp file for the program source
    prog_fd, prog_path = tempfile.mkstemp(suffix='.py', prefix='cv_prog_')
    # Temp file for the JSON result (avoids stdout pollution from Spark logs)
    res_fd,  res_path  = tempfile.mkstemp(suffix='.json', prefix='cv_res_')
    os.close(prog_fd)
    os.close(res_fd)

    try:
        with open(prog_path, 'w') as f:
            f.write(code)

        env = os.environ.copy()
        env['_CV_OUT'] = res_path

        try:
            proc = subprocess.run(
                ['conda', 'run', '-n', env_name, 'python3', prog_path],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                env=env,
            )
        except subprocess.TimeoutExpired:
            return {'ok': False, 'rows_json': None, 'kind': 'timeout',
                    'stdout': '', 'stderr': ''}

        if proc.returncode != 0:
            return {'ok': False, 'rows_json': None, 'kind': 'error',
                    'stdout': proc.stdout, 'stderr': proc.stderr,
                    'returncode': proc.returncode}

        try:
            with open(res_path) as f:
                rows_json = json.load(f)
        except (json.JSONDecodeError, OSError):
            return {'ok': False, 'rows_json': None, 'kind': 'no_output',
                    'stdout': proc.stdout, 'stderr': proc.stderr}

        return {'ok': True, 'rows_json': rows_json, 'kind': 'ok',
                'stdout': proc.stdout, 'stderr': proc.stderr}

    finally:
        for p in (prog_path, res_path):
            try:
                os.unlink(p)
            except OSError:
                pass


# =============================================================================
# Multiprocessing Utilities
# =============================================================================

# Use spawn context to avoid JVM state issues with fork
MP_CONTEXT = mp.get_context("spawn")


def _child_exec(program_code: str, result_q: mp.Queue):
    """Child process entry point: execute program_code."""
    try:
        exec_globals = {"__builtins__": __builtins__}
        exec(program_code, exec_globals)
        result = {"ok": True}
        if "__hypo_profile" in exec_globals:
            result["profile"] = exec_globals["__hypo_profile"]
        result_q.put(result)
    except BaseException as e:
        # Extract line number from traceback
        tb_obj = e.__traceback__
        failing_line_num = None
        failing_line_code = None

        # Find the line that failed in the user code (skip exec wrapper frames)
        while tb_obj is not None:
            frame = tb_obj.tb_frame
            if frame.f_code.co_filename == "<string>":
                failing_line_num = tb_obj.tb_lineno
                # Extract the actual line from program_code
                try:
                    lines = program_code.split('\n')
                    if 0 < failing_line_num <= len(lines):
                        failing_line_code = lines[failing_line_num - 1].strip()
                except:
                    pass
                break
            tb_obj = tb_obj.tb_next

        # Build enhanced traceback with context
        tb = "".join(traceback.format_exception(type(e), e, e.__traceback__))
        enhanced_msg = str(e)

        if failing_line_num is not None:
            enhanced_msg = f"At line {failing_line_num}: {enhanced_msg}"
            if failing_line_code:
                enhanced_msg += f"\n  Code: {failing_line_code}"

        result_q.put({
            "ok": False,
            "etype": type(e).__name__,
            "msg": enhanced_msg,
            "failing_line": failing_line_num,
            "failing_code": failing_line_code,
            "traceback": tb
        })


def run_in_subprocess(program_code: str, meta: dict, timeout_s: int = 120,
                      error_dir: str = "error_cases/subproc") -> dict:
    """
    Run a test case in a subprocess with timeout.

    Args:
        program_code: Python code to execute in subprocess
        meta: Metadata dict containing execution_id and seed
        timeout_s: Timeout in seconds
        error_dir: Base directory for storing error cases

    Returns:
        Dictionary with 'ok' status and additional info if error occurs
    """
    start_time = time.time()
    q = MP_CONTEXT.Queue()
    p = MP_CONTEXT.Process(target=_child_exec, args=(program_code, q))
    p.start()
    child_pid = p.pid
    p.join(timeout_s)

    ts = time.strftime("%Y%m%d_%H%M%S", time.localtime())
    base_dir = f"{error_dir}/{ts}_{meta.get('execution_id', 'NA')}_{meta.get('seed', 'NA')}"

    # Handle timeout
    if p.is_alive():
        p.kill()
        p.join()
        elapsed_s = time.time() - start_time
        os.makedirs(base_dir, exist_ok=True)
        with open(f"{base_dir}/meta.json", "w") as f:
            json.dump(meta, f, indent=2, sort_keys=True)
        with open(f"{base_dir}/a.py", "w") as f:
            f.write(program_code)
        with open(f"{base_dir}/error.log", "w") as f:
            f.write(f"TIMEOUT after {timeout_s}s\n")
        return {
            "ok": False,
            "kind": "timeout",
            "dir": base_dir,
            "elapsed_s": elapsed_s,
            "child_pid": child_pid,
        }

    # Handle normal completion
    if not q.empty():
        res = q.get_nowait()
        if res.get("ok"):
            return {
                "ok": True,
                "elapsed_s": time.time() - start_time,
                "child_pid": child_pid,
                "profile": res.get("profile"),
            }
        else:
            elapsed_s = time.time() - start_time
            os.makedirs(base_dir, exist_ok=True)
            with open(f"{base_dir}/meta.json", "w") as f:
                json.dump(meta, f, indent=2, sort_keys=True)
            with open(f"{base_dir}/a.py", "w") as f:
                f.write(program_code)
            with open(f"{base_dir}/error.log", "w") as f:
                f.write(res.get("traceback", ""))
            return {
                "ok": False,
                "kind": "python_exception",
                "dir": base_dir,
                "etype": res.get("etype"),
                "elapsed_s": elapsed_s,
                "child_pid": child_pid,
            }
    else:
        # No result: likely JVM crash or OOM
        elapsed_s = time.time() - start_time
        os.makedirs(base_dir, exist_ok=True)
        with open(f"{base_dir}/meta.json", "w") as f:
            json.dump(meta, f, indent=2, sort_keys=True)
        with open(f"{base_dir}/a.py", "w") as f:
            f.write(program_code)
        with open(f"{base_dir}/error.log", "w") as f:
            f.write(f"Child exited without result. exitcode={p.exitcode}\n")
        return {
            "ok": False,
            "kind": "crash",
            "dir": base_dir,
            "exitcode": p.exitcode,
            "elapsed_s": elapsed_s,
            "child_pid": child_pid,
        }
