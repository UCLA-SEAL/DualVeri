"""Run generated Spark property tests and record one JSONL row per sample."""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import traceback
from concurrent.futures import ThreadPoolExecutor, as_completed

# ── Paths ─────────────────────────────────────────────────────────────────────

SAMPLES   = pathlib.Path(__file__).parent / "samples"
RESULTS   = pathlib.Path(__file__).parent / "results.jsonl"
PBTCORE  = str(pathlib.Path(__file__).resolve().parents[3] / "pbt-core")
PYTHON    = os.environ.get("PYSPARK_PYTHON", sys.executable)
TIMEOUT   = 120  # seconds per subprocess

sys.path.insert(0, PBTCORE)
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent.parent.parent))  # repo root

SCRIPT_PREFIX = f"import sys\nsys.path.insert(0, {PBTCORE!r})\n"

_SUBPROCESS_ENV = {
    **os.environ,
    "PYSPARK_PYTHON":       PYTHON,
    "PYSPARK_DRIVER_PYTHON": PYTHON,
    "SPARK_LOCAL_IP": os.environ.get("SPARK_LOCAL_IP", "127.0.0.1"),
}

# ── PS → framework mapping (for C1) ───────────────────────────────────────────

_C1_FRAMEWORKS = {
    "1": ("pbt.Spark.HOERewrite.HOERewriteProgramV2", "HOERewriteProgramV2", "pair_class"),
    "2": ("pbt.Spark.UDFRewrite.UDFRewriteProgram",  "UDFRewriteProgram",   "expr_class"),
    "3": ("pbt.Spark.AggDecomp.AggDecompProgram",    "AggDecompProgram",    "prop_class"),
    "5": ("pbt.Spark.OpRel.BagRelProgram",           "BagRelProgram",       "op_spec"),
}

_C1_BASE_CLASSES = {
    "1": ("pbt.Spark.HOERewrite.HOEPair",           "HOEPair"),
    "2": ("pbt.Spark.UDFRewrite.PairedExpr",        "PairedExpr"),
    "3": ("pbt.Spark.AggDecomp.AggDecompProgram",   "AggProperty"),
    "5": ("pbt.Spark.OpRel.OpSpec",                 "OperatorSpec"),
}


def _import(module_path: str, class_name: str):
    import importlib
    mod = importlib.import_module(module_path)
    return getattr(mod, class_name)


def load_c1_class(path: pathlib.Path, ps: str):
    """Exec a C1 sample file, return the newly defined subclass of the PS base class."""
    import importlib
    base_mod_path, base_name = _C1_BASE_CLASSES[ps]
    mod = importlib.import_module(base_mod_path)
    Base = getattr(mod, base_name)
    src = path.read_text()
    # Inject all module-level names (ARR, ColumnRef, etc.) so bare subclass can exec
    ns = {k: v for k, v in vars(mod).items() if not k.startswith("__")}
    ns.update(__file__=str(path.resolve()), __name__="__pbt_sample__")
    # Snapshot pre-existing subclasses so we can identify the newly defined one
    pre_existing = {v for v in ns.values()
                    if isinstance(v, type) and v is not Base and issubclass(v, Base)}
    exec(compile(src, str(path), "exec"), ns)
    for v in ns.values():
        if isinstance(v, type) and v is not Base and issubclass(v, Base) and v not in pre_existing:
            return v
    raise ValueError(f"No new subclass of {base_name} found in {path}")


def get_script_c1(ps: str, cls) -> str:
    """Call the PS-specific framework to get a test script string."""
    fw_mod, fw_name, kwarg = _C1_FRAMEWORKS[ps]
    Framework = _import(fw_mod, fw_name)
    prog = Framework()
    if kwarg == "op_spec":
        # BagRelProgram: pass an instance, not a class
        return prog.get_test(op_spec=cls())
    else:
        return prog.get_test(**{kwarg: cls})


def load_c2c3_impl(path: pathlib.Path):
    ns = {"__file__": str(path.resolve()), "__name__": "__pbt_sample__"}
    exec(compile(path.read_text(), str(path), "exec"), ns)
    if "Impl" not in ns:
        raise ValueError(f"No Impl class in {path}")
    return ns["Impl"]


# ── Script execution ───────────────────────────────────────────────────────────

def run_script(script: str) -> dict:
    """Write script to temp file, run as subprocess. Returns result dict."""
    full = SCRIPT_PREFIX + script
    with tempfile.NamedTemporaryFile(suffix=".py", mode="w", delete=False) as f:
        f.write(full)
        tmp = f.name
    t0 = time.time()
    try:
        r = subprocess.run(
            [PYTHON, tmp],
            capture_output=True, text=True,
            timeout=TIMEOUT, env=_SUBPROCESS_ENV,
        )
        elapsed = round(time.time() - t0, 2)
        if r.returncode == 0:
            return {"status": "ok", "elapsed_s": elapsed}
        stderr = r.stderr.strip()
        lines = stderr.splitlines()
        last = "\n".join(lines[-5:])
        if lines and lines[-1].split(":", 1)[0] == "AssertionError":
            return {"status": "assertion_error", "elapsed_s": elapsed, "detail": last}
        return {"status": "runtime_error", "elapsed_s": elapsed, "detail": last}
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "elapsed_s": TIMEOUT}
    finally:
        try:
            os.unlink(tmp)
        except OSError:
            pass


# ── Single execution task (runs in thread pool) ────────────────────────────────

def exec_one(cond: str, ps: str, cls_or_impl, idx: int) -> dict:
    """Generate one script and run it. Returns per-execution result dict."""
    from error.Error import GenerationError

    result = {"idx": idx}
    if cond == "c2":
        result["seed"] = idx

    gen_retries = 0
    for attempt in range(200):
        try:
            if cond == "c1":
                script = get_script_c1(ps, cls_or_impl)
            elif cond == "c2":
                script = cls_or_impl().get_program(seed=idx)
            else:  # c3
                script = cls_or_impl().get_program()
            break
        except GenerationError:
            gen_retries += 1
            continue
        except Exception:
            tb = "\n".join(traceback.format_exc().splitlines()[-5:])
            result.update({"status": "get_program_error", "detail": tb,
                           "gen_retries": gen_retries})
            return result
    else:
        result.update({"status": "generation_error",
                        "detail": "exhausted retries", "gen_retries": gen_retries})
        return result

    run_result = run_script(script)
    result.update(run_result)
    result["gen_retries"] = gen_retries
    return result


# ── Run 20 executions for one sample ──────────────────────────────────────────

def run_sample(cond: str, ps: str, card: int, n_exec: int, workers: int,
               samples: pathlib.Path = SAMPLES) -> dict:
    path = samples / f"{cond}_ps{ps}_p{card:02d}.py"
    if not path.exists():
        return {"status": "no_file"}

    try:
        if cond == "c1":
            cls_or_impl = load_c1_class(path, ps)
        else:
            cls_or_impl = load_c2c3_impl(path)
    except Exception as e:
        return {"status": "load_error", "detail": str(e)}

    executions = [None] * n_exec
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {
            pool.submit(exec_one, cond, ps, cls_or_impl, i): i
            for i in range(n_exec)
        }
        for fut in as_completed(futures):
            i = futures[fut]
            try:
                executions[i] = fut.result()
            except Exception as e:
                executions[i] = {"idx": i, "status": "thread_error", "detail": str(e)}

    counts = {}
    for r in executions:
        s = r.get("status", "unknown")
        counts[s] = counts.get(s, 0) + 1

    return {"executions": executions, "summary": counts}


# ── Main ───────────────────────────────────────────────────────────────────────

def completed_samples(results: pathlib.Path) -> set[tuple[str, str, int]]:
    if not results.exists():
        return set()
    done = set()
    with results.open() as f:
        for line in f:
            record = json.loads(line)
            if record.get("status") != "no_file":
                done.add((record["ps"], record["cond"], record["card"]))
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ps",      nargs="+", choices=_C1_FRAMEWORKS, default=list(_C1_FRAMEWORKS))
    parser.add_argument("--cond",    nargs="+", choices=["c1", "c2", "c3"], default=["c1"])
    parser.add_argument("--cards",   nargs="+", type=int, default=list(range(1, 11)))
    parser.add_argument("--n-exec",  type=int,  default=20)
    parser.add_argument("--workers", type=int,  default=6)
    parser.add_argument("--samples", type=pathlib.Path, default=SAMPLES)
    parser.add_argument("--results", type=pathlib.Path, default=RESULTS)
    args = parser.parse_args()
    if args.n_exec < 1 or args.workers < 1 or any(not 1 <= c <= 100 for c in args.cards):
        parser.error("positive execution and worker counts and card numbers 1–100 are required")
    args.results.parent.mkdir(parents=True, exist_ok=True)
    completed = completed_samples(args.results)

    total = len(args.ps) * len(args.cond) * len(args.cards)
    done_count = 0
    print(f"Running {total} samples with {args.workers} workers ({args.n_exec} per sample)")

    for card in args.cards:
        for ps in args.ps:
            for cond in args.cond:
                done_count += 1
                label = f"PS{ps}/{cond.upper()}/card{card:02d}"

                key = (ps, cond, card)
                if key in completed:
                    print(f"[{done_count}/{total}] {label} — skip (already in {args.results})")
                    continue

                print(f"[{done_count}/{total}] {label} ...", end=" ", flush=True)
                t0 = time.time()
                result = run_sample(cond, ps, card, args.n_exec, args.workers, args.samples)
                elapsed = round(time.time() - t0, 1)

                record = {"ps": ps, "cond": cond, "card": card,
                          "elapsed_s": elapsed, **result}
                with args.results.open("a") as f:
                    f.write(json.dumps(record) + "\n")
                if result.get("status") != "no_file":
                    completed.add(key)

                summary = result.get("summary", {})
                print(f"done in {elapsed}s — {summary or result.get('status')}")


if __name__ == "__main__":
    main()
