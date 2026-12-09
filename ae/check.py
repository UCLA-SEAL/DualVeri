"""Run small, API-free checks of the DualVeri artifact."""

import argparse
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PBT = ROOT / "agentic-PBT/eval/skeleton-ablation"
COVERAGE = ROOT / "agentic-PBT/eval/coverage"
COMET = ROOT / "agentic-PBT/baselines/CometFuzz"
LEAN = ROOT / "lean-proof"
FAMILIES = ("1", "2", "3", "5")


def run(*args, cwd=ROOT, env=None, stdout=None):
    subprocess.run(args, cwd=cwd, env=env, stdout=stdout, check=True)


def python(script, *args):
    run(sys.executable, script, *args)


def check_core(out):
    spark = out / "spark.jsonl"
    python(PBT / "run_pbt.py", "--cards", "1", "--n-exec", "1", "--workers", "1",
           "--results", spark)
    runs = [json.loads(line) for line in spark.read_text().splitlines()]
    if len(runs) != 4 or any(r.get("summary") != {"ok": 1} for r in runs):
        raise SystemExit(f"Spark smoke test failed. See {spark}")

    model = LEAN / "LeanDBProof"
    run("lake", "build", cwd=model)
    proof = LEAN / "proofs/hoe/template_bundle/size_negative_filter_except_original_is_zero.lean"
    run("lake", "env", "lean", "-DmaxHeartbeats=1000000", proof, cwd=model)
    run(sys.executable, "-m", "proof_pipeline.proof_agent.lean_mcp_agent", "--dry-run",
        "--output", out / "mcp", cwd=LEAN)

    with (out / "tables.md").open("w") as output:
        run(sys.executable, ROOT / "results/tables.py", stdout=output)
    print(f"Spark, Lean, MCP, and result tables passed. Outputs in {out}", flush=True)


def check_coverage(out):
    sys.path[:0] = [str(PBT), str(COVERAGE)]
    import collect_pbt_coverage
    import run_pbt
    from error.Error import GenerationError

    discovery = out / "discovery"
    summaries = out / "summaries"
    random.seed(0)
    for ps in FAMILIES:
        family = f"PS{ps}"
        sample = PBT / "samples" / f"c1_ps{ps}_p01.py"
        cls = run_pbt.load_c1_class(sample, ps)
        for _ in range(200):
            try:
                script = run_pbt.get_script_c1(ps, cls)
            except GenerationError:
                continue
            break
        else:
            raise SystemExit(f"Unable to generate the {family} coverage test")
        batch = discovery / family / "generated/round_001/batch_test.py"
        batch.parent.mkdir(parents=True)
        batch.write_text("# ── test_0 ──\n" + script + "\n")
        directory = summaries / family
        dumps = directory / "dumps"
        result = collect_pbt_coverage.run_round(1, batch, dumps, port=6310, n_tests=1,
                                                timeout_round=120, timeout_dump=15)
        if result["status"] != "ok" or not (dumps / "round_001_test_00.exec").stat().st_size:
            raise SystemExit(f"{family} coverage smoke test failed")
        python(COVERAGE / "compute.py", "--dumps-dir", dumps, "--n-tests", "1",
               "--out", directory / "coverage_results.json")

    baseline = out / "llm-pbt"
    trial = baseline / "trial_000/code.py"
    trial.parent.mkdir(parents=True)
    shutil.copyfile(ROOT / "ae/llm_pbt_example.py", trial)
    python(COVERAGE / "replay_baseline_coverage.py", "--results-dir", baseline,
           "--n-runs", "1", "--timeout", "120")
    (summaries / "LLM-PBT").mkdir(parents=True)
    shutil.copyfile(baseline / "coverage/coverage_results.json",
                    summaries / "LLM-PBT/coverage_results.json")

    data = out / "comet-data"
    run("bash", COMET / "gen_comet_no_run.sh", "3", "20", "4", "42",
        env={**os.environ, "COMET_DATA_DIR": str(data)})
    python(COMET / "run_comet_coverage.py", "--data-dir", data,
           "--queries-file", data / "queries.sql", "--n-queries", "2",
           "--out-dir", summaries / "CometFuzz")
    for family in (*(f"PS{ps}" for ps in FAMILIES), "LLM-PBT", "CometFuzz"):
        report = json.loads((summaries / family / "coverage_results.json").read_text())
        if not report["timeline"][-1]["cum_probe_covered"]:
            raise SystemExit(f"No JaCoCo probes collected for {family}")
    python(COVERAGE / "plot_paper.py", "--results-dir", summaries,
           "--out", out / "coverage_paper.png")
    python(COVERAGE / "plot_api_coverage_line.py", "--generated-root", discovery,
           "--baseline-dir", baseline, "--out", out / "api_coverage_line.png")
    print(f"Coverage and both figures passed. Outputs in {out}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", nargs="?", choices=("core", "coverage", "all"), default="core")
    parser.add_argument("--output", type=Path, default=ROOT / "artifacts")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="ae-", dir=args.output.resolve()))
    out.chmod(0o755)
    print(f"Writing AE outputs to {out}", flush=True)
    if args.check in ("core", "all"):
        check_core(out)
    if args.check in ("coverage", "all"):
        check_coverage(out)


if __name__ == "__main__":
    main()
