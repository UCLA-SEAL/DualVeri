# Reproduce DualVeri

## Docker

The `linux/amd64` image includes Spark 4.1.1, Java 17, Lean and Mathlib, the Lean MCP server, JaCoCo, and CometFuzz with Spark 3.5.8. Allocate 4 CPU cores, 8 GiB RAM, and 25 GiB free disk. On an ARM host, use Docker's `linux/amd64` emulation. [Reviewer download](https://github.com/UCLA-SEAL/DualVeri/releases/tag/icse2027-ae)

```bash
docker load -i dualveri-ae-amd64.tar.zst
mkdir -p ae-output
docker run --rm --network none --hostname localhost -v "$PWD/ae-output:/opt/dualveri/artifacts" dualveri:ae
docker run --rm --network none --hostname localhost -v "$PWD/ae-output:/opt/dualveri/artifacts" \
  dualveri:ae python ae/check.py coverage
```

If the release lists `.part-*` files, download all parts into one directory and use `cat dualveri-ae-amd64.tar.zst.part-* | docker load` in place of the first command.

The first run checks four Spark families, the Lean model, one submitted proof, the MCP connection, and the result tables. The second collects sample coverage for all six configurations and generates both plots. Its test corpus is sized for a smoke test. Outputs appear in `ae-output/ae-*/`.

Open `docker run --rm -it dualveri:ae bash` for the commands below. For synthesis, export `OPENAI_API_KEY` on the host and add `-e OPENAI_API_KEY` to `docker run`. Synthesis uses GPT-5.5 with medium reasoning and requires network access.

| Step | `OPENAI_API_KEY` |
| --- | --- |
| Replay the 400 Template PBTs in Spark | No |
| Build Lean, check catalogs, and recheck the 250 proofs | No |
| Preview a Lean prompt or check the Lean MCP connection | No |
| Summarize RQ1–RQ3, RQ5, and the RQ4 property categories from the CSVs | No |
| JaCoCo replay and plotting with existing test inputs | No |
| Generate CometFuzz workloads and collect their coverage | No |
| Discover new property cards | Yes |
| Synthesize PBTs for Template, NoTemp, or GenOnly | Yes |
| Synthesize proofs for Template or NoTemp | Yes |
| Generate new LLM-PBT baseline tests | Yes |

Build the image locally with `bash ae/build-image.sh`. Building downloads packages, compiles CometFuzz if its pinned JAR is absent, and builds the Lean model. A directory with a prebuilt `comet-fuzz.jar` can be passed to the script.

## Native setup

Run from the repository root after installing Conda and [Elan](https://github.com/leanprover/elan).

```bash
bash setup_envs.sh
conda activate pyspark-4.1.1
(cd lean-proof/LeanDBProof && lake exe cache get)
```

## Spark PBT

Run the 400 Template tests with 20 attempts each. `PS1`, `PS2`, `PS3` and `PS5` are HOE, UDF, AggDecomp and Subsump.

```bash
export SPARK_LOCAL_IP=127.0.0.1
export PYSPARK_SUBMIT_ARGS='--master local[2] pyspark-shell'
pbt=agentic-PBT/eval/skeleton-ablation
python "$pbt/run_pbt.py" --cond c1 --cards $(seq 1 100) --workers 2 \
  --results artifacts/template-replay.jsonl
```

The review CSV records execution and faithfulness outcomes. In RQ5, `Passing` means the original 20 attempts for a faithful test found no validated counterexample.

Propose a new card with `python property-card-generation/run.py --ps ps1 --rounds 1`. Generate and run all three configurations on the released cards as follows.

```bash
python "$pbt/gen_samples.py" --cond c1 c2 c3 --cards $(seq 1 100) --out artifacts/pbt
python "$pbt/run_pbt.py" --cond c1 c2 c3 --cards $(seq 1 100) --workers 2 \
  --samples artifacts/pbt --results artifacts/pbt-replay.jsonl
```

## Lean proofs

Build the model and check the four proof catalogs.

```bash
(
  cd lean-proof/LeanDBProof
  lake build
  for scope in ../proof_pipeline/candidate_generation/*/catalog/ScopeCheck.lean; do
    lake env lean "$scope"
  done
)
```

Recheck the submitted proof for PS1/85 with the built model.

```bash
(cd lean-proof/LeanDBProof && lake env lean -DmaxHeartbeats=1000000 \
  ../proofs/hoe/template_bundle/size_negative_filter_except_original_is_zero.lean)
```

The proof models the input as a list. The [Spark test](agentic-PBT/eval/skeleton-ablation/samples/c1_ps1_p85.py) can also exercise a `NULL` array, where the expression returns `NULL`.

To recheck all 250 files, run from `lean-proof/LeanDBProof`.

```bash
find ../proofs -name '*.lean' -print0 | xargs -0 -n 1 lake env lean -DmaxHeartbeats=1000000
```

Preview the prompt and check the Lean MCP connection without model calls.

```bash
(
  cd lean-proof
  python -m proof_pipeline.proof_agent.hoe.preview_prompts --mode all
  python -m proof_pipeline.proof_agent.lean_mcp_agent --dry-run
)
```

Synthesize proofs in both configurations. Add `--max-trials 1` to try one case per batch.

```bash
(
  cd lean-proof
  for family in hoe udf aggdecomp subsump; do
    turns=24
    if [[ "$family" == aggdecomp ]]; then turns=32; fi
    for mode in template_bundle baseline; do
      python -m "proof_pipeline.proof_agent.$family.$mode" --all --max-turns "$turns"
    done
  done
)
```

`proof_source` in [proof-review.csv](results/proof-review.csv) points to each compiling proof. Each AggDecomp configuration had 89 attempts for 88 task IDs. The table counts distinct compiling tasks and averages cost across all attempts.

## Coverage (RQ4)

Generate fresh tests and collect coverage with JaCoCo. `property-card-generation` and `LLM-PBT/run.sh` call OpenAI. Later replay and plotting use their outputs. For a native run, first run `bash setup_envs.sh --comet` and `bash pbt-core/spark-jacoco/get-jacoco-jars.sh`. A native CometFuzz build requires Docker.

```bash
coverage=agentic-PBT/eval/coverage
baseline=agentic-PBT/baselines/LLM-PBT/results/b1_plan_55_medium_dedup

for ps in PS1 PS2 PS3 PS5; do
  python property-card-generation/run.py --ps "${ps,,}" --rounds 100 --n-tests 20
  python "$coverage/collect_pbt_coverage.py" --ps "$ps" --rounds 1 100 --n-tests 5
  python "$coverage/compute.py" --ps "$ps" --n-tests 5
done
bash agentic-PBT/baselines/LLM-PBT/run.sh
python "$coverage/replay_baseline_coverage.py" --results-dir "$baseline"
bash agentic-PBT/baselines/CometFuzz/run.sh
python "$coverage/plot_paper.py"
python "$coverage/plot_api_coverage_line.py" --baseline-dir "$baseline"
```

## Final review tables

Run `python results/tables.py` to summarize the submitted results from the CSVs.
