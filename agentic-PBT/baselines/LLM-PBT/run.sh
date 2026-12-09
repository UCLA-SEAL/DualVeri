#!/usr/bin/env bash
# LLM-PBT baseline — direct LLM generation of PBT tests (no framework skeleton).
#
# Generates 100 property-based tests via the LLM (plan mode, with a rolling
# per-baseline history injected into every prompt to avoid duplicates), then
# executes each test. This is the "LLM-PBT" baseline of RQ4.
#
# Prerequisites:
#   conda activate pyspark-4.1.1
#   export OPENAI_API_KEY=...
#
# Output: ./results/b1_plan_55_medium_dedup/
set -euo pipefail
cd "$(dirname "$0")"

python run_dedup.py --baseline B1 --trials 100
