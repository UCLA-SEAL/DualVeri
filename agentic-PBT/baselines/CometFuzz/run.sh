#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ ! -s jars/comet-fuzz.jar ]]; then
    bash build_comet_fuzz_docker.sh
fi
# Spark 3.5 generates the query corpus. Spark 4.1.1 measures code coverage.
bash gen_comet_no_run.sh
conda run --no-capture-output -n pyspark-4.1.1 python run_comet_coverage.py
