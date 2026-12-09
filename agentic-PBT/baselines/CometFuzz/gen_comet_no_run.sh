#!/usr/bin/env bash
# Generate Comet Fuzz parquet data + SQL queries using the extracted JAR.
#
# Usage:
#   bash gen_comet_no_run.sh [NUM_FILES] [NUM_ROWS] [NUM_QUERIES] [SEED]
#
# Defaults: NUM_FILES=3, NUM_ROWS=1000, NUM_QUERIES=20000, SEED=42
#
# NOTE: jar is compiled against Spark 3.5 / Scala 2.12 — must use pyspark-3.5.8.
#
# Output (in ./comet_data/):
#   test0.parquet ... test{N-1}.parquet  — input tables
#   queries.sql                          — generated SQL queries

set -euo pipefail

NUM_FILES=${1:-3}
NUM_ROWS=${2:-1000}
NUM_QUERIES=${3:-20000}
SEED=${4:-42}

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
FUZZ_JAR="${SCRIPT_DIR}/jars/comet-fuzz.jar"
OUT_DIR="${COMET_DATA_DIR:-${SCRIPT_DIR}/comet_data}"

if [ ! -f "${FUZZ_JAR}" ]; then
    echo "ERROR: ${FUZZ_JAR} not found. Build it first with build_comet_fuzz_docker.sh"
    exit 1
fi

mkdir -p "${OUT_DIR}"
cd "${OUT_DIR}"

echo "=== Comet Fuzz generation ==="
echo "  NUM_FILES=$NUM_FILES  NUM_ROWS=$NUM_ROWS  NUM_QUERIES=$NUM_QUERIES  SEED=$SEED"
echo "  Output: ${OUT_DIR}"
echo ""

echo "[1/2] Generating parquet data..."
conda run -n pyspark-3.5.8 spark-submit \
    --master 'local[2]' \
    --conf spark.ui.enabled=false \
    --conf spark.sql.shuffle.partitions=2 \
    --class org.apache.comet.fuzz.Main \
    "${FUZZ_JAR}" data \
    --num-files "${NUM_FILES}" \
    --num-rows "${NUM_ROWS}" \
    --random-seed "${SEED}" \
    --generate-arrays \
    --generate-structs
echo "[1/2] Done."

echo "[2/2] Generating SQL queries..."
conda run -n pyspark-3.5.8 spark-submit \
    --master 'local[2]' \
    --conf spark.ui.enabled=false \
    --conf spark.sql.shuffle.partitions=2 \
    --class org.apache.comet.fuzz.Main \
    "${FUZZ_JAR}" queries \
    --num-files "${NUM_FILES}" \
    --num-queries "${NUM_QUERIES}" \
    --random-seed "${SEED}"
echo "[2/2] Done."

echo ""
echo "=== Summary ==="
for f in test*.parquet; do
    echo "  $f ($(ls "$f"/*.parquet 2>/dev/null | wc -l) parts)"
done
echo "  queries.sql: $(wc -l < queries.sql) lines"
echo ""
echo "Next: python run_comet_coverage.py --queries-file comet_data/queries.sql --data-dir comet_data"
