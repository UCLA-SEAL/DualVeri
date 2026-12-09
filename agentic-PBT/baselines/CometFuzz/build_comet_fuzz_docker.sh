#!/usr/bin/env bash
# Build comet-spark + comet-fuzz JARs inside Docker, then extract to ./jars/.
#
# Usage:
#   bash build_comet_fuzz_docker.sh
#
# Output: jars/comet-spark.jar  jars/comet-fuzz.jar

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
COMET_DIR="${SCRIPT_DIR}/datafusion-comet"
JARS_DIR="${SCRIPT_DIR}/jars"
LOG_FILE="${SCRIPT_DIR}/docker-build.log"
COMET_REV=9b773f344efed6bb9d6456046c0f2232010b008b

if [[ ! -d "${COMET_DIR}/.git" ]]; then
    git init -q "${COMET_DIR}"
fi
if [[ "$(git -C "${COMET_DIR}" rev-parse HEAD 2>/dev/null || true)" != "${COMET_REV}" ]]; then
    git -C "${COMET_DIR}" fetch --depth 1 https://github.com/apache/datafusion-comet.git "${COMET_REV}"
    git -C "${COMET_DIR}" switch --detach FETCH_HEAD
fi

mkdir -p "${JARS_DIR}"

echo "=== Step 1: docker build ===" | tee "${LOG_FILE}"
docker build \
    --ulimit nofile=65536:65536 \
    -t comet-fuzz-builder \
    -f "${SCRIPT_DIR}/Dockerfile.build-fuzz" \
    "${COMET_DIR}" \
    2>&1 | tee -a "${LOG_FILE}"

echo "" | tee -a "${LOG_FILE}"
echo "=== Step 2: extract JARs to ${JARS_DIR} ===" | tee -a "${LOG_FILE}"
docker run --rm \
    -v "${JARS_DIR}":/output \
    comet-fuzz-builder \
    2>&1 | tee -a "${LOG_FILE}"

echo "" | tee -a "${LOG_FILE}"
echo "=== Done ===" | tee -a "${LOG_FILE}"
ls -lh "${JARS_DIR}/" | tee -a "${LOG_FILE}"
