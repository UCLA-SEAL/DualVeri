#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

comet=${1:-agentic-PBT/baselines/CometFuzz/jars}
if [[ $# -eq 0 && ! -s "$comet/comet-fuzz.jar" ]]; then
    bash agentic-PBT/baselines/CometFuzz/build_comet_fuzz_docker.sh
fi
[[ -s "$comet/comet-fuzz.jar" ]]
docker build --platform linux/amd64 --build-context "comet=$comet" --tag dualveri:ae .
