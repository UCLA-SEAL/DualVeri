#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if ! command -v conda >/dev/null; then
    echo 'Install Conda and add it to PATH first.' >&2
    exit 1
fi
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --comet ) ]]; then
    echo 'Usage: bash setup_envs.sh [--comet]' >&2
    exit 2
fi

ensure_env() {
    local name="$1" version="$2"
    if ! conda env list | awk -v name="$name" '$1 == name { found = 1 } END { exit !found }'; then
        conda create -y -n "$name" --override-channels -c conda-forge \
            --no-default-packages "python=$version" openjdk=17 pip
    fi
}

ensure_env pyspark-4.1.1 3.12
conda run -n pyspark-4.1.1 python -m pip install -r "$root/requirements.txt"
if [[ ${1:-} == --comet ]]; then
    ensure_env pyspark-3.5.8 3.11
    conda run -n pyspark-3.5.8 python -m pip install pyspark==3.5.8
fi
