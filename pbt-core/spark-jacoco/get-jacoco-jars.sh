#!/usr/bin/env bash
set -euo pipefail

LIB="$(cd "$(dirname "$0")" && pwd)/lib"
mkdir -p "$LIB"
curl -fLsS --retry 3 https://repo.maven.apache.org/maven2/org/jacoco/org.jacoco.agent/0.8.11/org.jacoco.agent-0.8.11-runtime.jar \
     -o "$LIB/jacocoagent.jar"
curl -fLsS --retry 3 https://repo.maven.apache.org/maven2/org/jacoco/org.jacoco.cli/0.8.11/org.jacoco.cli-0.8.11-nodeps.jar \
     -o "$LIB/jacococli.jar"
echo "Done: $LIB"

