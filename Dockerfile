# syntax=docker/dockerfile:1
FROM condaforge/miniforge3:26.9.4-2 AS environment
WORKDIR /opt/dualveri
COPY requirements.txt setup_envs.sh ./
RUN PIP_NO_CACHE_DIR=1 bash setup_envs.sh --comet && conda clean -afy
RUN conda install -y -n base curl git zstd && conda clean -afy

ENV PATH=/opt/lean/bin:/opt/conda/envs/pyspark-4.1.1/bin:/root/.local/bin:$PATH \
    JAVA_HOME=/opt/conda/envs/pyspark-4.1.1/lib/jvm \
    SPARK_LOCAL_IP=127.0.0.1 \
    PYSPARK_SUBMIT_ARGS="--master local[2] pyspark-shell" \
    UV_CACHE_DIR=/opt/uv-cache \
    UV_PYTHON=/opt/conda/envs/pyspark-4.1.1/bin/python
RUN uvx --from lean-lsp-mcp==0.33.0 lean-lsp-mcp --help >/dev/null

FROM environment AS proof-environment
COPY lean-proof/LeanDBProof/lean-toolchain /tmp/lean-toolchain
RUN set -eux; \
    version=$(cut -d: -f2 /tmp/lean-toolchain); \
    package="lean-${version#v}-linux.tar.zst"; \
    mkdir -p /opt/lean; \
    curl -fL --retry 3 "https://github.com/leanprover/lean4/releases/download/$version/$package" -o /tmp/lean.tar.zst; \
    tar --zstd --strip-components=1 -xf /tmp/lean.tar.zst -C /opt/lean; \
    unlink /tmp/lean.tar.zst
COPY lean-proof/LeanDBProof/ lean-proof/LeanDBProof/
COPY ae/fetch-lean-packages.py /tmp/fetch-lean-packages.py
RUN --mount=type=cache,target=/root/.cache/mathlib \
    cd lean-proof/LeanDBProof && python /tmp/fetch-lean-packages.py && lake exe cache get && lake build

FROM proof-environment AS artifact
RUN conda install -y -n base ripgrep && conda clean -afy \
    && cp /opt/conda/share/zoneinfo/Etc/UTC /etc/localtime
COPY . .
COPY --from=comet comet-fuzz.jar agentic-PBT/baselines/CometFuzz/jars/comet-fuzz.jar
RUN bash pbt-core/spark-jacoco/get-jacoco-jars.sh
ENV UV_OFFLINE=1 SPARK_LOCAL_HOSTNAME=localhost
CMD ["python", "ae/check.py"]
