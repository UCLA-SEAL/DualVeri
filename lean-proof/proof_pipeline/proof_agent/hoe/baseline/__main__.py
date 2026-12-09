"""HOE baseline MCP arm — agent gets only the (LHS, RHS) PySpark pair
and must discover the LeanDBProof project surface (Basic / Lemma) from
scratch, including how to render nullable-array lambdas as sub-Exprs.
Corollary/* and PropertySkeleton/* and the demo Examples module are
hidden by `baseline_scope()`.

Run from repo root:

    python -m proof_pipeline.proof_agent.hoe.baseline --all
    python -m proof_pipeline.proof_agent.hoe.baseline \\
        --pair size_reverse --step

All argparse flags, the per-trial loop, and batch-summary writing live
in `proof_pipeline.proof_agent._shared.runner.run_mode_cli`; this file only
picks the mode label + scope + MP module.
"""

from __future__ import annotations

import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.runner import run_mode_cli
from proof_pipeline.proof_agent._shared.scopes import baseline_scope
from proof_pipeline.proof_agent.hoe import _shared as mp_module

if __name__ == "__main__":
    sys.exit(
        run_mode_cli(
            mp_module=mp_module,
            mode="baseline",
            scope=baseline_scope(),
            runner_dir=Path(__file__).resolve().parent,
        )
    )
