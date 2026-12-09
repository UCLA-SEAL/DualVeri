"""AggDecomp baseline MCP arm — agent gets only the final claim and must
discover the LeanDBProof project surface (Basic / Lemma) from scratch.
Corollary/* and PropertySkeleton/* and the demo Examples module are
hidden by `baseline_scope()`.

Run from repo root:

    python -m proof_pipeline.proof_agent.aggdecomp.baseline --all
    python -m proof_pipeline.proof_agent.aggdecomp.baseline \\
        --triplet sum,sum,eq --step

All argparse flags, the per-trial loop, and batch-summary writing live
in `proof_pipeline.proof_agent._shared.runner.run_mode_cli`; this file only
picks the mode label + scope + MP module.
"""

from __future__ import annotations

import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.runner import run_mode_cli
from proof_pipeline.proof_agent._shared.scopes import baseline_scope
from proof_pipeline.proof_agent.aggdecomp import _shared as mp_module

if __name__ == "__main__":
    sys.exit(
        run_mode_cli(
            mp_module=mp_module,
            mode="baseline",
            scope=baseline_scope(),
            runner_dir=Path(__file__).resolve().parent,
        )
    )
