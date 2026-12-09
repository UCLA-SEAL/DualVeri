"""Subsump guide MCP arm — agent gets a 2-step structural hint (op-local
bag law via a `List.Perm` / `List.Subperm` / image lemma -> lift to
pipeline) but no project meta-theorem name. File scope is the same as
`baseline` — `Corollary/*`, `PropertySkeleton/*`, and the demo
`Examples` module are hidden. The agent must still discover the project
surface on its own, just with the proof shape indicated.

Run from repo root:

    python -m proof_pipeline.proof_agent.subsump.guide --all
    python -m proof_pipeline.proof_agent.subsump.guide \\
        --pair fillna,bag_eq_per_row_map --step

All argparse flags, the per-trial loop, and batch-summary writing live
in `proof_pipeline.proof_agent._shared.runner.run_mode_cli`; this file only
picks the mode label + scope + MP module.
"""

from __future__ import annotations

import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.runner import run_mode_cli
from proof_pipeline.proof_agent._shared.scopes import guide_scope
from proof_pipeline.proof_agent.subsump import _shared as mp_module

if __name__ == "__main__":
    sys.exit(
        run_mode_cli(
            mp_module=mp_module,
            mode="guide",
            scope=guide_scope(),
            runner_dir=Path(__file__).resolve().parent,
        )
    )
