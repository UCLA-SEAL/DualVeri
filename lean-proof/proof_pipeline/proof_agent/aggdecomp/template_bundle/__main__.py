"""AggDecomp template_bundle MCP arm — the bundled arm. The agent gets the project's Decomp meta-theorem in *bundled* form
(`DecompTriple` + `DecompTriple.replace` in
`LeanDBProof.PropertySkeleton.Bundle.Decomp`) and must instantiate the
(aggregator, recombine, relation) triplet, prove the per-database
decomposition law, bundle them into a `DecompTriple`, then apply
`.replace` to obtain the pipeline-level corollary.

Scope (`template_bundle_scope("aggdecomp")`):
`PropertySkeleton/Bundle/Decomp.lean` is visible; the entire `Raw/`
presentation (including `Raw/Decomp.lean`, which the bundle wraps
internally), the umbrella `PropertySkeleton.lean`, the sibling Bundle
modules (`HOE`, `UDF`), the entire `Corollary/*` tree, and the demo
`Examples` module are all hidden.

Run from repo root:

    python -m proof_pipeline.proof_agent.aggdecomp.template_bundle --all
    python -m proof_pipeline.proof_agent.aggdecomp.template_bundle \\
        --triplet sum,sum,eq --step

All argparse flags, the per-trial loop, and batch-summary writing live
in `proof_pipeline.proof_agent._shared.runner.run_mode_cli`; this file only
picks the mode label + scope + MP module.
"""

from __future__ import annotations

import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.runner import run_mode_cli
from proof_pipeline.proof_agent._shared.scopes import template_bundle_scope
from proof_pipeline.proof_agent.aggdecomp import _shared as mp_module

if __name__ == "__main__":
    sys.exit(
        run_mode_cli(
            mp_module=mp_module,
            mode="template_bundle",
            scope=template_bundle_scope("aggdecomp"),
            runner_dir=Path(__file__).resolve().parent,
        )
    )
