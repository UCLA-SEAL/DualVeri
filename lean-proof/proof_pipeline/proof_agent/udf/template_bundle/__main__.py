"""UDF template_bundle MCP arm — the bundled arm. The agent gets the project's UDF meta-theorem in *bundled* form
(`PropertySkeleton/Bundle/UDF.lean`, exposing the `UdfPair α β` struct
and one `rewrite<Op>` dot-notation method per applicable op) and must
instantiate the pair, prove the column-level `funcEq`, bundle them into
a `UdfPair`, then fan out to one Pipeline-level corollary per applicable
op by calling the matching `.rewrite<Op>` method.

Scope (`template_bundle_scope("udf")`): `PropertySkeleton/Bundle/UDF.lean`
is visible; the entire `Raw/` presentation (including `Raw/UDF.lean`,
which the bundle wraps internally), the umbrella `PropertySkeleton.lean`,
the sibling Bundle modules (`HOE`, `Decomp`), the entire `Corollary/*`
tree, and the demo `Examples` module are all hidden.

Run from repo root:

    python -m proof_pipeline.proof_agent.udf.template_bundle --all
    python -m proof_pipeline.proof_agent.udf.template_bundle \\
        --pair double_is_na_n --step

All argparse flags, the per-trial loop, and batch-summary writing live
in `proof_pipeline.proof_agent._shared.runner.run_mode_cli`; this file only
picks the mode label + scope + MP module.
"""

from __future__ import annotations

import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.runner import run_mode_cli
from proof_pipeline.proof_agent._shared.scopes import template_bundle_scope
from proof_pipeline.proof_agent.udf import _shared as mp_module

if __name__ == "__main__":
    sys.exit(
        run_mode_cli(
            mp_module=mp_module,
            mode="template_bundle",
            scope=template_bundle_scope("udf"),
            runner_dir=Path(__file__).resolve().parent,
        )
    )
