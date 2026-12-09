"""Shared agentic Lean prover wired to the `lean-lsp-mcp` MCP server.

Two intended use cases:

- `python -m proof_pipeline.proof_agent.lean_mcp_agent` — run the single-task
  sum-decomposition example end-to-end (the original POC entry point).
- `from proof_pipeline.proof_agent.lean_mcp_agent import ...` — importable
  pieces for the per-MP runners under `proof_pipeline/proof_agent/*`, which
  drive many catalog triplets through the same MCP-backed agent loop.

`step_ui` (Rich-based --step terminal UI) is a sibling module loaded
lazily by the agent loop only when --step is active.
"""

from .agent import (
    MODEL_PRICING,
    REASONING_MODELS,
    SUBMIT_REMINDER_TURNS,
    SYSTEM_PROMPT,
    TASK_PROMPT,
    RunConfig,
    estimate_cost_usd,
    guard_check,
    normalise_usage,
    run_agent,
    verify_lean,
)

__all__ = [
    "MODEL_PRICING",
    "REASONING_MODELS",
    "SUBMIT_REMINDER_TURNS",
    "SYSTEM_PROMPT",
    "TASK_PROMPT",
    "RunConfig",
    "estimate_cost_usd",
    "guard_check",
    "normalise_usage",
    "run_agent",
    "verify_lean",
]
