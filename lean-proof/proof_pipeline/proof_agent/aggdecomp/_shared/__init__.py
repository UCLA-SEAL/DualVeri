"""AggDecomp facade for the shared per-mode runner.

`proof_pipeline.proof_agent._shared.runner.run_mode_cli` takes an `mp_module`
that exposes a small fixed set of attributes (see its docstring). This
package re-exports AggDecomp's catalog hooks + task_prompt builder under that
single namespace so the per-mode `__main__.py` files can pass `aggdecomp._shared`
directly as the `mp_module` argument."""

from .catalog import (
    MP_LABEL,
    DEFAULT_CATALOG_DIR,
    add_trial_cli_arg,
    load_trials,
    parse_trial_cli_arg,
    trial_stem,
)
from .prompts import task_prompt

__all__ = [
    "MP_LABEL",
    "DEFAULT_CATALOG_DIR",
    "add_trial_cli_arg",
    "load_trials",
    "parse_trial_cli_arg",
    "trial_stem",
    "task_prompt",
]
