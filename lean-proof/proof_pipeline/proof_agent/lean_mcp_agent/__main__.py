"""Entry point for `python -m proof_pipeline.proof_agent.lean_mcp_agent` —
runs the single-task sum-decomposition example. Delegates to
`agent.main` (argparse + CLI).
"""

import sys

from .agent import main

if __name__ == "__main__":
    sys.exit(main())
