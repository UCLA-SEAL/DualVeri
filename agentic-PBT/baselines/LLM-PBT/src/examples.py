"""Load human-written property-based test examples (used by Baseline 2 and as B3 reference)."""

import re
from pathlib import Path
from typing import Optional

# Remap pbt-core-internal import to our standalone replacement
_PBT_UTIL_IMPORT = re.compile(r"from pbt\.util import (.+)")
_PBT_UTIL_SHIM = (
    "import sys as _sys, pathlib as _pl\n"
    "_sys.path.insert(0, str(_pl.Path(__file__).parent))\n"
    "from pbt_util import {names}"
)


def _patch_imports(src: str) -> str:
    def _replace(m: re.Match) -> str:
        return _PBT_UTIL_SHIM.format(names=m.group(1))
    return _PBT_UTIL_IMPORT.sub(_replace, src)


def load_examples(examples_dir: str | Path, max_files: Optional[int] = None) -> list[str]:
    """Return a list of source strings (with patched imports), one per example file."""
    p = Path(examples_dir)
    files = sorted(p.glob("*.py"))
    if max_files:
        files = files[:max_files]
    return [_patch_imports(f.read_text()) for f in files]


def examples_as_block(examples_dir: str | Path, max_files: Optional[int] = None) -> str:
    """Concatenate examples into a single annotated string for prompt injection."""
    sources = load_examples(examples_dir, max_files)
    parts = []
    for i, src in enumerate(sources, 1):
        parts.append(f"# --- Example {i} ---\n{src}")
    return "\n\n".join(parts)
