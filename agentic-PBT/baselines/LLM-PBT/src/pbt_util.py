"""
Standalone replacement for pbt-core's pbt.util helpers.
Used by human-written examples (Baseline 2 / Baseline 3).
"""

import math
from typing import Any


def _row_to_tuple(row: Any) -> tuple:
    if hasattr(row, "asDict"):
        d = row.asDict(recursive=True)
        return tuple(sorted(d.items()))
    return tuple(row)


def compare_collected(
    rows1: list, rows2: list, ordered: bool = False
) -> tuple[bool, str]:
    """Compare two Row lists for equality (bag semantics by default)."""
    if len(rows1) != len(rows2):
        return False, f"row count mismatch: {len(rows1)} vs {len(rows2)}"
    if ordered:
        for i, (r1, r2) in enumerate(zip(rows1, rows2)):
            t1, t2 = _row_to_tuple(r1), _row_to_tuple(r2)
            if t1 != t2:
                return False, f"row {i} differs: {t1} != {t2}"
        return True, ""
    bag1 = sorted(_row_to_tuple(r) for r in rows1)
    bag2 = sorted(_row_to_tuple(r) for r in rows2)
    if bag1 != bag2:
        diff = [(a, b) for a, b in zip(bag1, bag2) if a != b]
        return False, f"bag mismatch (first diff): {diff[:3]}"
    return True, ""


def approximately_equal(
    a: float, b: float, epsilon_abs: float = 1e-6, epsilon_rel: float = 1e-6
) -> bool:
    """Float equality with absolute + relative tolerance (mirrors pbt-core)."""
    if math.isnan(a) and math.isnan(b):
        return True
    if math.isinf(a) or math.isinf(b):
        return a == b
    return abs(a - b) <= epsilon_abs or (
        abs(b) > 0 and abs(a - b) / abs(b) <= epsilon_rel
    )


def compare_subset_collected(
    subset: list, superset: list
) -> tuple[bool, str]:
    """Check that every row in subset appears in superset (bag subset, MP8)."""
    sup_bag: list = [_row_to_tuple(r) for r in superset]
    for row in subset:
        t = _row_to_tuple(row)
        try:
            sup_bag.remove(t)
        except ValueError:
            return False, f"row in subset not found in superset: {t}"
    return True, ""
