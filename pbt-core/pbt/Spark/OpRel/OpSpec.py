"""
OperatorSpec — ABC for operator-parameterized cardinality and bag relations (P7/P8).

Each OperatorSpec encapsulates one PySpark operator's test logic:
  - P7 (CardRel): emit_count_check  — asserts a count-level relation
  - P8 (BagRel):  emit_listing_check — asserts a row-level (bag/multiset) relation

Adding a new operator:
    Subclass OperatorSpec, implement emit_count_check (and emit_listing_check
    if supports_listing=True), then register in CARD_REGISTRY:
        CARD_REGISTRY["myop"] = MyOpSpec
    Or pass directly: CardRelProgram().get_test(op_spec=MyOpSpec())
"""

from typing import List

from error.Error import GenerationError


class OperatorSpec:
    """
    Base class for one operator's P7/P8 test logic.

    SLOTS (class-level):
        op_name          : str    Operator name (used in error messages and registry key)
        min_version      : str    Minimum PySpark version required (default "2.0")
        is_binary        : bool   True if the op takes two input DataFrames
        supports_listing : bool   False for crossJoin (Cartesian too large to collect)

    METHODS TO IMPLEMENT:
        emit_count_check(sink, indented, q2_expr)   -> List[str]   P7
        emit_listing_check(sink, indented, q2_expr) -> List[str]   P8 (if supports_listing)

    OPTIONAL OVERRIDE:
        decide_parameters(ctx, sink_name, **kwargs) -> OperatorSpec
            Sample random predicates/expressions using ctx; must return self.
            Default: no-op.
    """

    # SLOT 1
    op_name: str = ""
    # SLOT 2
    min_version: str = "2.0"
    # SLOT 3
    is_binary: bool = False
    # SLOT 4
    supports_listing: bool = True

    def decide_parameters(self, ctx=None, sink_name: str = "", **kwargs) -> 'OperatorSpec':
        return self

    def emit_count_check(self, sink: str, indented: List[str],
                         q2_expr: str = "") -> List[str]:
        raise NotImplementedError

    def emit_listing_check(self, sink: str, indented: List[str],
                           q2_expr: str = "") -> List[str]:
        raise NotImplementedError


# ── Registries ────────────────────────────────────────────────────────────────

CARD_REGISTRY: dict = {}   # all 12 ops (P7)
BAG_REGISTRY:  dict = {}   # subset with supports_listing=True (P8)


def _register(cls):
    """Class decorator: adds cls to CARD_REGISTRY (and BAG_REGISTRY if applicable)."""
    CARD_REGISTRY[cls.op_name] = cls
    if cls.supports_listing:
        BAG_REGISTRY[cls.op_name] = cls
    return cls


ALL_OP_NAMES     = []   # populated after ops.py is imported
ALL_BAG_OP_NAMES = []   # populated after ops.py is imported


def make_op_spec(name: str) -> OperatorSpec:
    """Instantiate an OperatorSpec from CARD_REGISTRY by name."""
    if name not in CARD_REGISTRY:
        raise GenerationError(
            f"Unknown OperatorSpec '{name}'. Available: {list(CARD_REGISTRY)}"
        )
    return CARD_REGISTRY[name]()
