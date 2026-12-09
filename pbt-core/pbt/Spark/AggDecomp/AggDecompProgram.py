"""
AggDecompProgram — Aggregation Decomposability property-based test program (P4).

For each aggregation function f and a key column, the property checks that
the global aggregate relates to the local (per-group) aggregates in the
expected way:

  EQUAL:    groupBy(key).agg(f(val)).recombine()  ==  agg(f(val))
  LEQ:      agg(f(val))  <=  groupBy(key).agg(f(val)).recombine()
  GEQ:      agg(f(val))  >=  groupBy(key).agg(f(val)).recombine()
  BOUNDED:  min(groupBy(key).agg(f(val)))  <=  agg(f(val))  <=  max(...)

Hard isolation: _run_global() and _run_local() each embed the full base DAG.

Usage:
    code = AggDecompProgram().get_test()
    code = AggDecompProgram().get_test(op='max', use_special=True)
    code = AggDecompProgram().get_test(op='mean', use_special=False)

Adding a new property: subclass AggProperty and add it to _REGISTRY.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Dict, List, Optional, Type

from generator.program.program import Program
from generator.DAG.DAG import SingleSinkDAGGen
from generator.expr.columnref import ColumnRef
from generator.util import sample_int
from error.Error import GenerationError, UnsupportedVersionError


# ── Shared check helpers ──────────────────────────────────────────────────────

def _check_approx_equal(q_global: str, q_local: str) -> List[str]:
    """Emit assertion lines for exact / approximately-equal comparison."""
    return [
        "from pbt.util import approximately_equal",
        "import math as _math",
        f"if {q_global} is not None and {q_local} is not None:",
        f"    if _math.isnan({q_global}) or _math.isnan({q_local}):",
        f"        pass  # NaN propagation is implementation-defined",
        f"    elif _math.isinf({q_global}) and _math.isinf({q_local}):",
        f"        assert ({q_global} > 0) == ({q_local} > 0), "
        f"f'AggDecomp violated (inf sign): {{repr({q_global})}} vs {{repr({q_local})}}'",
        f"    else:",
        f"        assert approximately_equal({q_global}, {q_local}, epsilon_abs=1e-6, epsilon_rel=1e-6), "
        f"f'AggDecomp violated: {{repr({q_global})}} != {{repr({q_local})}}'",
    ]


def _check_leq(q_global: str, q_local: str) -> List[str]:
    """Emit assertion lines for global <= local (with float tolerance)."""
    return [
        "import math as _math",
        f"if {q_global} is not None and {q_local} is not None:",
        f"    if not (_math.isnan({q_global}) or _math.isnan({q_local})):",
        f"        assert {q_global} <= {q_local} + 1e-6, "
        f"f'AggLeq violated: {{repr({q_global})}} > {{repr({q_local})}}'",
    ]


def _check_geq(q_global: str, q_local: str) -> List[str]:
    """Emit assertion lines for global >= local (with float tolerance)."""
    return [
        "import math as _math",
        f"if {q_global} is not None and {q_local} is not None:",
        f"    if not (_math.isnan({q_global}) or _math.isnan({q_local})):",
        f"        assert {q_global} >= {q_local} - 1e-6, "
        f"f'AggGeq violated: {{repr({q_global})}} < {{repr({q_local})}}'",
    ]


def _check_bounded(q_global: str, q_local: str) -> List[str]:
    """Emit assertion lines for _l <= global <= _r, where local returns (_l, _r) tuple."""
    return [
        "from pbt.util import check_bounded_property",
        f"_l, _r = {q_local}",
        f"_u = {q_global}",
        "print(f'_l: {_l}, _r: {_r}, _u: {_u}')",
        "_sat, _msg = check_bounded_property(_l, _r, _u, epsilon_abs=1e-6, epsilon_rel=1e-6)",
        "assert _sat, f'AggBound violated: {_msg}'",
    ]


# Maps relation name → check function; unknown keys trigger NotImplementedError in emit_check
_RELATION_CHECKS: Dict[str, callable] = {
    "equal":   _check_approx_equal,
    "leq":     _check_leq,
    "geq":     _check_geq,
    "bounded": _check_bounded,
}

# Strength order for dominance pruning: higher value = stronger claim
RELATION_STRENGTH: Dict[str, int] = {
    "equal":   3,
    "leq":     2,
    "geq":     2,
    "bounded": 1,
    "custom":  0,  # outside the standard hierarchy
}


# ── Abstract base ─────────────────────────────────────────────────────────────

class AggProperty(ABC):
    """
    One aggregation decomposition property.

    SLOTS (declare as class-level variables in your subclass):

        min_version : str        Minimum PySpark version (default "2.0")
        key_types   : List[str]  Allowed key column types (default int/bool/string)
        val_types   : List[str]  Allowed primary value column types (default int/float/double)
        val2_types  : List[str]  Allowed second value column types; [] means single-column op
        relation    : str        One of "equal"|"leq"|"geq"|"bounded"|"custom" (default "equal")

    METHODS TO IMPLEMENT (subclass must define these two):

        emit_global(sink, key, val, val2=None) -> str
            A Python expression that aggregates the whole table in one pass.

        emit_local_recombine(sink, key, val, val2=None) -> str
            A Python expression that aggregates per-group then recombines.
            For relation="bounded": return a (lower, upper) tuple expression.

    OPTIONAL OVERRIDE:

        emit_check(q_global, q_local) -> List[str]
            Override only when relation="custom" or the built-in logic is wrong.
            The default delegates to _RELATION_CHECKS[self.relation].

    RELATION SEMANTICS:

        "equal"   — q_global ≈ q_local  (approximate equality with 1e-6 tolerance)
        "leq"     — q_global ≤ q_local  (global is a lower bound on local)
        "geq"     — q_global ≥ q_local  (global is an upper bound on local)
        "bounded" — local returns (lo, hi) and lo ≤ q_global ≤ hi
        "custom"  — you must override emit_check()

    DOMINANCE (used by the agent to avoid redundant proposals):

        equal(3) > leq(2) = geq(2) > bounded(1) > custom(0)
        If (op, "equal") is already accepted, proposing (op, "leq") is dominated.
    """

    # SLOT 1: Minimum PySpark version
    min_version: str = "2.0"

    # SLOT 2: Column type constraints
    key_types: List[str] = ['int', 'bool', 'string']
    val_types: List[str] = ['int', 'float', 'double']

    # SLOT 3b: Second value column; empty list = single-column aggregation
    val2_types: List[str] = []

    # SLOT 4: Relation between global and local result
    relation: str = "equal"

    # ── Column selection — do not override ───────────────────────────────────

    def decide_columns(self, ctx, sink_name: str) -> None:
        self.key_col = ColumnRef().decide_parameters(
            ctx=ctx, from_tables=[sink_name], required_types=self.key_types)
        self.val_col = ColumnRef().decide_parameters(
            ctx=ctx, from_tables=[sink_name], required_types=self.val_types)
        if self.val2_types:
            self.val2_col = ColumnRef().decide_parameters(
                ctx=ctx, from_tables=[sink_name], required_types=self.val2_types)

    def key_code(self) -> str:
        return self.key_col.emit_code()

    def val_code(self) -> str:
        return self.val_col.emit_code()

    def val2_code(self) -> str:
        return self.val2_col.emit_code() if self.val2_types else ""

    # ── Abstract — subclass must implement these two ──────────────────────────

    @abstractmethod
    def emit_global(self, sink: str, key: str, val: str, val2: Optional[str] = None) -> str:
        """Return a Python expression that aggregates the whole table in one pass."""

    @abstractmethod
    def emit_local_recombine(self, sink: str, key: str, val: str, val2: Optional[str] = None) -> str:
        """Return a Python expression that aggregates per-group then recombines."""

    # ── Concrete default — override only for relation="custom" ───────────────

    def emit_check(self, q_global: str, q_local: str) -> List[str]:
        """Return assertion lines comparing q_global and q_local per self.relation."""
        if self.relation not in _RELATION_CHECKS:
            raise NotImplementedError(
                f"relation='{self.relation}' has no built-in check. "
                "Override emit_check() in your subclass."
            )
        return _RELATION_CHECKS[self.relation](q_global, q_local)


# ── Concrete properties ───────────────────────────────────────────────────────

class MaxProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.max({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.max({val}).alias('_m'))"
            f".agg(F.max(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class MinProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.min({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.min({val}).alias('_m'))"
            f".agg(F.min(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class SumProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.sum({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.sum({val}).alias('_m'))"
            f".agg(F.sum(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class CountProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'bool', 'float']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.count({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        # per-group count, then sum the counts (not count of counts)
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.count({val}).alias('_m'))"
            f".agg(F.sum(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class MeanProperty(AggProperty):
    """Global mean is bounded by [min, max] of per-group means."""
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "bounded"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.mean({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        # returns (min_of_means, max_of_means) as a 2-tuple consumed by _check_bounded
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.mean({val}).alias('_m'))"
            f".agg(F.min(F.col('_m')).alias('_l'), F.max(F.col('_m')).alias('_r'))"
            f".collect()[0])"
        )


class BitXorProperty(AggProperty):
    min_version = "3.0"
    val_types   = ['int']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bit_xor({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bit_xor({val}).alias('_m'))"
            f".agg(F.bit_xor(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class BitAndProperty(AggProperty):
    min_version = "3.0"
    val_types   = ['int']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bit_and({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bit_and({val}).alias('_m'))"
            f".agg(F.bit_and(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class BitOrProperty(AggProperty):
    min_version = "3.0"
    val_types   = ['int']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bit_or({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bit_or({val}).alias('_m'))"
            f".agg(F.bit_or(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class BoolAndProperty(AggProperty):
    min_version = "3.0"
    key_types   = ['int', 'string']
    val_types   = ['bool']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bool_and({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bool_and({val}).alias('_m'))"
            f".agg(F.bool_and(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


class BoolOrProperty(AggProperty):
    min_version = "3.0"
    key_types   = ['int', 'string']
    val_types   = ['bool']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bool_or({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bool_or({val}).alias('_m'))"
            f".agg(F.bool_or(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


# ── Registry ──────────────────────────────────────────────────────────────────

_REGISTRY: Dict[str, Type[AggProperty]] = {
    'max':      MaxProperty,
    'min':      MinProperty,
    'sum':      SumProperty,
    'count':    CountProperty,
    'mean':     MeanProperty,
    'bit_xor':  BitXorProperty,
    'bit_and':  BitAndProperty,
    'bit_or':   BitOrProperty,
    'bool_and': BoolAndProperty,
    'bool_or':  BoolOrProperty,
}


# ── AggDecompProgram ──────────────────────────────────────────────────────────

@dataclass
class AggDecompProgram(Program):
    """Orchestrator: generates DAG/data/workload, delegates property logic to AggProperty."""

    def get_test(self, op: str = 'max', use_special: bool = True,
                 prop_class: Optional[Type['AggProperty']] = None) -> str:
        """Generate a complete AggDecomp test as an executable Python string.

        Args:
            op:          Aggregation function name (see _REGISTRY keys).
            use_special: Allow NaN/Inf/null in generated data when True.
            prop_class:  Optional AggProperty subclass; bypasses _REGISTRY when provided.

        Returns:
            Complete Python code ready to be exec'd or written to a file.
        """
        if prop_class is not None:
            prop = prop_class()
        elif op not in _REGISTRY:
            raise GenerationError(
                f"Unknown op '{op}'. Available: {list(_REGISTRY)}"
            )
        else:
            prop = _REGISTRY[op]()

        # Version gate lives on the property, not scattered in a factory function
        def _ver(s):
            return tuple(int(x) for x in s.split('.'))
        if _ver(self.ctx.pyspark_version) < _ver(prop.min_version):
            raise UnsupportedVersionError(op, prop.min_version, self.ctx.pyspark_version)

        self.ctx.allow_nan  = use_special
        self.ctx.allow_inf  = use_special
        self.ctx.allow_null = use_special

        self.decide_parameters(dag_gen=SingleSinkDAGGen(
            sample_int(1, 2), sample_int(1, 3), sample_int(0, 1)
        ))

        sink_name = self.dag.nodes[-1].name
        prop.decide_columns(ctx=self.ctx, sink_name=sink_name)

        key  = prop.key_code()
        val  = prop.val_code()
        val2 = prop.val2_code()  # "" when val2_types is empty
        body = ["    " + line for line in self.emit_body_lines()]

        # val2 arg: pass the variable name string if defined, else None
        val2_arg = "'_val2'" if val2 else "None"

        parts = [
            self.emit_startup_code(),
            f"_key = {key}",
            f"_val = {val}",
        ]
        if val2:
            parts.append(f"_val2 = {val2}")
        parts += [
            "",
            "def _run_global():",
            *body,
            f"    return {prop.emit_global(sink_name, '_key', '_val', '_val2' if val2 else None)}",
            "",
            "def _run_local():",
            *body,
            f"    return {prop.emit_local_recombine(sink_name, '_key', '_val', '_val2' if val2 else None)}",
            "",
            "_q_global = _run_global()",
            "_q_local  = _run_local()",
            "print(f'_q_global: {_q_global}, _q_local: {_q_local}')",
            *prop.emit_check("_q_global", "_q_local"),
        ]
        return "\n".join(parts)


if __name__ == "__main__":
    import random
    for op in list(_REGISTRY):
        random.seed(42)
        print(f"\n{'='*60}\nop={op}\n{'='*60}")
        print(AggDecompProgram().get_test(op=op))
