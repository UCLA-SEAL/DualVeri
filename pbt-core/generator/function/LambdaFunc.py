"""LambdaFunc: lambda body expressions for PySpark Higher-Order Functions.

Each LambdaFunc subclass emits a PySpark Column API expression using the
lambda parameter '_x' (which is a Column object, not a Python scalar).

Examples:
    LambdaGt().decide_parameters().emit_body()  →  "_x > F.lit(3)"
    LambdaStrUpper().emit_body()                →  "F.upper(_x)"

The LAMBDA_FUNC_REGISTRY encodes (class, required_element_type, output_type, weight):
  - required_element_type: None means any type; otherwise the exact type string
  - output_type: 'bool' for predicate body, 'scalar' for transform body

Use sample_lambda_func(required_output_type, element_type) to sample a compatible
LambdaFunc for a given array element type and desired body output type.
"""

from generator.util import sample_int, sample_string, sample_from_with_weights
from error.Error import GenerationError


class LambdaFunc:
    def decide_parameters(self) -> 'LambdaFunc':
        return self

    def emit_body(self) -> str:
        raise NotImplementedError


# ── bool body (for filter / exists / forall) ─────────────────────────────────

class LambdaIsNotNull(LambdaFunc):
    def emit_body(self) -> str:
        return "_x.isNotNull()"


class LambdaGt(LambdaFunc):
    def decide_parameters(self) -> 'LambdaGt':
        self._n = sample_int(-5, 5)
        return self

    def emit_body(self) -> str:
        return f"_x > F.lit({self._n})"


class LambdaLt(LambdaFunc):
    def decide_parameters(self) -> 'LambdaLt':
        self._n = sample_int(-5, 5)
        return self

    def emit_body(self) -> str:
        return f"_x < F.lit({self._n})"


class LambdaEq(LambdaFunc):
    def decide_parameters(self) -> 'LambdaEq':
        self._n = sample_int(-5, 5)
        return self

    def emit_body(self) -> str:
        return f"_x == F.lit({self._n})"


class LambdaContains(LambdaFunc):
    def decide_parameters(self) -> 'LambdaContains':
        self._s = sample_string(1, 3)
        return self

    def emit_body(self) -> str:
        return f"_x.contains('{self._s}')"


class LambdaStartsWith(LambdaFunc):
    def decide_parameters(self) -> 'LambdaStartsWith':
        self._s = sample_string(1, 2)
        return self

    def emit_body(self) -> str:
        return f"_x.startswith('{self._s}')"


class LambdaEqBool(LambdaFunc):
    def emit_body(self) -> str:
        return "_x == F.lit(True)"


# ── scalar body (for transform) ───────────────────────────────────────────────

class LambdaAddLit(LambdaFunc):
    def decide_parameters(self) -> 'LambdaAddLit':
        self._n = sample_int(1, 5)
        return self

    def emit_body(self) -> str:
        return f"_x + F.lit({self._n})"


class LambdaMulLit(LambdaFunc):
    def decide_parameters(self) -> 'LambdaMulLit':
        self._n = sample_int(2, 4)
        return self

    def emit_body(self) -> str:
        return f"_x * F.lit({self._n})"


class LambdaAbs(LambdaFunc):
    def emit_body(self) -> str:
        return "F.abs(_x)"


class LambdaStrUpper(LambdaFunc):
    def emit_body(self) -> str:
        return "F.upper(_x)"


class LambdaStrLower(LambdaFunc):
    def emit_body(self) -> str:
        return "F.lower(_x)"


class LambdaStrReverse(LambdaFunc):
    def emit_body(self) -> str:
        return "F.reverse(_x)"


class LambdaNot(LambdaFunc):
    def emit_body(self) -> str:
        return "~_x"


# ── Registry ──────────────────────────────────────────────────────────────────
# (LambdaFuncClass, required_element_type, output_type, weight)
# required_element_type=None  →  compatible with any element type

LAMBDA_FUNC_REGISTRY = [
    # bool body
    (LambdaIsNotNull, None,     'bool',   1.0),
    (LambdaGt,        'int',    'bool',   0.8),
    (LambdaGt,        'float',  'bool',   0.6),
    (LambdaGt,        'double', 'bool',   0.6),
    (LambdaLt,        'int',    'bool',   0.8),
    (LambdaLt,        'float',  'bool',   0.6),
    (LambdaLt,        'double', 'bool',   0.6),
    (LambdaEq,        'int',    'bool',   0.5),
    (LambdaContains,  'string', 'bool',   0.8),
    (LambdaStartsWith,'string', 'bool',   0.6),
    (LambdaEqBool,    'bool',   'bool',   0.5),
    # scalar body
    (LambdaAddLit,    'int',    'scalar', 0.8),
    (LambdaAddLit,    'float',  'scalar', 0.6),
    (LambdaAddLit,    'double', 'scalar', 0.6),
    (LambdaMulLit,    'int',    'scalar', 0.6),
    (LambdaMulLit,    'double', 'scalar', 0.5),
    (LambdaAbs,       'int',    'scalar', 0.6),
    (LambdaAbs,       'float',  'scalar', 0.5),
    (LambdaAbs,       'double', 'scalar', 0.5),
    (LambdaStrUpper,  'string', 'scalar', 0.8),
    (LambdaStrLower,  'string', 'scalar', 0.8),
    (LambdaStrReverse,'string', 'scalar', 0.5),
    (LambdaNot,       'bool',   'scalar', 0.5),
]


def sample_lambda_func(required_output_type: str, element_type: str) -> LambdaFunc:
    """Sample a LambdaFunc compatible with the given element type and output type."""
    candidates = [
        (cls, w)
        for cls, req, out, w in LAMBDA_FUNC_REGISTRY
        if out == required_output_type and (req is None or req == element_type)
    ]
    if not candidates:
        raise GenerationError(
            f"No LambdaFunc for output_type={required_output_type}, element_type={element_type}")
    cls = sample_from_with_weights(candidates)
    return cls().decide_parameters()


if __name__ == "__main__":
    import random
    random.seed(0)
    for elem_type in ['int', 'string', 'bool', 'double']:
        for out_type in ['bool', 'scalar']:
            try:
                lf = sample_lambda_func(out_type, elem_type)
                print(f"  [{elem_type}/{out_type}] {lf.__class__.__name__}: {lf.emit_body()}")
            except GenerationError as e:
                print(f"  [{elem_type}/{out_type}] no match: {e}")
    print("LambdaFunc OK")
