"""
HOEPair — higher-order expression equivalence rewrite pairs (P1).

Each pair defines two semantically equivalent higher-order expressions over
an array column '_arr' of a declared element type. One side is the original
form (lhs) and the other is the alternative form (rhs). Both must return the
same result on any well-formed input.

All HOE functions (exists, forall, filter, transform) require PySpark >= 3.1.

The pairs use a fixed lambda body (sampled at generation time) so that both
sides of each pair share the same predicate or transform function.

Pair inventory (11 built-in pairs):
  1. exists(arr, f)           ≡ size(filter(arr, f)) > 0
  2. forall(arr, f)           ≡ size(filter(arr, ¬f)) == 0
  3. forall(arr, f)           ≡ ~exists(arr, ¬f)
  4. filter(filter(arr,f),g)  ≡ filter(arr, λx. f(x) & g(x))
  5. transform(transform(arr,u),v) ≡ transform(arr, λx. v(u(x)))
  6. size(transform(arr, u))  ≡ size(arr)
  7. exists(transform(arr,u), p) ≡ exists(arr, λx. p(u(x)))
  8. array_contains(arr, c)   ≡ exists(arr, λx. x == c)
  9. forall(arr,f) & forall(arr,g) ≡ forall(arr, λx. f(x) & g(x))
 10. exists(arr,f) | exists(arr,g) ≡ exists(arr, λx. f(x) | g(x))
 11. transform(arr, λx. x)    ≡ arr   (identity transform)

Adding a new pair:
    Subclass HOEPair, implement emit_lhs/emit_rhs/result_kind, then add to
    PAIR_REGISTRY:  PAIR_REGISTRY["MyPair"] = MyPairClass
    Or pass directly: HOERewriteProgram().get_test(pair_class=MyPairClass)
"""

from generator.util import sample_int, sample_from
from error.Error import GenerationError


ARR = "F.col('_arr')"  # the shared array column reference


class HOEPair:
    """
    Base class for a higher-order expression equivalence pair (P1).

    SLOTS (class-level):
        min_version  : str  Minimum PySpark version required (default "3.1")
        element_type : str  Element type of _arr: 'int' | 'float' | 'double' |
                            'string' | 'bool' | 'any'.
                            'any' lets the framework pick a random primitive type.
                            Default 'int'; most HOE pairs use integer predicates.
        result_kind  : str  Return type of lhs/rhs: 'bool', 'int', or 'array'

    METHODS TO IMPLEMENT:
        emit_lhs() -> str   PySpark Column expression for the left-hand side
        emit_rhs() -> str   PySpark Column expression for the right-hand side

    OPTIONAL OVERRIDE:
        decide_parameters() -> HOEPair
            Sample random constants; call self._n = sample_int(...) here.
            Must return self.  Default: no-op.

    Both expressions operate on the array column F.col('_arr'), whose element
    type is declared by element_type.  Use ARR = "F.col('_arr')" in expressions.
    """

    # SLOT 1
    min_version: str = "3.1"
    # SLOT 2 — element type of _arr; 'any' = any primitive array (default)
    element_type: str = "any"
    # SLOT 3
    result_kind: str = "bool"   # override in subclass: 'bool' | 'int' | 'array'

    def decide_parameters(self) -> 'HOEPair':
        return self

    def emit_lhs(self) -> str:
        raise NotImplementedError

    def emit_rhs(self) -> str:
        raise NotImplementedError


# ── Pairs 1–3: exists / forall / filter equivalences ─────────────────────────

class ExistsVsFilterSizePair(HOEPair):
    """exists(arr, f) ≡ size(filter(arr, f)) > 0"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._n = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n})"

    def emit_lhs(self):
        return f"F.exists({ARR}, {self._f()})"

    def emit_rhs(self):
        return f"(F.size(F.filter({ARR}, {self._f()})) > F.lit(0))"


class ForallVsFilterSizePair(HOEPair):
    """forall(arr, f) ≡ size(filter(arr, ¬f)) == 0"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._n = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n})"

    def _neg_f(self):
        return f"lambda _x: ~(_x > F.lit({self._n}))"

    def emit_lhs(self):
        return f"F.forall({ARR}, {self._f()})"

    def emit_rhs(self):
        return f"(F.size(F.filter({ARR}, {self._neg_f()})) == F.lit(0))"


class ForallVsExistsPair(HOEPair):
    """forall(arr, f) ≡ ~exists(arr, ¬f)"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._n = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n})"

    def _neg_f(self):
        return f"lambda _x: ~(_x > F.lit({self._n}))"

    def emit_lhs(self):
        return f"F.forall({ARR}, {self._f()})"

    def emit_rhs(self):
        return f"~F.exists({ARR}, {self._neg_f()})"


# ── Pairs 4–5: filter / transform composition ─────────────────────────────────

class FilterCompositionPair(HOEPair):
    """filter(filter(arr, f), g) ≡ filter(arr, λx. f(x) & g(x))"""
    element_type = 'int'
    result_kind = 'array'

    def decide_parameters(self):
        self._n1 = sample_int(-3, 3)
        self._n2 = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n1})"

    def _g(self):
        return f"lambda _x: _x < F.lit({self._n2})"

    def emit_lhs(self):
        return f"F.filter(F.filter({ARR}, {self._f()}), {self._g()})"

    def emit_rhs(self):
        n1, n2 = self._n1, self._n2
        return f"F.filter({ARR}, lambda _x: (_x > F.lit({n1})) & (_x < F.lit({n2})))"


class TransformCompositionPair(HOEPair):
    """transform(transform(arr, u), v) ≡ transform(arr, λx. v(u(x)))"""
    element_type = 'int'
    result_kind = 'array'

    def decide_parameters(self):
        self._a = sample_int(1, 4)   # u: x + a
        self._b = sample_int(2, 3)   # v: x * b
        return self

    def emit_lhs(self):
        a, b = self._a, self._b
        return (
            f"F.transform(F.transform({ARR}, lambda _x: _x + F.lit({a})), "
            f"lambda _x: _x * F.lit({b}))"
        )

    def emit_rhs(self):
        a, b = self._a, self._b
        return f"F.transform({ARR}, lambda _x: (_x + F.lit({a})) * F.lit({b}))"


# ── Pair 6: size(transform) ≡ size ───────────────────────────────────────────

class SizeTransformPair(HOEPair):
    """size(transform(arr, u)) ≡ size(arr)"""
    element_type = 'int'
    result_kind = 'int'

    def decide_parameters(self):
        self._a = sample_int(1, 5)
        return self

    def emit_lhs(self):
        a = self._a
        return f"F.size(F.transform({ARR}, lambda _x: _x + F.lit({a})))"

    def emit_rhs(self):
        return f"F.size({ARR})"


# ── Pair 7: exists(transform(arr, u), p) ≡ exists(arr, λx. p(u(x))) ──────────

class ExistsTransformPair(HOEPair):
    """exists(transform(arr, u), p) ≡ exists(arr, λx. p(u(x)))"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._a = sample_int(1, 3)   # u: x + a
        self._n = sample_int(-3, 3)  # p: x > n
        return self

    def emit_lhs(self):
        a, n = self._a, self._n
        return (
            f"F.exists(F.transform({ARR}, lambda _x: _x + F.lit({a})), "
            f"lambda _x: _x > F.lit({n}))"
        )

    def emit_rhs(self):
        a, n = self._a, self._n
        return f"F.exists({ARR}, lambda _x: (_x + F.lit({a})) > F.lit({n}))"


# ── Pair 8: array_contains(arr, c) ≡ exists(arr, λx. x == c) ────────────────

class ArrayContainsVsExistsPair(HOEPair):
    """array_contains(arr, c) ≡ exists(arr, λx. x == c)"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._c = sample_int(-3, 3)
        return self

    def emit_lhs(self):
        return f"F.array_contains({ARR}, F.lit({self._c}))"

    def emit_rhs(self):
        c = self._c
        return f"F.exists({ARR}, lambda _x: _x == F.lit({c}))"


# ── Pair 9: forall(f) & forall(g) ≡ forall(f & g) ───────────────────────────

class ForallAndCompositionPair(HOEPair):
    """forall(arr, f) & forall(arr, g) ≡ forall(arr, λx. f(x) & g(x))"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._n1 = sample_int(-3, 3)
        self._n2 = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n1})"

    def _g(self):
        return f"lambda _x: _x < F.lit({self._n2})"

    def emit_lhs(self):
        return f"(F.forall({ARR}, {self._f()}) & F.forall({ARR}, {self._g()}))"

    def emit_rhs(self):
        n1, n2 = self._n1, self._n2
        return f"F.forall({ARR}, lambda _x: (_x > F.lit({n1})) & (_x < F.lit({n2})))"


# ── Pair 10: exists(f) | exists(g) ≡ exists(f | g) ──────────────────────────

class ExistsOrCompositionPair(HOEPair):
    """exists(arr, f) | exists(arr, g) ≡ exists(arr, λx. f(x) | g(x))"""
    element_type = 'int'
    result_kind = 'bool'

    def decide_parameters(self):
        self._n1 = sample_int(-3, 3)
        self._n2 = sample_int(-3, 3)
        return self

    def _f(self):
        return f"lambda _x: _x > F.lit({self._n1})"

    def _g(self):
        return f"lambda _x: _x < F.lit({self._n2})"

    def emit_lhs(self):
        return f"(F.exists({ARR}, {self._f()}) | F.exists({ARR}, {self._g()}))"

    def emit_rhs(self):
        n1, n2 = self._n1, self._n2
        return f"F.exists({ARR}, lambda _x: (_x > F.lit({n1})) | (_x < F.lit({n2})))"


# ── Pair 11: transform(arr, identity) ≡ arr ──────────────────────────────────

class IdentityTransformPair(HOEPair):
    """transform(arr, λx. x) ≡ arr"""
    element_type = 'int'
    result_kind = 'array'

    def emit_lhs(self):
        return f"F.transform({ARR}, lambda _x: _x)"

    def emit_rhs(self):
        return ARR


# ── Registry ──────────────────────────────────────────────────────────────────

PAIR_REGISTRY: dict = {
    "ExistsVsFilterSize":     ExistsVsFilterSizePair,
    "ForallVsFilterSize":     ForallVsFilterSizePair,
    "ForallVsExists":         ForallVsExistsPair,
    "FilterComposition":      FilterCompositionPair,
    "TransformComposition":   TransformCompositionPair,
    "SizeTransform":          SizeTransformPair,
    "ExistsTransform":        ExistsTransformPair,
    "ArrayContainsVsExists":  ArrayContainsVsExistsPair,
    "ForallAndComposition":   ForallAndCompositionPair,
    "ExistsOrComposition":    ExistsOrCompositionPair,
    "IdentityTransform":      IdentityTransformPair,
}

ALL_PAIR_NAMES = list(PAIR_REGISTRY.keys())


def make_pair(name: str) -> HOEPair:
    """Instantiate and parameterise an HOEPair by name."""
    if name not in PAIR_REGISTRY:
        raise GenerationError(
            f"Unknown HOE pair '{name}'. Available: {ALL_PAIR_NAMES}"
        )
    return PAIR_REGISTRY[name]().decide_parameters()
