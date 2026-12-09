"""
PS5 (BagRel) prompt builders — C1 / C2 / C3.

C1: LLM subclasses OperatorSpec (fill emit_listing_check / slots).
C2 (NoTemp): LLM writes the whole test from scratch.
C3: LLM uses pbt-core base API to build a workload and manually assert the bag relation.
"""
from .common import preamble, c2_suffix

# ── C1 skeleton ───────────────────────────────────────────────────────────────

_OP_SPEC_INTERFACE = '''\
class OperatorSpec:
    """
    Base class for one PySpark operator's bag-relation test (P8 / BagRel).

    SLOTS (class-level):
        op_name     : str   Operator name (used in error messages)
        min_version : str   Minimum PySpark version (default "2.0")
        is_binary   : bool  True if the op takes two input DataFrames

    METHOD TO IMPLEMENT:
        emit_listing_check(sink, indented, q2_expr) -> List[str]

            sink     : str        Name of the sink DataFrame variable
            indented : List[str]  Lines of the base pipeline body, each
                                  indented by 4 spaces for use inside a def
            q2_expr  : str        (binary ops only) Python expression string
                                  that evaluates to the second DataFrame

            Returns a list of Python code line strings. When exec\'d, they
            test the bag-relation property and assert if violated.

    EXECUTION SCOPE — BagRelProgram prepends emit_startup_code() before your
    emitted lines, so the following are already bound at module level when
    your lines run.  Do NOT re-import or rebind them inside any function body:
        F             : pyspark.sql.functions   (use F.col, F.lit, … directly)
        W             : pyspark.sql.Window
        spark_session : SparkSession instance   (NOT \'spark\')
        *             : pyspark.sql.types       (IntegerType, StructType, …)

    UTILITIES — import explicitly only if you use them:
        from pbt.util import compare_collected         # (rows1, rows2) → (ok, msg)
        from pbt.util import compare_subset_collected  # (subset, superset) → (ok, msg)

    OPTIONAL OVERRIDE:
        decide_parameters(ctx, sink_name, **kwargs) -> OperatorSpec
            Sample random predicates/expressions using ColumnRef or ExprFactory.
            Must return self.
    """
    op_name:     str  = ""
    min_version: str  = "2.0"
    is_binary:   bool = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink: str, indented: List[str],
                           q2_expr: str = "") -> List[str]:
        raise NotImplementedError


# ── EXAMPLE: FilterSpec — output is a submultiset of input ────────────────────

class FilterSpec(OperatorSpec):
    op_name  = "filter"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        # sample a boolean predicate expression on the sink
        from generator.expr.factory import ExprFactory
        pred = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._pred = pred.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pred = {self._pred}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.filter(_pred).collect()",
            "",
            "from pbt.util import compare_subset_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) <= len(_q), ("
            "f\'filter listing violated: count {len(_r)} > {len(_q)}\')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f\'filter listing violated: {_msg}\'",
        ]
'''

_C1_INSTRUCTIONS = '''\
Implement the property by subclassing OperatorSpec (defined below).
Fill in op_name, is_binary, and emit_listing_check.
Override decide_parameters() to sample any random predicates or column
expressions you need (use ColumnRef or ExprFactory as shown in the example).

The framework (BagRelProgram) automatically:
  1. Generates a random multi-stage Spark workload.
  2. Calls decide_parameters(ctx, sink_name) to let your spec sample expressions.
  3. Calls emit_listing_check(sink, indented, q2_expr) to get the test assertions.
  4. Wraps everything in a function and exec\'s it.

The `indented` argument contains the body of the pipeline, already indented
inside a `def _run_q():` function. Repeat it in each function you define.

Output ONLY the subclass definition. No imports, no main block.
The class name must match the property name in the card.\
'''


def c1_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C1_INSTRUCTIONS}\n\n"
        f"--- OperatorSpec INTERFACE ---\n{_OP_SPEC_INTERFACE}\n------------------------------"
    )


# ── C2 (NoTemp) ────────────────────────────────────────────────────────────────

def c2_prompt(card: str) -> str:
    return f"{preamble(card)}\n\n{c2_suffix()}"


# ── C3 pbt-core base API ──────────────────────────────────────────────────────

_C3_API = '''\
import sys
sys.path.insert(0, '<REPO_ROOT>/pbt-core')

## 1. Build a random Spark workload (DAG + data schema)

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen

prog = Program()
prog.dag = BinaryTreeDAGGen(depth=3).sample_dag()

# prog.dag.nodes is already in topological order (parents before children).
# Each _decide_* call assigns a random operator to that node AND registers its
# output column schema in prog.ctx[node.name].  You MUST decide every node
# before calling ExprFactory or ColumnRef, because they search prog.ctx.
for node in prog.dag.nodes:
    if len(node.parents) == 0:
        prog._decide_source_node(node)    # creates a random source table
    elif len(node.parents) == 1:
        prog._decide_unary_node(node)     # applies a random unary transform
    else:
        prog._decide_binary_node(node)    # applies a random binary transform

# After the loop: prog.ctx[n.name] holds the output column list for every node n.
sink = prog.dag.nodes[-1].name   # e.g. "Node_3"

## 2. Generate random expressions over the pipeline schema

from generator.expr.factory import ExprFactory
from generator.expr.columnref import ColumnRef
from error.Error import GenerationError

# ExprFactory builds a random composite expression of the requested return type(s).
# The type list passed to ExprFactory is the RETURN TYPE of the expression, not a
# column type filter.  Supported return types: "bool", "int", "string", "float",
# "double", "date", "timestamp", "array", "struct".
pred_expr = ExprFactory(["bool"]).get_expr(
    ctx=prog.ctx, from_tables=[n.name for n in prog.dag.nodes]
)
pred_code = pred_expr.emit_code()   # e.g. "F.col('x') > F.lit(3)"

# ColumnRef picks a single existing column of a given type.
# required_types filters the available columns by type:
#   primitives : "int", "string", "bool", "float", "double",
#                "date", "timestamp", "binary"
#   arrays     : "array", "array<int>", "array<float>", "array<double>",
#                "array<string>", "array<bool>", "array<any>"
#   structured : "struct"
#   pass None  : accept any column type
# You may list multiple types to accept any of them.
col = ColumnRef().decide_parameters(
    ctx=prog.ctx,
    from_tables=[n.name for n in prog.dag.nodes],
    required_types=["int", "double", "float"],
).emit_code()   # e.g. "F.col('amount')"

# pred_code and col are Python expression strings — embed in the generated script
# by interpolating the string directly:
#   script += f"df2 = {sink}.filter({pred_code})\n"
#   → df2 = Node_3.filter(F.col('x') > F.lit(3))

## 3. Emit the workload as code

startup    = prog.emit_startup_code()   # str: SparkSession creation + PySpark imports:
                                        #   from pyspark.sql.types import *   (IntegerType, etc. usable directly)
                                        #   from pyspark.sql import functions as F
                                        #   from pyspark.sql import Window as W
                                        #   spark_session = SparkSession.builder...getOrCreate()
                                        # The SparkSession is bound to `spark_session` (NOT `spark`).
                                        # The generated script must NOT repeat these imports.
                                        # Note: types module is NOT aliased as T — use IntegerType() not T.IntegerType()
body_lines = prog.emit_body_lines()     # List[str]: one line per node defining its DataFrame,
                                        # in topological order; executing them defines all
                                        # DataFrame variables up to `sink`
indented   = ["    " + ln for ln in body_lines]
# `indented` is the same body pre-indented by 4 spaces — paste it inside def blocks

If ExprFactory or ColumnRef raises GenerationError, let it propagate — the runner
will retry automatically.\
'''

_C3_INSTRUCTIONS = '''\
You have access to pbt-core's data-and-pipeline generation utilities (API below).
Implement a Python class named Impl with a single method:

class Impl:
    def get_program(self) -> str: ...

get_program() must return a complete, self-contained, executable Python string
that, when exec'd, tests the bag-relation property on a randomly generated Spark
workload and raises AssertionError if violated.

The property is about a bag-level relationship between the input and output of a
PySpark operator. Your test should generate a random workload, apply the operator,
and assert the expected bag relation holds.

Output ONLY the class definition. No explanation.\
'''


def c3_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C3_INSTRUCTIONS}\n\n"
        f"--- pbt-core BASE API ---\n{_C3_API}\n-------------------------"
    )
