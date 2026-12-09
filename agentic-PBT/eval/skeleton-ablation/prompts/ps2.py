"""
PS2 (UDFRewrite) prompt builders — C1 / C2 / C3.

C1: LLM subclasses SimplePairedExpr (fill col_types, emit_udf_str, emit_pyspark_str).
C2 (NoTemp): LLM writes the whole test from scratch.
C3: LLM uses pbt-core base API; manually injects UDF vs native expressions.
"""
from .common import preamble, c2_suffix

# ── C1 skeleton ───────────────────────────────────────────────────────────────

_SIMPLE_PAIRED_EXPR_INTERFACE = '''\
class SimplePairedExpr:
    """
    Skeleton for a UDF ↔ native PySpark expression pair.

    SLOTS (class-level):
        col_types   : list[str]  Column types needed, e.g. ["string"] or ["int", "int"].
                                 Supported: "int", "float", "double", "string", "bool",
                                 "date", "timestamp".
        is_bool     : bool       True if the expression returns a boolean column.
        output_type : str        Output column type when it differs from col_types[0].
                                 E.g. col_types=["string"], output_type="int" for
                                 string→int functions. Leave "" to inherit col_types[0].
                                 Ignored when is_bool=True.

    METHODS TO IMPLEMENT:
        emit_pyspark_str(self, *cols: str) -> str
            Return a native PySpark column expression string.
            Each `col` argument is an expression like "F.col('price')" — embed directly.

        emit_udf_str(self, *cols: str) -> str
            Return a Python-UDF column expression string.
            Must apply the UDF to the column(s): end with `(col)` or `(col1, col2, ...)`.

    OPTIONAL OVERRIDE:
        decide_constants(self) -> None
            Sample random constants (e.g. self._n = sample_int(1, 10)).
            Called automatically before emit_* methods.

    The framework automatically:
      1. Generates a random multi-stage Spark workload.
      2. Resolves one ColumnRef per entry in col_types and sets self.shape.
      3. Q1: applies emit_python_udf() (which calls emit_udf_str) at a chosen node.
         Q2: applies emit_pyspark_expr() (which calls emit_pyspark_str) at that node.
      4. Propagates both pipelines to the sink and asserts equal results.
    Do NOT override decide_parameters() — it is handled by the framework.
    """
    col_types:   list = ["int"]
    is_bool:     bool = False
    output_type: str  = ""

    def decide_constants(self): pass
    def emit_pyspark_str(self, *cols: str) -> str: raise NotImplementedError
    def emit_udf_str(self,     *cols: str) -> str: raise NotImplementedError


# ── EXAMPLE: DateDayOfWeekIsoRemap ────────────────────────────────────────────

class DateDayOfWeekIsoRemapSPE(SimplePairedExpr):
    """(isoweekday() % 7) + 1  ≡  F.dayofweek(col)"""
    col_types   = ["date"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: (x.isoweekday() % 7) + 1 if x is not None else None,"
            f" IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.dayofweek({col})"
'''

_C1_INSTRUCTIONS = '''\
Implement the property by subclassing SimplePairedExpr (defined below).
Set col_types to the required input column type(s).
Set output_type if the output type differs from col_types[0] (e.g. string→int).
Set is_bool = True if the expression returns a boolean column.
Implement emit_pyspark_str and emit_udf_str — each receives resolved column
expression strings (like "F.col('x')") as positional arguments.
Do NOT override decide_parameters().

Output ONLY the subclass definition. No imports, no main block.
The class name must match the property name in the card.\
'''


def c1_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C1_INSTRUCTIONS}\n\n"
        f"--- SimplePairedExpr INTERFACE ---\n{_SIMPLE_PAIRED_EXPR_INTERFACE}\n----------------------------------"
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
prog.dag = BinaryTreeDAGGen(depth=4).sample_dag()

# prog.dag.nodes is already in topological order (parents before children).
# Each _decide_* call assigns a random operator to that node AND registers its
# output column schema in prog.ctx[node.name].  You MUST decide every node
# before calling ColumnRef, because ColumnRef searches prog.ctx.
for node in prog.dag.nodes:
    if len(node.parents) == 0:
        prog._decide_source_node(node)    # creates a random source table
    elif len(node.parents) == 1:
        prog._decide_unary_node(node)     # applies a random unary transform
    else:
        prog._decide_binary_node(node)    # applies a random binary transform

# After the loop: prog.ctx[n.name] holds the output column list for every node n.
sink = prog.dag.nodes[-1].name

## 2. Find a date column anywhere in the pipeline

from generator.expr.columnref import ColumnRef
from error.Error import GenerationError

# required_types filters by column type; pass None to accept any column.
# Supported type strings:
#   primitives : "int", "string", "bool", "float", "double",
#                "date", "timestamp", "binary"
#   arrays     : "array"          — any array column
#                "array<int>", "array<float>", "array<double>",
#                "array<string>", "array<bool>", "array<any>"
#   structured : "struct"
# You may list multiple types to accept any of them:
#   required_types=["int", "double"]

# Pass all node names to search across the whole pipeline at once.
# ColumnRef picks the first matching column it finds in prog.ctx.
col = ColumnRef().decide_parameters(
    ctx=prog.ctx,
    from_tables=[n.name for n in prog.dag.nodes],
    required_types=["date"],
).emit_code()
# col is a Python expression string, e.g. "F.col('event_date')"
# Embed it in the generated script by interpolating the string directly:
#   script += f"df = df.withColumn('_v', {col})\n"
#   → df = df.withColumn('_v', F.col('event_date'))

## 3. Emit the workload as code

startup    = prog.emit_startup_code()   # str: SparkSession creation + PySpark imports:
                                        #   from pyspark.sql.types import *   (IntegerType, etc. usable directly)
                                        #   from pyspark.sql import functions as F
                                        #   from pyspark.sql import Window as W
                                        #   spark_session = SparkSession.builder...getOrCreate()
                                        # The SparkSession is bound to `spark_session` (NOT `spark`).
                                        # The generated script must NOT repeat these imports.
body_lines = prog.emit_body_lines()     # List[str]: one line per node defining its DataFrame,
                                        # in topological order; executing them defines all
                                        # DataFrame variables up to `sink`

If ColumnRef raises GenerationError, let it propagate — the runner will retry.\
'''

_C3_INSTRUCTIONS = '''\
You have access to pbt-core's data-and-pipeline generation utilities (API below).
Implement a Python class named Impl with a single method:

class Impl:
    def get_program(self) -> str: ...

get_program() must return a complete, self-contained, executable Python string
that, when exec'd, tests the property on a randomly generated Spark workload and
raises AssertionError if violated.

The property tests that a Python UDF and its native PySpark equivalent produce
identical results on the same input data. Use pbt-core to generate a random Spark
workload and data. Run two versions of the computation on the same data — one using
the UDF, one using the native function — and assert their outputs agree.

Output ONLY the class definition. No explanation.\
'''


def c3_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C3_INSTRUCTIONS}\n\n"
        f"--- pbt-core API ---\n{_C3_API}\n--------------------"
    )
