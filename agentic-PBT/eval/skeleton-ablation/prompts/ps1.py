"""
PS1 (HOERewrite) prompt builders — C1 / C2 / C3.

C1: LLM subclasses HOEPair (fill emit_lhs / emit_rhs / element_type / result_kind).
C2 (NoTemp): LLM writes the whole test from scratch.
C3: LLM uses pbt-core base API to build data + pipeline, then manually injects
    the HOE expressions.
"""
from .common import preamble, c2_suffix

# ── C1 skeleton ───────────────────────────────────────────────────────────────

_HOE_PAIR_INTERFACE = '''\
class HOEPair:
    """
    Base class for a higher-order expression equivalence pair.

    SLOTS (class-level):
        min_version  : str  Minimum PySpark version (default "3.1")
        element_type : str  Element type of the array column _arr:
                            'int' | 'float' | 'double' | 'string' | 'bool' | 'any'
                            'any' lets the framework pick a random primitive type.
                            Default 'any'.
        result_kind  : str  Return type of lhs/rhs: 'bool', 'int', or 'array'

    METHODS TO IMPLEMENT:
        emit_lhs() -> str   PySpark Column expression string for the left-hand side
        emit_rhs() -> str   PySpark Column expression string for the right-hand side

    OPTIONAL OVERRIDE:
        decide_parameters() -> HOEPair
            Sample random constants with sample_int(lo, hi) / sample_from([...]).
            Must return self.

    Both expressions operate on F.col('_arr'), the array column injected by the
    framework at a random intermediate node in the workload pipeline.
    Use the constant ARR = "F.col('_arr')" in your expressions.
    """
    min_version:  str = "3.1"
    element_type: str = "any"   # framework finds an array col of this type
    result_kind:  str = "bool"  # 'bool' | 'int' | 'array'

    def decide_parameters(self) -> 'HOEPair': return self
    def emit_lhs(self) -> str: raise NotImplementedError
    def emit_rhs(self) -> str: raise NotImplementedError


ARR = "F.col('_arr')"   # reference the injected array column in your expressions


# ── EXAMPLE: SizeTransform ────────────────────────────────────────────────────

class SizeTransformPair(HOEPair):
    """size(transform(arr, x→x+a)) ≡ size(arr)"""
    element_type = 'int'
    result_kind  = 'int'

    def decide_parameters(self):
        self._a = sample_int(1, 5)
        return self

    def emit_lhs(self):
        return f"F.size(F.transform({ARR}, lambda _x: _x + F.lit({self._a})))"

    def emit_rhs(self):
        return f"F.size({ARR})"
'''

_C1_INSTRUCTIONS = '''\
Implement the property by subclassing HOEPair (defined below).
Fill in element_type, result_kind, and the two emit_* methods.
Override decide_parameters() only if you need random constants (e.g. a threshold).

The framework (HOERewriteProgramV2) automatically:
  1. Generates a random Spark workload (multi-stage DAG).
  2. Picks a random intermediate node in the pipeline as the injection point.
  3. Finds a native array column of your declared element_type there.
  4. Renames it to _arr, then evaluates emit_lhs() and emit_rhs() as column _v.
  5. Propagates both versions through the rest of the pipeline and asserts
     that the two sinks are identical row-for-row.

Output ONLY the subclass definition. No imports, no main block.
The class name must match the property name in the card.\
'''


def c1_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C1_INSTRUCTIONS}\n\n"
        f"--- HOEPair INTERFACE ---\n{_HOE_PAIR_INTERFACE}\n-------------------------"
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
# before calling ColumnRef, because ColumnRef searches prog.ctx.
for node in prog.dag.nodes:
    if len(node.parents) == 0:
        prog._decide_source_node(node)    # creates a random source table
    elif len(node.parents) == 1:
        prog._decide_unary_node(node)     # applies a random unary transform
    else:
        prog._decide_binary_node(node)    # applies a random binary transform

# After the loop: prog.ctx[n.name] holds the output column list for every node n.
sink = prog.dag.nodes[-1].name   # e.g. "Node_3"

## 2. Find a column of the right type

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
    required_types=["array"],
).emit_code()
# col is a Python expression string, e.g. "F.col('px')"
# Embed it in the generated script by interpolating the string directly:
#   script += f"df = df.withColumn('_v', {col})\n"
#   → df = df.withColumn('_v', F.col('px'))

## 3. Emit the workload as code

startup = prog.emit_startup_code()   # str: SparkSession creation + PySpark imports:
                                     #   from pyspark.sql.types import *   (IntegerType, etc. usable directly)
                                     #   from pyspark.sql import functions as F
                                     #   from pyspark.sql import Window as W
                                     #   spark_session = SparkSession.builder...getOrCreate()
                                     # The SparkSession is bound to `spark_session` (NOT `spark`).
                                     # The generated script must NOT repeat these imports.
body    = prog.emit_body_lines()     # List[str]: one line per node defining its DataFrame,
                                     # in topological order; executing them in order
                                     # defines all DataFrame variables up to `sink`

If ColumnRef raises GenerationError (no column of the required type exists),
let it propagate — the runner will retry automatically.\
'''

_C3_INSTRUCTIONS = '''\
You have access to pbt-core's data-and-pipeline generation utilities (API below).
Implement a Python class named Impl with a single method:

class Impl:
    def get_program(self) -> str: ...

get_program() must return a complete, self-contained, executable Python string
that, when exec'd, tests the property on a randomly generated Spark workload and
raises AssertionError if violated.

The property asserts that two array expressions are semantically equivalent on any
input. Use pbt-core to generate a random Spark workload and data. Find a suitable
column in the pipeline, evaluate both expressions on the same data, and assert they
produce identical results for every row.

Output ONLY the class definition. No explanation.\
'''


def c3_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C3_INSTRUCTIONS}\n\n"
        f"--- pbt-core API ---\n{_C3_API}\n--------------------"
    )
