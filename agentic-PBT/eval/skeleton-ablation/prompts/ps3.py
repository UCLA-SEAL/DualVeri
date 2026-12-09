"""
PS3 (AggDecomp) prompt builders — C1 / C2 / C3.

C1: LLM subclasses AggProperty (fill emit_global / emit_local_recombine / slots).
C2 (NoTemp): LLM writes the whole test from scratch.
C3: LLM uses pbt-core base API to build workload + ColumnRef for key/val.
"""
from .common import preamble, c2_suffix

# ── C1 skeleton ───────────────────────────────────────────────────────────────

_AGG_PROPERTY_INTERFACE = '''\
class AggProperty(ABC):
    min_version: str = "2.0"

    key_types:  List[str] = ['int', 'bool', 'string']   # grouping column types
    val_types:  List[str] = ['int', 'float', 'double']  # aggregation column types
    val2_types: List[str] = []   # second column types; empty = single-column agg

    # relation between global result and local+recombine result:
    #   "equal"   — global ≈ local  (1e-6 tolerance)
    #   "leq"     — global ≤ local
    #   "geq"     — global ≥ local
    #   "bounded" — local returns (lo, hi); assertion: lo ≤ global ≤ hi
    #   "custom"  — override emit_check() below
    relation: str = "equal"

    def emit_global(self, sink: str, key: str, val: str, val2=None) -> str:
        # Return a Python expression STRING — evaluated to a scalar in the generated script.
        # sink/key/val/val2 are variable name strings already defined in the generated script.
        # key and val are column expression strings (e.g. "F.col(\'city\')") automatically
        # selected based on key_types/val_types. Use them directly inside f-strings.
        # Example: return f"{sink}.agg(F.max({val}).alias(\'_r\')).collect()[0]._r"
        raise NotImplementedError

    def emit_local_recombine(self, sink: str, key: str, val: str, val2=None) -> str:
        # AggDecomp logic: group by key, aggregate within each group, recombine to scalar.
        # emit_global computes on the entire DataFrame; emit_local_recombine partitions by key.
        # Return a Python expression STRING — evaluated to a scalar (or (lo,hi) tuple).
        raise NotImplementedError

    # Override ONLY for relation="custom":
    def emit_check(self, q_global: str, q_local: str) -> List[str]:
        # q_global, q_local are VARIABLE NAME STRINGS in the generated script
        # (identifiers like "_q_global", "_q_local") — not the actual values.
        # Return a LIST OF CODE LINE STRINGS, each a Python statement, exec\'d in order.
        # Interpolate q_global/q_local into the strings to reference their runtime values.
        # Example:
        #   return [
        #       f"_parts = {q_local}",
        #       f"assert {q_global} is None or {q_global} in _parts, "
        #           f"f\'violated: {{repr({q_global})}} not in {{repr(_parts)}}\'",
        #   ]
        raise NotImplementedError


# ── EXAMPLE: Mean — bounded ────────────────────────────────────────────────────

class MeanProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "bounded"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.mean({val}).alias(\'_r\')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        # Returns (lo, hi): min and max of per-key means
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.mean({val}).alias(\'_m\'))"
            f".agg(F.min(F.col(\'_m\')).alias(\'_l\'), F.max(F.col(\'_m\')).alias(\'_r\'))"
            f".collect()[0])"
        )
'''

_C1_INSTRUCTIONS = '''\
Implement the property by subclassing AggProperty (defined below).
Fill in the class-level slots and the two abstract methods.
Override emit_check only when relation="custom".

AggDecomp logic:
- emit_global computes a scalar by aggregating the entire DataFrame in one pass.
- emit_local_recombine groups by a key column, aggregates within each group,
  then recombines those per-group results into a scalar (or (lo, hi) tuple).
- The framework compares these two scalars according to `relation`.

The arguments sink, key, val, val2 are variable name STRINGS already defined
in the generated script. key and val are column expression strings (e.g.
"F.col('city')") automatically selected based on key_types/val_types.
Use them directly inside f-strings.

Output ONLY the subclass definition. No imports, no main block.
The class name must match the property name in the card.\
'''


def c1_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C1_INSTRUCTIONS}\n\n"
        f"--- AggProperty INTERFACE ---\n{_AGG_PROPERTY_INTERFACE}\n-----------------------------"
    )


# ── C2 (NoTemp) ────────────────────────────────────────────────────────────────

def c2_prompt(card: str) -> str:
    return f"{preamble(card)}\n\n{c2_suffix()}"


# ── C3 pbt-core base API ──────────────────────────────────────────────────────

_C3_API = '''\
import sys
sys.path.insert(0, '<REPO_ROOT>/pbt-core')

## 1. Get a random Spark workload with data

from generator.program.program import Program
from generator.DAG.DAG import SingleSinkDAGGen
from generator.util import sample_int

prog = Program()
prog.decide_parameters(dag_gen=SingleSinkDAGGen(
    sample_int(1, 2), sample_int(1, 3), sample_int(0, 1)
))
# SingleSinkDAGGen(n_sources, n_unary_ops, n_binary_ops) — n_sources ≥ 1.
# decide_parameters builds the full DAG + random data schema.

sink = prog.dag.nodes[-1].name   # e.g. "Node_0" or "Source_0"

## 2. Get column references at the sink

# decide_parameters() has already built the full DAG and registered every node's
# output column schema in prog.ctx[node.name].  ColumnRef searches prog.ctx to
# find a column of the requested type at `from_tables`.
#
# required_types filters by column type; pass None to accept any column.
# Supported type strings:
#   primitives : "int", "string", "bool", "float", "double",
#                "date", "timestamp", "binary"
#   arrays     : "array", "array<int>", "array<float>", "array<double>",
#                "array<string>", "array<bool>", "array<any>"
#   structured : "struct"
# You may list multiple types to accept any of them:
#   required_types=["int", "double", "float"]
from generator.expr.columnref import ColumnRef
from error.Error import GenerationError

key_col = ColumnRef().decide_parameters(
    ctx=prog.ctx, from_tables=[sink], required_types=["int", "string", "bool"]
).emit_code()
# key_col is a Python expression string, e.g. "F.col('city')"

val_col = ColumnRef().decide_parameters(
    ctx=prog.ctx, from_tables=[sink], required_types=["int", "float", "double"]
).emit_code()
# val_col is a Python expression string, e.g. "F.col('amount')"

## 3. Emit the workload as code

startup = prog.emit_startup_code()   # str: SparkSession creation + PySpark imports:
                                     #   from pyspark.sql.types import *   (IntegerType, etc. usable directly)
                                     #   from pyspark.sql import functions as F
                                     #   from pyspark.sql import Window as W
                                     #   spark_session = SparkSession.builder...getOrCreate()
                                     # The SparkSession is bound to `spark_session` (NOT `spark`).
                                     # The generated script must NOT repeat these imports.
                                     # Note: types module is NOT aliased as T — use IntegerType() not T.IntegerType()
body    = prog.emit_body_lines()     # List[str]: one line per node defining its DataFrame,
                                     # in topological order; executing them defines all
                                     # DataFrame variables up to `sink`

# key_col and val_col are Python expression strings, e.g. "F.col('city')".
# Embed them in the generated script by interpolating directly:
#   script += f"_result = {sink}.agg(F.sum({val_col})).collect()[0][0]\n"
#   script += f"_grouped = {sink}.groupBy({key_col}).agg(F.sum({val_col}).alias('_s'))\n"

If ColumnRef raises GenerationError (no column of the required type at the sink),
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

This property holds for any input data and any upstream workload. Use the pbt-core
API below to randomly generate both data and the workload pipeline. The pipeline
must not depend on row ordering.

Output ONLY the class definition. No explanation.\
'''


def c3_prompt(card: str) -> str:
    return (
        f"{preamble(card)}\n\n"
        f"{_C3_INSTRUCTIONS}\n\n"
        f"--- pbt-core BASE API ---\n{_C3_API}\n-------------------------"
    )
