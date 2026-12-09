"""
BagRelProgram — Operator-Parameterized Bag Relations oracle (P8).

Property: For each operator op with bag relation BagRel_op:
    BagRel_op( input_rows,  op(input_rows) )

Operators with supports_listing=False (crossJoin) are skipped automatically.

Usage:
    code = BagRelProgram().get_test(op='filter', dag_depth=3)
    code = BagRelProgram().get_test(op_spec=MyFilterSpec())
"""

from dataclasses import dataclass
from typing import Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.data.data import Data
from generator.util import sample_from
from error.Error import GenerationError, UnsupportedVersionError

import pbt.Spark.OpRel.ops   # noqa: F401 — populates BAG_REGISTRY
from pbt.Spark.OpRel.OpSpec import (
    OperatorSpec, BAG_REGISTRY, ALL_BAG_OP_NAMES, make_op_spec,
)


@dataclass
class BagRelProgram(Program):
    """Program subclass that generates a complete BagRel (P8) property-based test."""

    def _make_q2_expr(self) -> str:
        sink_shape = self.dag.nodes[-1].op.output_shape
        new_data = Data(table=sink_shape).decide_parameters(ctx=self.ctx)
        return (f"spark_session.createDataFrame("
                f"data={new_data.emit_data_code()}, "
                f"schema={sink_shape.emit_schema_code()})")

    def get_test(
        self,
        op: Optional[str] = None,
        dag_depth: int = 3,
        mode: str = 'listing',
        op_spec: Optional[OperatorSpec] = None,
    ) -> str:
        """Generate a complete BagRel test as an executable Python string.

        Args:
            op:       Operator name (see BAG_REGISTRY keys) or None for random.
            dag_depth: Depth of the base DAG (2–4).
            mode:     Always 'listing' for P8; kept for compatibility.
            op_spec:  Optional OperatorSpec instance; bypasses BAG_REGISTRY when provided.
                      If op_spec.supports_listing is False, raises GenerationError.

        Returns:
            Complete Python code ready to be exec'd or written to a file.
        """
        if op_spec is not None:
            spec = op_spec
            if not spec.supports_listing:
                raise GenerationError(
                    f"BagRel: op_spec '{spec.op_name}' has supports_listing=False"
                )
        elif op is None:
            spec = make_op_spec(sample_from(ALL_BAG_OP_NAMES))
        elif op in BAG_REGISTRY:
            spec = BAG_REGISTRY[op]()
        else:
            raise GenerationError(
                f"BagRel: unknown op '{op}'. Available: {ALL_BAG_OP_NAMES}"
            )

        self.decide_parameters(dag_gen=BinaryTreeDAGGen(depth=dag_depth))
        sink_name  = self.dag.nodes[-1].name
        body_lines = self.emit_body_lines()
        indented   = ["    " + line for line in body_lines]

        spec.decide_parameters(
            ctx=self.ctx,
            sink_name=sink_name,
            dag_nodes=self.dag.nodes,
        )

        q2_expr = self._make_q2_expr() if spec.is_binary else ""

        parts = [self.emit_startup_code(), ""]
        parts.extend(spec.emit_listing_check(sink_name, indented, q2_expr))
        return "\n".join(parts)


if __name__ == "__main__":
    import random
    random.seed(42)
    for op in ALL_BAG_OP_NAMES:
        random.seed(42)
        try:
            code = BagRelProgram().get_test(op=op)
            print(f"{op}: {len(code)} chars  OK")
        except Exception as e:
            print(f"{op}: ERROR {e}")
