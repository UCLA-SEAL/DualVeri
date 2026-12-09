"""
CardRelProgram — Operator-Parameterized Cardinality Relations oracle (P7).

Property: For each operator op with cardinality relation CardRel_op:
    CardRel_op( |input|,  |op(input)| )

Usage:
    code = CardRelProgram().get_test(op='filter', dag_depth=3)
    code = CardRelProgram().get_test(op_spec=MyFilterSpec())
"""

from dataclasses import dataclass
from typing import Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.data.data import Data
from generator.util import sample_from
from error.Error import GenerationError

import pbt.Spark.OpRel.ops   # noqa: F401 — populates CARD_REGISTRY
from pbt.Spark.OpRel.OpSpec import (
    OperatorSpec, CARD_REGISTRY, ALL_OP_NAMES, make_op_spec,
)


@dataclass
class CardRelProgram(Program):
    """Program subclass that generates a complete CardRel (P7) property-based test."""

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
        mode: str = 'count',
        op_spec: Optional[OperatorSpec] = None,
    ) -> str:
        """Generate a complete CardRel test as an executable Python string.

        Args:
            op:       Operator name (see CARD_REGISTRY keys) or None for random.
            dag_depth: Depth of the base DAG (2–4).
            mode:     Always 'count' for P7; kept for compatibility.
            op_spec:  Optional OperatorSpec instance; bypasses CARD_REGISTRY when provided.

        Returns:
            Complete Python code ready to be exec'd or written to a file.
        """
        if op_spec is not None:
            spec = op_spec
        elif op is None:
            spec = make_op_spec(sample_from(ALL_OP_NAMES))
        elif op in CARD_REGISTRY:
            spec = make_op_spec(op)
        else:
            raise GenerationError(
                f"CardRel: unknown op '{op}'. Available: {ALL_OP_NAMES}"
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
        parts.extend(spec.emit_count_check(sink_name, indented, q2_expr))
        return "\n".join(parts)


if __name__ == "__main__":
    import random
    random.seed(42)
    for op in ALL_OP_NAMES:
        random.seed(42)
        try:
            code = CardRelProgram().get_test(op=op)
            print(f"{op}: {len(code)} chars  OK")
        except Exception as e:
            print(f"{op}: ERROR {e}")
