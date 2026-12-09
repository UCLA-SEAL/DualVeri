"""CubeOp: extends GroupByAggOp, replacing .groupBy(...) with .cube(...).

Cube produces subtotal rows (all combinations of group-by keys) where missing
group-by keys are NULL — so group_by columns in the output are nullable=True.
"""

from dataclasses import dataclass, replace
from generator.df.UnaryOp.GroupByAgg import GroupByAggOp
from generator.program.GenContext import GenContext


@dataclass
class CubeOp(GroupByAggOp):

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'CubeOp':
        super().decide_parameters(ctx, **kwargs)
        # Make group_by columns nullable=True in output (NULL = aggregated subtotal row)
        new_columns = []
        for col in self.output_shape.columns:
            if col.name in self.group_by_columns:
                new_columns.append(replace(col, nullable=True))
            else:
                new_columns.append(col)
        self.output_shape.columns = new_columns
        return self

    def emit_code(self, **kwargs) -> str:
        quoted_cols = ", ".join(f"'{c}'" for c in self.group_by_columns)
        agg_code = self.agg_expr.emit_code(**kwargs)
        if self.agg_output_alias:
            agg_code = f"{agg_code}.alias('{self.agg_output_alias}')"
        return f"{self.father_df}.cube({quoted_cols}).agg({agg_code})"

    @property
    def op_name(self) -> str:
        return "CubeOp"


if __name__ == "__main__":
    import random
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    random.seed(42)
    columns = [IntColumn(name="id"), StringColumn(name="cat"), IntColumn(name="val")]
    ctx = GenContext(table_shape={"df1": Table(columns=columns)})
    op = CubeOp(father_df="df1").decide_parameters(ctx=ctx)
    print(op.emit_code())
    print("Output cols:", [(c.name, c.nullable) for c in op.output_shape.columns])
    print("CubeOp OK")
