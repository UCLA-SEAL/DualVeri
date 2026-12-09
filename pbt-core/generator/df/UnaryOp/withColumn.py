from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.expr.factory import ExprFactory
from generator.expr.generatorFactory import GeneratorExprFactory
from generator.util import sample_column_name, sample_from, sample_biased_bool
from dataclasses import dataclass, replace

@dataclass
class WithColumnOp(UnaryDataFrameOp):
    """Add or replace a column with an expression.

    90% probability: use regular expression factory.
    10% probability: use generator expression factory (explode).
    """
    def __post_init__(self):
        self.column_name: str = None
        self.column_expr = None
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'WithColumnOp':
        table = ctx.table_shape.get(self.father_df)

        # Step 1: Generate expression (90% regular, 10% generator)
        use_generator = sample_biased_bool(true_prob=0.1)
        if use_generator:
            try:
                generator_factory = GeneratorExprFactory()
                self.column_expr = generator_factory.get_expr(ctx=ctx, from_tables=[self.father_df], **kwargs)
            except Exception:
                pass
        
        if self.column_expr is None:
            # Regular expression
            factory = ctx.expr_factory_cls(required_types=['*'])
            self.column_expr = factory.get_expr(ctx=ctx, from_tables=[self.father_df], **kwargs)

        # Step 2: Decide column name (95% new, 5% existing without ambiguity)
        referencable_columns = ctx.get_all_referencable_columns([self.father_df])
        ambiguous_columns = ctx.get_ambiguous_column([self.father_df])
        unambiguous_names = {col.name for col in referencable_columns if col.name is not None and col.name not in ambiguous_columns}

        if sample_biased_bool(true_prob=0.05) and unambiguous_names:
            # Replace existing column (5% probability)
            self.column_name = sample_from(list(unambiguous_names))
        else:
            # New column name (95% probability)
            self.column_name = sample_column_name(min_length=3, max_length=8)
            while self.column_name in unambiguous_names:
                self.column_name = sample_column_name(min_length=3, max_length=8)

        # Step 3: Build output shape using expression's shape
        output_col = replace(self.column_expr.shape, name=self.column_name, qualifier=None)

        if self.column_name in unambiguous_names:
            # Replace: replace the existing column with the same name, preserving order
            new_columns = [output_col if col.name == self.column_name else replace(col, qualifier=None) for col in table.columns]
        else:
            # Add: append to existing columns
            new_columns = [replace(col, qualifier=None) for col in table.columns]
            new_columns.append(output_col)

        self.output_shape = table.copy()
        self.output_shape.columns = new_columns
        return self

    def emit_code(self, **kwargs) -> str:
        col_expr_code = self.column_expr.emit_code(**kwargs)
        return f"{self.father_df}.withColumn('{self.column_name}', {col_expr_code})"

    def emit_code_flink(self, **kwargs) -> str:
        col_expr_code = self.column_expr.emit_code_flink(**kwargs)
        return f"{self.father_df}.add_or_replace_columns(({col_expr_code}).alias('{self.column_name}'))"

    @property
    def op_name(self) -> str:
        return "WithColumnOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn
    from generator.util import sample_from

    columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    with_col_op = WithColumnOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", with_col_op.emit_code())
    print("Column Name:", with_col_op.column_name)
    print("Output Shape:", [(col.name, type(col).__name__) for col in with_col_op.output_shape.columns])
    print("Test OK")
