from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.expr.factory import ExprFactory
from generator.expr.generatorFactory import GeneratorExprFactory
from generator.util import sample_int, sample_column_name, sample_from_with_weights
from dataclasses import dataclass, replace
from typing import List
from error.Error import GenerationError


@dataclass
class SelectOp(UnaryDataFrameOp):
    """Select expressions from a table.

    Generates 1-5 regular expressions, then optionally 0-2 generator expressions (explode).
    Generator probability: 0 (70%), 1 (20%), 2 (10%). Fails gracefully if no arrays.
    """
    def __post_init__(self):
        self.selected_exprs: List = []  # List of Expr objects (can be any type)
        self.output_shape = None
        self.column_aliases: List[str] = []  # List of aliases for each selected expression
        self.active_father_df = None  # Name of the aliased table in ctx

    def _multi_generator_version(self) -> str:
        """Minimum PySpark version that allows multiple generator (explode) functions per SELECT."""
        return "3.0"

    def _allow_multi_generator(self, ctx: GenContext) -> bool:
        """Return True if the target PySpark version supports multiple generators per SELECT."""
        if not ctx.pyspark_version or not ctx.pyspark_version[0].isdigit():
            return False  # non-Spark backend: skip generator expressions
        def _parse(v):
            parts = tuple(int(x) for x in v.split('.'))
            return parts + (0,) * (3 - len(parts))
        return _parse(ctx.pyspark_version) >= _parse(self._multi_generator_version())

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'SelectOp':
        table = ctx.table_shape.get(self.father_df)

        # Step 1: Select 1-5 regular expressions
        num_regular = sample_int(1, 5)
        for _ in range(num_regular):
            expr_factory = ctx.expr_factory_cls(required_types=['*'])
            expr = expr_factory.get_expr(ctx=ctx, from_tables=[self.father_df], **kwargs)
            self.selected_exprs.append(expr)

        # Step 2: Optionally add 0-2 generator expressions (70%/20%/10%)
        # PySpark < 3.0 only allows one generator (explode) per select clause
        if self._allow_multi_generator(ctx):
            num_generators = sample_from_with_weights([
                (0, 7),   # 70% probability
                (1, 2),   # 20% probability
                (2, 1),   # 10% probability
            ])
        else:
            num_generators = sample_from_with_weights([
                (0, 7),   # 70% probability
                (1, 3),   # 30% probability
            ])

        generator_factory = GeneratorExprFactory()
        for _ in range(num_generators):
            try:
                gen_expr = generator_factory.get_expr(ctx=ctx, from_tables=[self.father_df], **kwargs)
                self.selected_exprs.append(gen_expr)
            except GenerationError:
                # No array columns, skip
                pass

        # Create output shape with selected expressions' shapes
        new_columns = [replace(expr.shape, qualifier=None) for expr in self.selected_exprs]

        # Initialize
        self.active_father_df = self.father_df
        self.column_aliases = []

        # Apply active renaming (add aliases) if enabled
        if ctx.allow_active_renaming and new_columns:
            aliased_columns = []
            used_aliases = set()

            for col in new_columns:
                # Generate a unique alias for each selected column
                new_alias = sample_column_name(min_length=4, max_length=8)
                while new_alias in used_aliases:
                    new_alias = sample_column_name(min_length=4, max_length=8)
                used_aliases.add(new_alias)
                self.column_aliases.append(new_alias)

                # Set column shape with the new alias as name and null qualifier
                aliased_col = replace(col, name=new_alias, qualifier=None)
                aliased_columns.append(aliased_col)

            new_columns = aliased_columns

        self.output_shape = table.copy()
        self.output_shape.columns = new_columns
        return self

    def emit_code(self, **kwargs) -> str:
        col_exprs = [expr.emit_code(**kwargs) for expr in self.selected_exprs]

        # If aliases are set, apply alias to each column
        if self.column_aliases:
            aliased_exprs = []
            for col_expr, alias in zip(col_exprs, self.column_aliases):
                # Apply alias: expr.alias("alias_name")
                aliased_exprs.append(f"{col_expr}.alias('{alias}')")
            col_expr_str = ", ".join(aliased_exprs)
        else:
            col_expr_str = ", ".join(col_exprs)

        return f"{self.father_df}.select({col_expr_str})"

    def emit_code_flink(self, **kwargs) -> str:
        col_exprs = [expr.emit_code_flink(**kwargs) for expr in self.selected_exprs]

        if self.column_aliases:
            aliased_exprs = []
            for col_expr, alias in zip(col_exprs, self.column_aliases):
                aliased_exprs.append(f"({col_expr}).alias('{alias}')")
            col_expr_str = ", ".join(aliased_exprs)
        else:
            col_expr_str = ", ".join(col_exprs)

        return f"{self.father_df}.select({col_expr_str})"

    @property
    def op_name(self) -> str:
        return "SelectOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, FloatColumn

    columns = [
        IntColumn(name="id", nullable=False),
        StringColumn(name="name", nullable=False),
        FloatColumn(name="salary", nullable=True),
    ]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    select_op = SelectOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", select_op.emit_code())
    print("Number of Selected Expressions:", len(select_op.selected_exprs))
    print("Output Shape:", [(col.name, type(col).__name__) for col in select_op.output_shape.columns])
    print("Test OK")
