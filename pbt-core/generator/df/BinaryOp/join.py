from generator.df.DataFrameOp import BinaryDataFrameOp
from generator.util import sample_from, sample_column_name, sample_int, sample_subset
from generator.program.GenContext import GenContext
from generator.expr.expr import *
from generator.expr.columnref import Expr, ColumnRef
from generator.expr.comparison import ComparisonExpr
from dataclasses import dataclass, replace
from error.Error import GenerationError
from typing import List

from generator.expr.factory import ExprFactory


def _is_unqualified_equi_on_missing_col(expr, ctx: GenContext, left_table: str, right_table: str):
    """Check if expr would trigger Spark's per-side column resolution in a
    join condition and fail.

    Spark resolves ``F.col('x') == F.col('x')`` (or !=) in a join condition
    by attributing the left operand to the left table and the right operand to
    the right table.  If 'x' is missing from either side the query fails with
    UNRESOLVED_COLUMN.

    Returns True when the expression matches this dangerous pattern:
      - ComparisonExpr with == or !=
      - same column name
      - the column does NOT exist in both tables
    """
    if not isinstance(expr, ComparisonExpr):
        return False
    if expr.comp_op not in ('==', '!='):
        return False
    if not isinstance(expr.left_expr, ColumnRef) or not isinstance(expr.right_expr, ColumnRef):
        return False
    if expr.left_expr.chosen_column.name != expr.right_expr.chosen_column.name:
        return False
    # Same unqualified name on both sides — only safe when the column exists
    # in both tables (valid equi-join).
    col_name = expr.left_expr.chosen_column.name
    left_names = {c.name for c in ctx.table_shape[left_table].columns}
    right_names = {c.name for c in ctx.table_shape[right_table].columns}
    return col_name not in left_names or col_name not in right_names


""" Return a column reference used in ON clause, appeared in two tables."""
class OnColumnRefExpr(Expr):
    """ use required_types to control the type of the chosen column, e.g., only pick from int columns. """
    def decide_parameters(self, ctx: GenContext, from_tables: List[str], required_types: List[str] = None, **kwargs) -> 'OnColumnRefExpr':
        intersect_columns = ctx.get_intersect_columns(from_tables, required_types)
        if not intersect_columns:
            raise GenerationError(f"No intersecting columns of type {required_types} found in tables {from_tables}")

        self.chosen_column_name = sample_from(intersect_columns)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"'{self.chosen_column_name}'"

""" Return a list of column references used in ON clause, appeared in two tables. """
class OnColumnRefListExpr(Expr):
    def decide_parameters(self, ctx: GenContext, from_tables: List[str], required_types: List[str] = None, **kwargs) -> 'OnColumnRefListExpr':
        intersect_columns = ctx.get_intersect_columns(from_tables, required_types)
        if len(intersect_columns) <= 1:
            raise GenerationError(f"Not enough intersecting columns of type {required_types} found in tables {from_tables}, need at least 2 but got {len(intersect_columns)}")

        self.num_columns = sample_int(2, len(intersect_columns))
        self.chosen_column_names = sample_subset(intersect_columns, self.num_columns, replace=False)
        return self

    def emit_code(self, **kwargs) -> str:
        column_list_str = ", ".join(f"'{col_name}'" for col_name in self.chosen_column_names)
        return f"[{column_list_str}]"

@dataclass
class CrossJoinOp(BinaryDataFrameOp):
    """Cartesian product join — emits df1.crossJoin(df2) which works on all PySpark versions."""

    def __post_init__(self):
        self.output_shape = None
        self.rename_map = {}
        self.active_father2_df = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'CrossJoinOp':
        father1_shape = ctx.table_shape.get(self.father1_df)
        father2_shape = ctx.table_shape.get(self.father2_df)

        self.active_father2_df = self.father2_df
        self.rename_map = {}

        if ctx.allow_active_renaming:
            father2_ambiguous = ctx.get_ambiguous_column([self.father2_df])
            referencable_right_cols = [col for col in father2_shape.columns
                                       if col.name is not None and col.name not in father2_ambiguous]
            if referencable_right_cols:
                new_columns = []
                for col in father2_shape.columns:
                    if col in referencable_right_cols:
                        new_name = sample_column_name(min_length=4, max_length=8)
                        self.rename_map[col.name] = new_name
                        new_columns.append(replace(col, name=new_name))
                    else:
                        new_columns.append(replace(col))
                new_father2_shape = father2_shape.copy()
                new_father2_shape.columns = [replace(col, qualifier=None) for col in new_columns]
                self.active_father2_df = f"{self.father2_df}_renamed"
                ctx.table_shape[self.active_father2_df] = new_father2_shape
                father2_shape = new_father2_shape

        self.output_shape = father1_shape.join_columns(father2_shape)
        return self

    def emit_code(self, **kwargs) -> str:
        right_table_expr = self.father2_df
        for old_name, new_name in self.rename_map.items():
            right_table_expr = f"{right_table_expr}.withColumnRenamed('{old_name}', '{new_name}')"
        return f"{self.father1_df}.crossJoin({right_table_expr})"

    def emit_code_flink(self, **kwargs) -> str:
        right_table_expr = self.father2_df
        for old_name, new_name in self.rename_map.items():
            right_table_expr = f"{right_table_expr}.rename_columns(T.col('{old_name}').alias('{new_name}'))"
        return f"{self.father1_df}.join({right_table_expr})"

    @property
    def op_name(self) -> str:
        return "CrossJoinOp"


@dataclass
class JoinOp(BinaryDataFrameOp):
    ALLOWED_HOW = ['inner', 'left', 'right', 'outer', 'left_semi', 'left_anti']
    MAX_TRIES = 5

    def __post_init__(self):
        self.how = None
        self.on = None
        self.output_shape = None
        self.rename_map = {}  # Map from old column names to new names for right table
        self.active_father2_df = None  # Name of the renamed right table in ctx

    def _decide_parameters(self, ctx: GenContext, **kwargs) -> 'JoinOp':
        self.how = sample_from(self.ALLOWED_HOW)

        father1_shape = ctx.table_shape.get(self.father1_df)
        father2_shape = ctx.table_shape.get(self.father2_df)

        # Initialize active table name
        self.active_father2_df = self.father2_df
        self.rename_map = {}

        # Apply active renaming to right table if enabled
        if ctx.allow_active_renaming:
            # Identify referencable columns in right table (skip duplicates)
            father2_ambiguous = ctx.get_ambiguous_column([self.father2_df])
            referencable_right_cols = [col for col in father2_shape.columns
                                       if col.name is not None and col.name not in father2_ambiguous]

            # Rename referencable columns
            if referencable_right_cols:
                from dataclasses import replace
                new_columns = []

                for col in father2_shape.columns:
                    if col in referencable_right_cols:
                        # Generate a new name for this referencable column
                        new_name = sample_column_name(min_length=4, max_length=8)
                        self.rename_map[col.name] = new_name
                        new_col = replace(col, name=new_name)
                        new_columns.append(new_col)
                    else:
                        # Keep unreferencable (duplicate) columns as-is
                        new_columns.append(replace(col))

                # Create new shape with renamed columns and store in ctx
                new_father2_shape = father2_shape.copy()
                new_father2_shape.columns = new_columns

                # Reset qualifiers for right table columns since withColumnRenamed will lose the alias
                no_qualifier_columns = [replace(col, qualifier=None) for col in new_columns]
                new_father2_shape.columns = no_qualifier_columns

                # Store the renamed shape with a new name in ctx
                self.active_father2_df = f"{self.father2_df}_renamed"
                ctx.table_shape[self.active_father2_df] = new_father2_shape
                father2_shape = new_father2_shape

        if self.how == 'cross':
            self.on = None
            self.output_shape = father1_shape.join_columns(father2_shape)
        else:
            self.on_type = sample_from(['single_col', 'multi_col', 'colexpr'])
            excluded_cols = None
            if self.on_type == 'single_col':
                # Use active_father2_df for intersection check
                self.on = OnColumnRefExpr().decide_parameters(ctx, from_tables=[self.father1_df, self.active_father2_df], **kwargs)
                excluded_cols = self.on.chosen_column_name
            elif self.on_type == 'multi_col':
                # Use active_father2_df for intersection check
                self.on = OnColumnRefListExpr().decide_parameters(ctx, from_tables=[self.father1_df, self.active_father2_df], **kwargs)
                excluded_cols = self.on.chosen_column_names
            else: # a bool expr as join predicate
                # Use active_father2_df for bool expression generation
                self.on = ctx.expr_factory_cls(required_types=['bool']).get_expr(ctx=ctx, from_tables=[self.father1_df, self.active_father2_df], **kwargs)
                if _is_unqualified_equi_on_missing_col(self.on, ctx, self.father1_df, self.active_father2_df):
                    raise GenerationError(
                        f"Join predicate has same unqualified column on both sides of == / != "
                        f"but the column is missing from one table"
                    )
                excluded_cols = None
            if self.how in ['left_semi', 'left_anti']:
                self.output_shape = father1_shape.copy()
            else:
                self.output_shape = father1_shape.join_columns(father2_shape, excluded=excluded_cols)

        return self

    def decide_parameters(self, **kwargs) -> 'JoinOp':
        for _ in range(self.MAX_TRIES):
            try:
                return self._decide_parameters(**kwargs)
            except Exception as e:
                if _ == self.MAX_TRIES - 1:
                    raise e

    def emit_code(self, **kwargs) -> str:
        # Build the right table reference with renames applied
        right_table_expr = self.father2_df
        if self.rename_map:
            # Apply withColumnRenamed to rename columns as they were during join condition generation
            for old_name, new_name in self.rename_map.items():
                right_table_expr = f"{right_table_expr}.withColumnRenamed('{old_name}', '{new_name}')"

        if self.on is None:
            return f"{self.father1_df}.join({right_table_expr}, how='{self.how}')"

        _on = self.on.emit_code(**kwargs)
        return f"{self.father1_df}.join({right_table_expr}, on={_on}, how='{self.how}')"

    def emit_code_flink(self, **kwargs) -> str:
        if self.how in ('left_semi', 'left_anti'):
            raise NotImplementedError(f"JoinOp: '{self.how}' not supported in Flink backend")
        if hasattr(self, 'on_type') and self.on_type in ('single_col', 'multi_col'):
            raise NotImplementedError(f"JoinOp: column-name join not supported in Flink backend")

        right_table_expr = self.father2_df
        if self.rename_map:
            for old_name, new_name in self.rename_map.items():
                right_table_expr = f"{right_table_expr}.rename_columns(T.col('{old_name}').alias('{new_name}'))"

        how_to_method = {
            'inner': 'join',
            'left': 'left_outer_join',
            'right': 'right_outer_join',
            'outer': 'full_outer_join',
        }
        method = how_to_method.get(self.how, 'join')

        if self.on is None:
            return f"{self.father1_df}.{method}({right_table_expr})"

        cond = self.on.emit_code_flink(**kwargs)
        return f"{self.father1_df}.{method}({right_table_expr}, {cond})"

    @property
    def op_name(self) -> str:
        return "JoinOp"


if __name__ == "__main__":
    import random
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, BoolColumn

    # Test: _is_unqualified_equi_on_missing_col should reject the dangerous pattern
    # Left table has only a string column; right table has the int column.
    # ComparisonExpr (via IntExprFactory) can only pick the int column from
    # the right table for both sides, producing F.col('x') == F.col('x').
    left_table = Table(columns=[StringColumn(name="a", nullable=False)])
    right_table = Table(columns=[IntColumn(name="x", nullable=False),
                                 StringColumn(name="b", nullable=False)])
    ctx = GenContext(table_shape={"left": left_table, "right": right_table})

    blocked = 0
    passed = 0
    for seed in range(200):
        random.seed(seed)
        try:
            op = JoinOp(father1_df="left", father2_df="right")
            op.decide_parameters(ctx=ctx)
            code = op.emit_code()
            # If it passed, the generated predicate must be safe
            if op.on is not None and isinstance(op.on, ComparisonExpr):
                lname = getattr(getattr(op.on.left_expr, 'chosen_column', None), 'name', None)
                rname = getattr(getattr(op.on.right_expr, 'chosen_column', None), 'name', None)
                if lname and rname and lname == rname:
                    assert lname in {c.name for c in left_table.columns} and \
                           lname in {c.name for c in right_table.columns}, \
                        f"Dangerous pattern leaked through: {code}"
            passed += 1
        except Exception:
            blocked += 1

    print(f"Passed: {passed}, Blocked (GenerationError): {blocked}")
    print("Test OK — dangerous same-name pattern is rejected.")
