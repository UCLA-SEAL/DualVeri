from typing import List, Optional, Tuple
from generator.program.GenContext import GenContext
from generator.shape import Column
from generator.util import sample_bool, sample_from, sample_biased_bool
from error.Error import GenerationError
from generator.expr.expr import Expr

from dataclasses import replace


"""Return a reference to a column of an (optional) type."""
class ColumnRef(Expr):

    def __post_init__(self):
        self.chosen_column: Optional[Column] = None
        self.use_qualifier: Optional[bool] = None
        self.shape: Optional[Column] = None  # Set to the shape of the chosen column (without qualifier) in decide_parameters
        self.struct_field_name: Optional[str] = None  # Set when referencing a struct sub-field
        self.struct_parent_col: Optional[Column] = None  # Parent StructColumn (only when struct_field_name is set)

    def _decide_use_qualifier(self, ctx: GenContext, from_tables: list) -> bool:
        ambiguous_columns = ctx.get_ambiguous_column(from_tables)
        is_referencable_with_qualifier = self.chosen_column.is_referencable_with_qualifier(ambiguous_columns)
        is_referencable_without_qualifier = self.chosen_column.is_referencable_without_qualifier(ambiguous_columns)

        if not is_referencable_with_qualifier and not is_referencable_without_qualifier:
            raise GenerationError(f"Chosen column {self.chosen_column.name} is ambiguous in tables {from_tables}")
        if is_referencable_with_qualifier and is_referencable_without_qualifier:
            self.use_qualifier = sample_bool()
        else:
            self.use_qualifier = (
                True if is_referencable_with_qualifier else False
            )

        return self.use_qualifier

    def _collect_struct_field_candidates(
        self,
        ctx: GenContext,
        from_tables: list,
        required_types: Optional[List[str]],
        ambiguous_columns: list,
    ) -> List[Tuple[Column, str, Column]]:
        """Return (struct_col, field_name, field_col) tuples that are safely referencable.

        A struct field 'struct_col.field' is referencable without qualifier if
        the path 'struct_col.field' is NOT ambiguous.
        It is referencable with qualifier if 'qualifier.struct_col.field' is NOT ambiguous.
        At least one of the two must hold.
        """
        from generator.shape import StructColumn
        candidates = []
        for table in from_tables:
            if table not in ctx.table_shape:
                continue
            for col in ctx.table_shape[table].columns:
                if not isinstance(col, StructColumn) or not col.fields or col.name is None:
                    continue
                for field_name, field_col in col.fields.items():
                    if required_types is not None and field_col.type not in required_types:
                        continue
                    path_no_q = f"{col.name}.{field_name}"
                    path_with_q = (f"{col.qualifier}.{col.name}.{field_name}"
                                   if col.qualifier else None)
                    can_no_q = path_no_q not in ambiguous_columns
                    can_with_q = path_with_q is not None and path_with_q not in ambiguous_columns
                    if can_no_q or can_with_q:
                        candidates.append((col, field_name, field_col))
        return candidates

    def decide_parameters(self, ctx: GenContext, from_tables: list, required_types: List[str] = None, **kwargs) -> 'ColumnRef':
        from generator.shape import StructColumn

        # Get all referencable top-level columns
        all_columns = ctx.get_all_referencable_columns(from_tables, required_types)

        # Also collect referencable struct fields
        ambiguous_columns = ctx.get_ambiguous_column(from_tables)
        struct_field_candidates = self._collect_struct_field_candidates(
            ctx, from_tables, required_types, ambiguous_columns
        )

        if not all_columns and not struct_field_candidates:
            raise GenerationError(f"No columns of type {required_types} found in tables {from_tables}")

        # Build weighted pool: top-level cols (weight 1 each) + struct fields (weight 0.4 each)
        # represented as (kind, payload): kind='col' or kind='field'
        pool: List[Tuple[str, any]] = (
            [('col', c) for c in all_columns] +
            [('field', t) for t in struct_field_candidates]
        )
        weights = (
            [1.0] * len(all_columns) +
            [0.4] * len(struct_field_candidates)
        )

        from generator.util import sample_from_with_weights
        kind, payload = sample_from_with_weights(list(zip(pool, weights)))

        if kind == 'col':
            self.chosen_column = payload
            self.struct_field_name = None
            self._decide_use_qualifier(ctx, from_tables)
            self.shape = replace(self.chosen_column, qualifier=None)
        else:
            # struct field: payload = (struct_col, field_name, field_col)
            struct_col, field_name, field_col = payload
            # chosen_column = leaf field (correct type semantics for callers like AggregateFunc)
            self.chosen_column = replace(field_col, name=field_name, qualifier=None)
            self.struct_field_name = field_name
            self.struct_parent_col = struct_col
            self.shape = replace(field_col, qualifier=None, name=None)

            # Decide whether to use qualifier for the struct column
            path_no_q = f"{struct_col.name}.{field_name}"
            path_with_q = (f"{struct_col.qualifier}.{struct_col.name}.{field_name}"
                           if struct_col.qualifier else None)
            can_no_q = path_no_q not in ambiguous_columns
            can_with_q = path_with_q is not None and path_with_q not in ambiguous_columns

            if can_no_q and can_with_q:
                self.use_qualifier = sample_bool()
            elif can_with_q:
                self.use_qualifier = True
            else:
                self.use_qualifier = False

        return self

    def emit_code(self, **kwargs) -> str:
        if self.struct_field_name is not None:
            # Struct field reference: qualifier.struct_col.field or struct_col.field
            # Use struct_parent_col for path building (has the struct name and qualifier)
            if self.use_qualifier and self.struct_parent_col.qualifier:
                path = f"{self.struct_parent_col.qualifier}.{self.struct_parent_col.name}.{self.struct_field_name}"
            else:
                path = f"{self.struct_parent_col.name}.{self.struct_field_name}"
            return f"F.col('{path}')"
        # Regular column reference
        if self.use_qualifier:
            return f"F.col('{self.chosen_column.qualifier}.{self.chosen_column.name}')"
        else:
            return f"F.col('{self.chosen_column.name}')"

    def emit_code_flink(self, **kwargs) -> str:
        if self.struct_field_name is not None:
            raise NotImplementedError("Struct field references not supported in Flink backend")
        if self.use_qualifier:
            return f"T.col('{self.chosen_column.qualifier}.{self.chosen_column.name}')"
        else:
            return f"T.col('{self.chosen_column.name}')"


if __name__ == "__main__":
    # Run as: python3 -m generator.expr.columnref
    import random
    import sys

    from generator.program.GenContext import GenContext
    from generator.shape import Table, StructColumn, IntColumn, StringColumn

    def _make_ctx():
        ctx = GenContext(table_shape={})
        ctx.allow_qualifier = False
        field_x = IntColumn(name=None, nullable=True)
        col_a = StructColumn(name='a', fields={'x': field_x}, nullable=True)
        col_b = StringColumn(name='b', nullable=True)
        ctx.table_shape['t'] = Table(columns=[col_a, col_b])
        return ctx

    errors = []

    # Test 1: required_types=['int'] must always resolve to a.x
    for seed in range(50):
        random.seed(seed)
        ctx = _make_ctx()
        ref = ColumnRef()
        ref.decide_parameters(ctx=ctx, from_tables=['t'], required_types=['int'])
        code = ref.emit_code()
        if code != "F.col('a.x')":
            errors.append(f"[seed={seed}] int required: expected F.col('a.x'), got {code}")

    # Test 2: required_types=['string'] must resolve to b (top-level)
    for seed in range(50):
        random.seed(seed)
        ctx = _make_ctx()
        ref = ColumnRef()
        ref.decide_parameters(ctx=ctx, from_tables=['t'], required_types=['string'])
        code = ref.emit_code()
        if code != "F.col('b')":
            errors.append(f"[seed={seed}] string required: expected F.col('b'), got {code}")

    # Test 3: no required_types → must not crash, must produce a valid F.col(...)
    for seed in range(50):
        random.seed(seed)
        ctx = _make_ctx()
        ref = ColumnRef()
        ref.decide_parameters(ctx=ctx, from_tables=['t'])
        code = ref.emit_code()
        if not code.startswith("F.col("):
            errors.append(f"[seed={seed}] no type constraint: unexpected emit: {code}")

    if errors:
        print(f"FAILED ({len(errors)} errors):")
        for e in errors:
            print(" ", e)
        sys.exit(1)
    else:
        print("All tests passed.")
