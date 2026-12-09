from generator.program.GenContext import GenContext
from generator.expr.expr import GeneratorExpr
from typing import Optional, TYPE_CHECKING
from dataclasses import replace

if TYPE_CHECKING:
    from generator.shape import Column


class ExplodeFunc(GeneratorExpr):
    """Explode array column into individual elements.

    Transforms an array column by creating one row per array element.
    The output column type is the element type of the input array.
    """

    def __init__(self):
        super().__init__()
        self.col = None

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'ExplodeFunc':
        # ExplodeFunc works on array columns
        # Select an array column from the available columns
        all_columns = ctx.get_all_referencable_columns(from_tables, required_types=['array'])

        if not all_columns:
            from error.Error import GenerationError
            raise GenerationError(f"No array columns found in tables {from_tables}")

        from generator.util import sample_from
        self.col = sample_from(all_columns)

        # Set shape to the element type of the array
        if hasattr(self.col, 'element_type'):
            # Keep the element type but without a name (will be assigned by select)
            self.shape = replace(self.col.element_type, name=None, qualifier=None)
        else:
            from error.Error import GenerationError
            raise GenerationError(f"Column {self.col.name} is not an array column")

        return self

    def emit_code(self, **kwargs) -> str:
        # Emit F.explode(F.col('array_col_name'))
        if self.col.name:
            return f"F.explode(F.col('{self.col.name}'))"
        else:
            return f"F.explode(F.col('{self.col}'))"
