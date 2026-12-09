"""LambdaVar: placeholder for the lambda parameter in HOF expressions.

The lambda parameter in PySpark HOF (transform/filter/exists/forall) is a
PySpark Column object. LambdaVar emits as the parameter name (e.g. '_x'),
which is then used to build Column API expressions like `_x > F.lit(5)`.
"""

from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from generator.shape import Column


@dataclass
class LambdaVar:
    param_name: str      # e.g. '_x'
    column_type: 'Column'  # element type of the array

    def emit_code(self) -> str:
        return self.param_name
