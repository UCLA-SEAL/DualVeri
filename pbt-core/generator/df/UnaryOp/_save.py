"""
This is an aux operation that rename columns to avoid name collision when saving to files.
"""
from generator.df.DataFrameOp import UnaryDataFrameOp
from dataclasses import dataclass
from generator.shape import Table

@dataclass
class _SaveOp(UnaryDataFrameOp):
    """
    Each column has a unique name after this operation.
    a column named "col" with alias "t1" will be renamed to "_t1_col_<idx>" when saving, where <idx> is a unique integer to avoid collision.
    """
    def decide_parameters(self, ctx, **kwargs) -> '_SaveOp':
        input_shape = ctx.table_shape.get(self.father_df)
        output_shape = Table(name=None, columns=[])
        self.renames = []
        for idx, column in enumerate(input_shape.columns):
            new_column = column.copy_with_new_name(
                new_name="_{}_{}_{}".format(column.qualifier, column.name, idx)
            )
            output_shape.columns.append(new_column)
            self.renames.append(new_column.name)
        return self

    def emit_code(self, **kwargs) -> str:
        new_names = ", ".join([f"'{new_name}'" for new_name in self.renames])
        return f"{self.father_df}.toDF({new_names})"
    
    @property
    def op_name(self) -> str:
        return "SaveOp"