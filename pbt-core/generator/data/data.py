from generator.shape import *
from generator.util import sample_int
from generator.program.GenContext import GenContext
from typing import List
from error.Error import *
from generator.shape import TableFactory

from pyspark.sql.types import (
    StructType, StructField,
    IntegerType, DoubleType, StringType,
    StructType, MapType
)

import logging

logging.basicConfig(level=logging.INFO)

@dataclass
class Data:
    num_rows_lower: int = 3
    num_rows_upper: int = 10
    table: Table = None
    def decide_parameters(self, ctx: GenContext = None, **kwargs) -> 'Data':
        self.num_rows = sample_int(self.num_rows_lower, self.num_rows_upper)
        self.data = [[col.sample_code(ctx=ctx, **kwargs) for col in self.table.columns] for _ in range(self.num_rows)]

        # Handle duplicate constraints: if duplicates not allowed, remove rows with duplicate column values
        if ctx and not ctx.allow_duplicates_per_column:
            seen_values_per_col = [set() for _ in self.table.columns]
            rows_to_keep = []

            for row in self.data:
                keep_row = True
                # Check if any column value in this row is a duplicate
                for col_idx, value in enumerate(row):
                    if value in seen_values_per_col[col_idx]:
                        keep_row = False
                        break
                    seen_values_per_col[col_idx].add(value)

                if keep_row:
                    rows_to_keep.append(row)

            self.data = rows_to_keep

        # self.data = [[col.sample() for col in self.table.columns] for _ in range(self.num_rows)]
        return self
    
    def emit_data_code(self, **kwargs) -> str:
        data_rows = []
        for row in self.data:
            data_rows.append(f"[{', '.join([entry for entry in row])}]")
        return f"[{', '.join(data_rows)}]"

    def store_parquet_data(self, parquet_path: str, ctx: GenContext, **kwargs) -> None:
        schema_code = self.table.emit_schema_code()
        schema = eval(f"{schema_code}")
        data_code = self.emit_data_code(**kwargs)
        data = eval(f"{data_code}")

        session = ctx.get_spark_session()
        df = session.createDataFrame(data, schema=schema)
        df.write.mode('overwrite').parquet(parquet_path)
        return None

    
class DataFactory:
    def get_data(self, table: Table, **kwargs) -> Data:
        return Data(table=table).decide_parameters(**kwargs)
    

if __name__ == "__main__":
    import random
    random.seed(42)
    table = TableFactory().get_table()
    data = DataFactory().get_data(table=table)
    ctx = GenContext(table_shape=dict(),)

    data.store_parquet_data(parquet_path="/tmp/abc.parquet", ctx=ctx)

    spark_session = ctx.get_spark_session()
    df = spark_session.read.parquet("/tmp/abc.parquet")
    df.show()