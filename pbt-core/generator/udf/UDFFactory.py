"""UDFFactory: weighted sampler for scalar UDF expressions."""

from generator.udf.ScalarUDFs import (
    UDFAbsInt, UDFSquareInt, UDFNegateInt, UDFNegateDouble,
    UDFStrLen, UDFStrUpper, UDFStrLower, UDFStrReverse, UDFStrStrip,
    UDFIsEven, UDFIsPositive, UDFIsNull,
)
from generator.util import sample_from_with_weights
from error.Error import GenerationError
from typing import List


_UDF_WEIGHTED_CHOICES = [
    (UDFAbsInt,      1.0),
    (UDFSquareInt,   0.5),
    (UDFNegateInt,   0.5),
    (UDFNegateDouble,0.5),
    (UDFStrLen,      1.0),
    (UDFStrUpper,    1.0),
    (UDFStrLower,    1.0),
    (UDFStrReverse,  0.5),
    (UDFStrStrip,    0.5),
    (UDFIsEven,      0.5),
    (UDFIsPositive,  0.5),
    (UDFIsNull,      0.3),
]


class UDFFactory:
    MAX_TRIES: int = 10

    def get_expr(self, ctx, from_tables: List[str], **kwargs):
        last_err = None
        for _ in range(self.MAX_TRIES):
            cls = sample_from_with_weights(_UDF_WEIGHTED_CHOICES)
            try:
                return cls().decide_parameters(ctx=ctx, from_tables=from_tables, **kwargs)
            except GenerationError as e:
                last_err = e
        raise GenerationError(f"UDFFactory exhausted retries: {last_err}")


if __name__ == "__main__":
    import random
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, DoubleColumn

    random.seed(42)
    columns = [IntColumn(name="a"), StringColumn(name="b"), DoubleColumn(name="c")]
    ctx = GenContext(table_shape={"df1": Table(columns=columns)})
    factory = UDFFactory()
    for _ in range(5):
        expr = factory.get_expr(ctx=ctx, from_tables=["df1"])
        print(f"  {type(expr).__name__}: {expr.emit_code()}")
    print("UDFFactory OK")
