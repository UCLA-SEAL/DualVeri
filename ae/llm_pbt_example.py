import os

os.environ.setdefault("SPARK_LOCAL_IP", "127.0.0.1")

from hypothesis import given, settings, strategies as st
from pyspark.sql import SparkSession
from pyspark.sql.functions import col, lit
from pyspark.sql.types import BooleanType, IntegerType, StringType, StructField, StructType


SCHEMA = StructType(
    [
        StructField("id", IntegerType(), nullable=True),
        StructField("x", IntegerType(), nullable=True),
        StructField("flag", BooleanType(), nullable=True),
        StructField("tag", StringType(), nullable=True),
    ]
)

small_string = st.one_of(
    st.none(),
    st.text(alphabet=st.sampled_from(list("abc")), min_size=0, max_size=5),
)

row_strategy = st.tuples(
    st.one_of(st.none(), st.integers(min_value=-1000, max_value=1000)),
    st.one_of(st.none(), st.integers(min_value=-1000, max_value=1000)),
    st.one_of(st.none(), st.booleans()),
    small_string,
)

rows_strategy = st.lists(row_strategy, min_size=0, max_size=50)

allowed_tags_strategy = st.lists(
    st.text(alphabet=st.sampled_from(list("abc")), min_size=0, max_size=5),
    min_size=0,
    max_size=5,
    unique=True,
)


def deterministic_predicate(threshold, allowed_tags, shape):
    if shape == 0:
        return col("x") >= lit(threshold)
    if shape == 1:
        return col("tag").isNull()
    if shape == 2:
        return col("flag") == lit(True)
    if shape == 3:
        return ((col("x") >= lit(threshold)) & (col("flag") == lit(True))) | col("tag").isNull()

    tag_allowed = col("tag").isin(*allowed_tags) if allowed_tags else lit(False)
    return tag_allowed | col("x").isNull() | (col("id").isNotNull() & (col("flag") == lit(False)))


@given(
    rows_a=rows_strategy,
    rows_b=rows_strategy,
    threshold=st.integers(min_value=-1000, max_value=1000),
    allowed_tags=allowed_tags_strategy,
    predicate_shape=st.integers(min_value=0, max_value=4),
)
@settings(max_examples=5, deadline=None)
def test_filter_distributes_over_union_with_sql_null_semantics(
    rows_a, rows_b, threshold, allowed_tags, predicate_shape
):
    spark = SparkSession.builder.master("local[*]").appName(
        "filter-distributes-over-union-property-test"
    ).getOrCreate()
    spark.sparkContext.setLogLevel("ERROR")

    df_a = spark.createDataFrame(rows_a, schema=SCHEMA)
    df_b = spark.createDataFrame(rows_b, schema=SCHEMA)

    predicate = deterministic_predicate(threshold, allowed_tags, predicate_shape)

    left = df_a.unionByName(df_b).filter(predicate)
    right = df_a.filter(predicate).unionByName(df_b.filter(predicate))

    left_minus_right = left.exceptAll(right)
    right_minus_left = right.exceptAll(left)

    lmr_count = left_minus_right.count()
    rml_count = right_minus_left.count()

    assert lmr_count == 0 and rml_count == 0, {
        "rows_a": rows_a,
        "rows_b": rows_b,
        "threshold": threshold,
        "allowed_tags": allowed_tags,
        "predicate_shape": predicate_shape,
        "left_minus_right_count": lmr_count,
        "right_minus_left_count": rml_count,
        "left_minus_right_rows": left_minus_right.collect(),
        "right_minus_left_rows": right_minus_left.collect(),
    }