# Aggregation Functions - Consolidated

from dataclasses import dataclass, replace
from typing import List

from generator.function.function import Function
from generator.program.GenContext import GenContext
from generator.expr.columnref import ColumnRef
from generator.shape import Column, IntColumn, StringColumn, DoubleColumn, ArrayColumn
from generator.util import sample_from, sample_bool, sample_int, sample_string, sample_float, sample_from_with_weights, sample_subset
from error.Error import GenerationError, UnsupportedVersionError

class AggregationFunc(Function):
    pass

class AnyValue(AggregationFunc):
    @property
    def version(self) -> str: return "3.5"

    def __post_init__(self):
        self.ref_column = None
        self.ignorenulls = False
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "AnyValue":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ignorenulls = sample_bool()

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        ignore_nulls_str = ", ignoreNulls=True" if self.ignorenulls else ""
        return f"F.any_value({self.ref_column.emit_code()}{ignore_nulls_str})"


class ApproxCountDistinct(AggregationFunc):
    @property
    def version(self) -> str: return "2.1"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "ApproxCountDistinct":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.rsd = sample_from([0.05, 0.1, 0.2, 0.4, 0.8])

        self.output_column = IntColumn(name=None) # TODO: should be LongColumn
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.approx_count_distinct({self.ref_column.emit_code()}, rsd={self.rsd})"


class ApproxPercentile(AggregationFunc):
    @property
    def version(self) -> str: return "3.1"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "ApproxPercentile":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)
        self.percentage = sample_from([0.01, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.99])
        self.accuracy = sample_from([2, 5, 10, 100, 1000, 10000, 100000, 1000000, 10000000])

        self.output_column = DoubleColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.approx_percentile({self.ref_column.emit_code()}, percentage={self.percentage}, accuracy={self.accuracy})"


class AVG(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "AVG":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.avg({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).avg"


class BitAnd(AggregationFunc):
    @property
    def version(self) -> str: return "3.0"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "BitAnd":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.bit_and({self.ref_column.emit_code()})"


class BitOr(AggregationFunc):
    @property
    def version(self) -> str: return "3.0"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "BitOr":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.bit_or({self.ref_column.emit_code()})"


class BitXor(AggregationFunc):
    @property
    def version(self) -> str: return "3.0"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "BitXor":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.bit_xor({self.ref_column.emit_code()})"


class BoolAnd(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "BoolAnd":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["bool"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.bool_and({self.ref_column.emit_code()})"


class BoolOr(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "BoolOr":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["bool"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.bool_or({self.ref_column.emit_code()})"


class CollectList(AggregationFunc):
    @property
    def version(self) -> str: return "2.0"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "CollectList":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)

        self.output_column = ArrayColumn(
            element_type=replace(self.ref_column.chosen_column, name=None, qualifier=None)
        )
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.collect_list({self.ref_column.emit_code()})"


class CollectSet(AggregationFunc):
    @property
    def version(self) -> str: return "2.0"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "CollectSet":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)

        self.output_column = ArrayColumn(
            element_type=replace(self.ref_column.chosen_column, name=None, qualifier=None)
        )
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.collect_set({self.ref_column.emit_code()})"



class Count(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None
        self.use_star = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Count":
        self.use_star = sample_bool()

        if self.use_star:
            self.ref_column = None
        else:
            self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)

        self.output_column = IntColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        if self.use_star:
            return "F.count('*')"
        else:
            return f"F.count({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        if self.use_star:
            return "T.lit(1).count"
        else:
            return f"({self.ref_column.emit_code_flink()}).count"


class CountDistinct(AggregationFunc):
    @property
    def version(self) -> str: return "3.2"

    def __post_init__(self):
        self.ref_column = None
        self.ref_columns = None
        self.output_column: Column = None
        self.ref_type = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Count":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_type = sample_from(['single', 'multi'])

        if self.ref_type == 'single':
            self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        else:
            all_columns = ctx.get_all_referencable_columns([base_df])
            if not all_columns:
                raise GenerationError(f"No referencable columns found in {base_df}")
            k = sample_int(1, len(all_columns))
            self.ref_columns = sample_subset(all_columns, k=k)

        self.output_column = IntColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        if self.ref_type == 'single':
            return f"F.count_distinct({self.ref_column.emit_code()})"
        else:
            cols_code = ", ".join([f"F.col('{col.emit_reference_code()}')" for col in self.ref_columns])
            return f"F.count_distinct({cols_code})"


class CountIf(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "CountIf":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=['bool'], **kwargs)

        self.output_column = IntColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.count_if({self.ref_column.emit_code()})"


class CovarPop(AggregationFunc):
    @property
    def version(self) -> str: return "2.0"

    def __post_init__(self):
        self.ref_column_1 = None
        self.ref_column_2 = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "CovarPop":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column_1 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)
        self.ref_column_2 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.covar_pop({self.ref_column_1.emit_code()}, {self.ref_column_2.emit_code()})"


class CovarSamp(AggregationFunc):
    @property
    def version(self) -> str: return "2.0"

    def __post_init__(self):
        self.ref_column_1 = None
        self.ref_column_2 = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "CovarSamp":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column_1 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)
        self.ref_column_2 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.covar_samp({self.ref_column_1.emit_code()}, {self.ref_column_2.emit_code()})"


class Every(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Every":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["bool"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.every({self.ref_column.emit_code()})"


class First(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.ignorenulls = False
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "First":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ignorenulls = sample_bool()

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        ignore_nulls_str = ", ignorenulls=True" if self.ignorenulls else ""
        return f"F.first({self.ref_column.emit_code()}{ignore_nulls_str})"


class FirstValue(AggregationFunc):
    @property
    def version(self) -> str: return "3.2"

    def __post_init__(self):
        self.ref_column = None
        self.ignorenulls = False
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "FirstValue":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ignorenulls = sample_bool()

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        ignore_nulls_str = ", ignoreNulls=True" if self.ignorenulls else ""
        return f"F.first_value({self.ref_column.emit_code()}{ignore_nulls_str})"


class Kurtois(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Kurtois":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.kurtosis({self.ref_column.emit_code()})"


class Last(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.ignorenulls = False
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Last":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ignorenulls = sample_bool()

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        ignore_nulls_str = ", ignorenulls=True" if self.ignorenulls else ""
        return f"F.last({self.ref_column.emit_code()}{ignore_nulls_str})"


class LastValue(AggregationFunc):
    @property
    def version(self) -> str: return "3.2"

    def __post_init__(self):
        self.ref_column = None
        self.ignorenulls = False
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "LastValue":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ignorenulls = sample_bool()

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        ignore_nulls_str = ", ignoreNulls=True" if self.ignorenulls else ""
        return f"F.last_value({self.ref_column.emit_code()}{ignore_nulls_str})"


class ListAgg(AggregationFunc):
    @property
    def version(self) -> str: return "3.5"

    def __post_init__(self):
        self.ref_column = None
        self.delimiter = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "ListAgg":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string"], **kwargs)
        self.delimiter = sample_from([',', ';', '+', ' ', ", ", ""])

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.listagg({self.ref_column.emit_code()}, '{self.delimiter}')"


class ListAggDistinct(AggregationFunc):
    @property
    def version(self) -> str: return "3.5"

    def __post_init__(self):
        self.ref_column = None
        self.delimiter = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "ListAggDistinct":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string"], **kwargs)
        self.delimiter = sample_from([',', ';', '+', ' ', ", ", ""])

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.listagg_distinct({self.ref_column.emit_code()}, '{self.delimiter}')"


class Max(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Max":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string", "int", "long", "float"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.max({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).max"


class MaxBy(AggregationFunc):
    @property
    def version(self) -> str: return "3.0"

    def __post_init__(self):
        self.ref_column_1 = None
        self.ref_column_2 = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "MaxBy":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column_1 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ref_column_2 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string", "int", "long", "float"], **kwargs)
        # TODO: Ensure ref_column_2 is comparable

        self.output_column = replace(self.ref_column_1.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.max_by({self.ref_column_1.emit_code()}, {self.ref_column_2.emit_code()})"


class Mean(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Mean":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.mean({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).avg"


class Median(AggregationFunc):
    @property
    def version(self) -> str: return "3.4"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Median":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.median({self.ref_column.emit_code()})"


class Min(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Min":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string", "int", "long", "float"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.min({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).min"


class MinBy(AggregationFunc):
    @property
    def version(self) -> str: return "3.0"

    def __post_init__(self):
        self.ref_column_1 = None
        self.ref_column_2 = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "MinBy":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column_1 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], **kwargs)
        self.ref_column_2 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["string", "int", "long", "float"], **kwargs)
        # TODO: Ensure ref_column_2 is comparable

        self.output_column = replace(self.ref_column_1.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.min_by({self.ref_column_1.emit_code()}, {self.ref_column_2.emit_code()})"


class Mode(AggregationFunc):
    @property
    def version(self) -> str: return "3.4"

    def __post_init__(self):
        self.ref_column = None
        self.deterministic = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Mode":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "string"], **kwargs)
        self.deterministic = sample_from([True, False])

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.mode({self.ref_column.emit_code()}, deterministic={self.deterministic})"


class Percentile(AggregationFunc):
    @property
    def version(self) -> str: return "3.1"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Percentile":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)
        self.percentage = sample_from([0.01, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.99])
        self.accuracy = sample_from([1, 2, 5, 10, 100, 1000, 10000, 100000, 1000000, 10000000])

        self.output_column = DoubleColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.percentile({self.ref_column.emit_code()}, {self.percentage})"


class Product(AggregationFunc):
    @property
    def version(self) -> str: return "3.2"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Product":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.product({self.ref_column.emit_code()})"


class Regr(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column_1 = None
        self.ref_column_2 = None
        self.output_column: Column = None
        self.regr_op = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Regr":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column_1 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)
        self.ref_column_2 = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "float", "double", "long"], **kwargs)
        self.regr_op = sample_from(["regr_avgx", "regr_avgy", "regr_count", "regr_r2", "regr_slope", "regr_sxx", "regr_sxy", "regr_syy"])

        # regr_count returns LongType (BIGINT) in Spark; all other regr ops return DoubleType
        if self.regr_op == "regr_count":
            self.output_column = IntColumn(name=None)
        else:
            self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.{self.regr_op}({self.ref_column_1.emit_code()}, {self.ref_column_2.emit_code()})"


class Skewness(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Skewness":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.skewness({self.ref_column.emit_code()})"


class Some(AggregationFunc):
    @property
    def version(self) -> str: return "3.3"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Some":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["bool"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.some({self.ref_column.emit_code()})"


class Stddev(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Stddev":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.stddev({self.ref_column.emit_code()})"


class StddevPop(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "StddevPop":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.stddev_pop({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).stddev_pop"


class Sum(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "Sum":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.sum({self.ref_column.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.ref_column.emit_code_flink()}).sum"


class SumDistinct(AggregationFunc):
    @property
    def version(self) -> str: return "3.2"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "SumDistinct":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.sum_distinct({self.ref_column.emit_code()})"


class TryAvg(AggregationFunc):
    @property
    def version(self) -> str: return "3.5"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "TryAvg":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.try_avg({self.ref_column.emit_code()})"


class TrySum(AggregationFunc):
    @property
    def version(self) -> str: return "3.5"

    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "TrySum":
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = replace(self.ref_column.chosen_column, name=None, qualifier=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.try_sum({self.ref_column.emit_code()})"


class VarPop(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "VarPop":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.var_pop({self.ref_column.emit_code()})"


class VarSamp(AggregationFunc):
    def __post_init__(self):
        self.ref_column = None
        self.output_column: Column = None

    def decide_parameters(self, ctx: GenContext, base_df: str, **kwargs) -> "VarSamp":
        self.ref_column = ColumnRef().decide_parameters(ctx=ctx, from_tables=[base_df], required_types=["int", "double", "float", "long"], **kwargs)

        self.output_column = DoubleColumn(name=None)
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"F.var_samp({self.ref_column.emit_code()})"


# ===== AggregateFuncFactory =====
@dataclass
class AggregateFuncFactory:
    MAX_TRIES = 10

    def __post_init__(self):
        weighted_choices = [
            #(AnyValue, {}, 1),           # non-deterministic: returns any value
            #(ApproxCountDistinct, {}, 1), # non-deterministic: probabilistic HyperLogLog
            #(ApproxPercentile, {}, 1),    # non-deterministic: approximate result
            (AVG, {}, 1),
            (BitAnd, {}, 1),
            (BitOr, {}, 1),
            (BitXor, {}, 1),
            (BoolAnd, {}, 1),
            (BoolOr, {}, 1),
            #(CollectList, {}, 1),         # non-deterministic: element order varies
            #(CollectSet, {}, 1),          # non-deterministic: element order varies
            (Count, {}, 1),
            (CountDistinct, {}, 1),
            (CountIf, {}, 1),
            (CovarPop, {}, 1),
            (CovarSamp, {}, 1),
            (Every, {}, 1),
            #(First, {}, 1),               # non-deterministic: no ordering guarantee
            #(FirstValue, {}, 1),          # non-deterministic: no ordering guarantee
            (Kurtois, {}, 1),
            #(Last, {}, 1),                # non-deterministic: no ordering guarantee
            #(LastValue, {}, 1),           # non-deterministic: no ordering guarantee
            #(ListAgg, {}, 1),             # non-deterministic: concatenation order varies
            #(ListAggDistinct, {}, 1),     # non-deterministic: concatenation order varies
            (Max, {}, 1),
            #(MaxBy, {}, 1),               # non-deterministic: tie-breaking undefined
            (Mean, {}, 1),
            (Median, {}, 1),
            (Min, {}, 1),
            #(MinBy, {}, 1),               # non-deterministic: tie-breaking undefined
            #(Mode, {}, 1),                # non-deterministic: tie-breaking undefined
            (Percentile, {}, 1),
            (Product, {}, 1),
            (Regr, {}, 1),
            (Skewness, {}, 1),
            (Some, {}, 1),
            (Stddev, {}, 1),
            (StddevPop, {}, 1),
            (Sum, {}, 1),
            (SumDistinct, {}, 1),
            (TryAvg, {}, 1),
            (TrySum, {}, 1),
            (VarPop, {}, 1),
            (VarSamp, {}, 1),
        ]
        self.weighted_choices = [((cls, params), weight) for cls, params, weight in weighted_choices]
        
    def _get_expr(self, base_df: str, **kwargs) -> 'AggregationFunc':
        chosen_expr_class, params = sample_from_with_weights(self.weighted_choices)
        return chosen_expr_class().decide_parameters(base_df=base_df, **{**kwargs, **params})
    
    def get_expr(self, base_df: str, **kwargs) -> 'AggregationFunc':
        for _ in range(self.MAX_TRIES):
            try:
                return self._get_expr(base_df=base_df, **kwargs)
            except GenerationError as e:
                if _ == self.MAX_TRIES - 1:
                    raise e
        return None