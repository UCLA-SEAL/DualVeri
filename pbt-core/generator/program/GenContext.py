from dataclasses import dataclass
from typing import List, Dict, Tuple, Optional, Set, Any, Union
from generator.shape import Table, Column
from error.Error import *

@dataclass
class GenContext:
    """Context for hypothesis generation.
    """

    table_shape: Dict[str, Table] = None
    pyspark_version: str = "3.5"
    backend: str = "spark"  # 'spark' | 'flink'

    def __post_init__(self):
        self.spark_session = None

        # Factories (lazy to avoid circular imports at module load time)
        from generator.shape import TableFactory
        self.table_factory = TableFactory()
        from generator.data.data import DataFactory
        self.data_factory = DataFactory()
        from generator.df.UnaryOp.UnaryDataFrameOpFactory import UnaryDataFrameOpFactory
        self.unary_factory = UnaryDataFrameOpFactory()
        from generator.df.BinaryOp.BinaryDataFrameOpFactory import BinaryDataFrameOpFactory
        self.binary_factory = BinaryDataFrameOpFactory()

        # Expression and aggregate factories (class references, not instances)
        # Flink backend replaces these in FlinkProgram.__post_init__()
        from generator.expr.factory import ExprFactory
        self.expr_factory_cls = ExprFactory
        from generator.function.AggregateFunc import AggregateFuncFactory
        self.agg_factory_cls = AggregateFuncFactory

        # Data generation configuration
        self.allow_nan: bool = True
        self.allow_inf: bool = True
        self.allow_null: bool = True
        # Control whether duplicate values are allowed per column
        self.allow_duplicates_per_column: bool = True
        # Control whether to actively rename columns to avoid ambiguity
        self.allow_active_renaming: bool = True
        # Control whether to generate StructColumn in tables
        self.allow_struct: bool = True
        # Control whether to generate ArrayColumn in tables
        self.allow_array: bool = True
        # Control whether qualifier is used (df.alias)
        self.allow_qualifier: bool = True

    def get_spark_session(self):
        if self.spark_session is None:
            from pyspark.sql import SparkSession
            self.spark_session = SparkSession.builder.appName("pbt-core").getOrCreate()
        return self.spark_session

    """
    Get ambiguous column names from the given tables.
    Return a list of column references,
    including pure column names or qualified names that appear in more than one table.
    Also marks StructColumn references to detect conflicts with struct fields.
    For example, a column x with qualifier a conflicts with another struct column a's field x => a.x is ambiguous
    """
    def get_ambiguous_column(self, tables: List[str]) -> List[str]:
        from generator.shape import StructColumn

        ambiguous_columns = []
        column_count = {}

        for table in tables:
            if table not in self.table_shape:
                raise TableNotExistError(table)
            for column in self.table_shape[table].columns:
                if column.name is None:
                    """ Skip unreferencable columns """
                    continue

                column_count[column.name] = column_count.get(column.name, 0) + 1

                if column.qualifier:
                    qualified_name = f"{column.qualifier}.{column.name}"
                    column_count[qualified_name] = column_count.get(qualified_name, 0) + 1

                # For StructColumn, mark field access to detect conflicts
                # e.g., if we have struct col 's' with fields, 's.*' marks that it has field access
                if isinstance(column, StructColumn) and column.fields is not None:
                    for field in column.fields.keys():
                        struct_field_ref = f"{column.name}.{field}"
                        column_count[struct_field_ref] = column_count.get(struct_field_ref, 0) + 1

                        if column.qualifier:
                            qualified_struct_field_ref = f"{column.qualifier}.{column.name}.{field}"
                            column_count[qualified_struct_field_ref] = column_count.get(qualified_struct_field_ref, 0) + 1

        for column, count in column_count.items():
            if count > 1:
                ambiguous_columns.append(column)

        return ambiguous_columns 
    
    """ Get all columns from multiple tables, might contain UNREFERENCABLE columns. """
    def _get_all_columns(self, multiple_tables: List[str], required_types: Union[str, list] = None) -> List[Column]:
        columns = []
        for table in multiple_tables:
            if table not in self.table_shape:
                raise TableNotExistError(table)
            columns.extend(self.table_shape[table].get_columns(required_types))
        return columns

    def get_all_referencable_columns(self, multiple_tables: List[str], required_types: Union[str, list] = None) -> List[Column]:
        ambiguous_columns = self.get_ambiguous_column(multiple_tables)
        all_columns = self._get_all_columns(multiple_tables, required_types)

        referencable_columns = [
            col for col in all_columns 
            if col.is_referencable_with_qualifier(ambiguous_columns) or col.is_referencable_without_qualifier(ambiguous_columns)
        ]
        return referencable_columns
    
    """ Get intersecting columns from multiple tables, ambiguous columns are excluded. """
    def get_intersect_columns(self, multiple_tables: List[str], required_types: Union[str, list] = None) -> List[str]:
        if not multiple_tables:
            raise UnexpectedError("No tables provided for intersection.")
        
        ambiguous_columns = self.get_ambiguous_column(multiple_tables)
        
        intersect_columns = None
        
        for idx, table in enumerate(multiple_tables):
            if table not in self.table_shape:
                raise TableNotExistError(table)
            columns = self.table_shape[table].get_columns(required_types)
            
            if idx == 0:
                intersect_columns = [
                    col for col in columns if col.is_referencable_without_qualifier(ambiguous_columns) 
                ]
            else:
                column_map = {
                    col.name: col for col in columns if col.is_referencable_without_qualifier(ambiguous_columns)
                }
                new_intersect = []
                for column in intersect_columns:
                    if column.name not in column_map:
                        continue
                    elif column.type_signature != column_map[column.name].type_signature:
                        continue
                    else:
                        new_intersect.append(column)
                intersect_columns = new_intersect
        
        return intersect_columns

    def get_same_type_referencable_column_from_two_tables(self, table1_name: str, table2_name: str) -> Tuple[Column, Column]:
        """Find a matching pair of referencable columns with the same type from two tables.

        Returns:
            Tuple[Column, Column]: A pair of columns with the same type, one from each table.

        Raises:
            GenerationError: If no matching columns are found.
        """
        from collections import defaultdict
        from generator.util import sample_from
        from error.Error import GenerationError

        # Get referencable columns from both tables
        cols1 = self.get_all_referencable_columns([table1_name])
        cols2 = self.get_all_referencable_columns([table2_name])

        if not cols1 or not cols2:
            raise GenerationError(f"No referencable columns found in {table1_name} or {table2_name}")

        # Group columns by type
        type_to_cols1: Dict[str, List[Column]] = defaultdict(list)
        type_to_cols2: Dict[str, List[Column]] = defaultdict(list)

        for col in cols1:
            type_to_cols1[col.type_signature].append(col)

        for col in cols2:
            type_to_cols2[col.type_signature].append(col)

        # Find common types
        common_types = set(type_to_cols1.keys()) & set(type_to_cols2.keys())

        if not common_types:
            raise GenerationError(
                f"No common column types between {table1_name} and {table2_name}"
            )

        # Randomly select a common type
        selected_type = sample_from(list(common_types))

        # Get columns of selected type from both tables
        col1 = sample_from(type_to_cols1[selected_type])
        col2 = sample_from(type_to_cols2[selected_type])

        return col1, col2