from dataclasses import dataclass, replace
from typing import Dict, List, Optional, Union
from generator.util import sample_column_name, sample_string, sample_int, sample_bool, sample_biased_bool, sample_from, sample_float, sample_date, sample_timestamp
from error.Error import *

@dataclass
class Column:
    """ When name is None, this column is unreferencable. (e.g. generated columns) """
    name: Optional[str] = None
    qualifier: Optional[str] = None

    @property
    def type(self):
        raise NotImplementedError("Subclasses must implement this method")

    @property
    def type_signature(self) -> str:
        """Full structural type string used for deep type matching.

        Primitives: same as type (e.g. "int", "string").
        Complex types recursively expand:
          StructColumn  -> "struct{a:int,b:float}"
          ArrayColumn   -> "array<int>"
          MapColumn     -> "map<string,int>"
        """
        return self.type

    def is_referencable_with_qualifier(self, ambigous_columns: List[str], **kwargs) -> bool:
        return self.name is not None and self.qualifier is not None and f"{self.qualifier}.{self.name}" not in ambigous_columns
    
    def is_referencable_without_qualifier(self, ambiguous_columns: List[str], **kwargs) -> bool:
        return self.name is not None and self.name not in ambiguous_columns
    
    def emit_schema_code(self) -> str:
        raise NotImplementedError("Subclasses must implement this method")

    def emit_schema_code_flink(self) -> str:
        raise NotImplementedError("Subclasses must implement this method")

    def emit_reference_code(self, ctx=None, **kwargs) -> str:
        if self.name is None:
            raise GenerationError("Cannot reference a column with None name")
        if self.qualifier:
            return f"{self.qualifier}.{self.name}"
        else:
            return self.name

    def equals(self, other: 'Column') -> bool:
        """Check if two columns are compatible (name, type, nullable).
        qualifier is NOT compared as it's a table-level property.
        Used for schema compatibility checks like EXCEPT operations."""
        if not isinstance(other, Column):
            return False
        return (self.name == other.name and
                self.type == other.type and
                getattr(self, 'nullable', None) == getattr(other, 'nullable', None))

@dataclass
class PrimitiveColumn(Column):
    nullable: bool = True

    @property
    def type(self):
        raise NotImplementedError("Subclasses must implement this method")

@dataclass
class IntColumn(PrimitiveColumn):
    lower_bound: int = -10
    upper_bound: int = 10

    @property
    def type(self):
        return "int"

    def sample(self) -> int:
        return sample_int(self.lower_bound, self.upper_bound)

    _INT_EDGE_VALUES = ['-2147483648', '2147483647', '0', '-1', '1']

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        if sample_biased_bool(0.20):
            return sample_from(self._INT_EDGE_VALUES)
        return str(sample_int(self.lower_bound, self.upper_bound))

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', IntegerType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.INT())"

@dataclass
class StringColumn(PrimitiveColumn):
    min_length: int = 0
    max_length: int = 5

    @property
    def type(self):
        return "string"

    def sample(self) -> str:
        return sample_string(self.min_length, self.max_length)

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        return f"'{sample_string(self.min_length, self.max_length)}'"

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', StringType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.STRING())"

@dataclass
class BoolColumn(PrimitiveColumn):
    @property
    def type(self):
        return "bool"

    def sample(self) -> bool:
        return sample_bool()

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        return "True" if sample_bool() else "False"

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', BooleanType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.BOOLEAN())"

@dataclass
class BinaryColumn(PrimitiveColumn):
    min_length: int = 2
    max_length: int = 5

    @property
    def type(self):
        return "binary"

    def sample(self) -> bytes:
        return sample_string(self.min_length, self.max_length).encode('utf-8')
    
    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', BinaryType(), nullable={null_str})"

@dataclass
class FloatColumn(PrimitiveColumn):
    lower_bound: float = -10.0
    upper_bound: float = 10.0

    @property
    def type(self):
        return "float"

    def sample(self) -> float:
        return sample_float(self.lower_bound, self.upper_bound)

    _FLOAT_EDGE_VALUES = ["-0.0", "0.0", "1.0", "-1.0", "3.4028235e+38", "-3.4028235e+38", "1.4e-45"]

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx:
            special_values = []

            if ctx.allow_null and self.nullable:
                special_values.append("None")
            if ctx.allow_nan:
                special_values.append("float('nan')")
            if ctx.allow_inf:
                special_values.append("float('inf')")
                special_values.append("float('-inf')")

            # If we have special values and random chance, pick one
            if special_values and sample_biased_bool(0.05):
                return sample_from(special_values)

        if sample_biased_bool(0.20):
            return sample_from(self._FLOAT_EDGE_VALUES)
        return str(sample_float(self.lower_bound, self.upper_bound))

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', FloatType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.FLOAT())"

@dataclass
class DoubleColumn(PrimitiveColumn):
    lower_bound: float = -10.0
    upper_bound: float = 10.0

    @property
    def type(self):
        return "double"

    def sample(self) -> float:
        return sample_float(self.lower_bound, self.upper_bound)

    _DOUBLE_EDGE_VALUES = ["-0.0", "0.0", "1.0", "-1.0", "1.7976931348623157e+308", "-1.7976931348623157e+308", "5e-324"]

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx:
            special_values = []

            if ctx.allow_null and self.nullable:
                special_values.append("None")
            if ctx.allow_nan:
                special_values.append("float('nan')")
            if ctx.allow_inf:
                special_values.append("float('inf')")
                special_values.append("float('-inf')")

            # If we have special values and random chance, pick one
            if special_values and sample_biased_bool(0.05):
                return sample_from(special_values)

        if sample_biased_bool(0.20):
            return sample_from(self._DOUBLE_EDGE_VALUES)
        return str(sample_float(self.lower_bound, self.upper_bound))

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', DoubleType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.DOUBLE())"

@dataclass
class DateColumn(PrimitiveColumn):
    start_date: str = "2000-01-01"
    end_date: str = "2020-12-31"

    @property
    def type(self):
        return "date"

    def sample(self) -> str:
        return sample_date(self.start_date, self.end_date)

    _DATE_EDGE_VALUES = [
        # month-begin
        '2015-01-01', '2017-03-01', '2018-06-01', '2020-11-01',
        '2016-02-01', '2019-09-01', '2021-04-01', '2014-07-01',
        # month-end
        '2015-01-31', '2017-03-31', '2018-06-30', '2020-11-30',
        '2016-02-29', '2019-09-30', '2021-04-30', '2014-07-31',
        '2018-02-28', '2020-02-29',
        # pre-Gregorian (< 1582-10-15)
        '0100-03-01', '0763-07-15', '1200-06-15', '1400-11-20',
        '1500-02-28', '1582-10-04',
    ]

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        if sample_biased_bool(0.50):
            return f"datetime.date.fromisoformat('{sample_from(self._DATE_EDGE_VALUES)}')"
        d = sample_date(self.start_date, self.end_date)
        return f"datetime.date.fromisoformat('{d}')"

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', DateType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.DATE())"

@dataclass
class TimestampColumn(PrimitiveColumn):
    start_timestamp: str = "2000-01-01 00:00:00"
    end_timestamp: str = "2020-12-31 23:59:59"

    @property
    def type(self):
        return "timestamp"

    def sample(self) -> str:
        return sample_timestamp(self.start_timestamp, self.end_timestamp)

    def sample_code(self, ctx=None, **kwargs) -> str:
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        ts = sample_timestamp(self.start_timestamp, self.end_timestamp)
        return f"datetime.datetime.fromisoformat('{ts}')"

    def emit_schema_code(self) -> str:
        null_str = "True" if self.nullable else "False"
        return f"StructField('{self.name}', TimestampType(), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        return f"DataTypes.FIELD('{self.name}', DataTypes.TIMESTAMP(3))"

@dataclass
class StructColumn(Column):
    fields: Dict[str, Column] = None
    nullable: bool = True

    @property
    def type(self):
        return "struct"

    @property
    def type_signature(self) -> str:
        if not self.fields:
            return "struct{}"
        fields_str = ",".join(f"{k}:{v.type_signature}" for k, v in sorted(self.fields.items()))
        return f"struct{{{fields_str}}}"

    def sample(self) -> Dict[str, any]:
        if self.fields is None:
            return {}
        return {name: col.sample() for name, col in self.fields.items()}

    def sample_code(self, ctx=None, **kwargs) -> str:
        if self.fields is None:
            return "{}"
        items = []
        for name, col in self.fields.items():
            value_code = col.sample_code(ctx=ctx)
            items.append(f"'{name}': {value_code}")
        return "{" + ", ".join(items) + "}"

    def emit_schema_code(self) -> str:
        if self.fields is None or not self.fields:
            return f"StructField('{self.name}', StructType([]), nullable={getattr(self, 'nullable', False)})"

        field_codes = []
        for field_name, field_col in self.fields.items():
            # Create a field column with proper name for schema
            field_col_with_name = replace(field_col, name=field_name)
            field_codes.append(field_col_with_name.emit_schema_code())

        fields_str = ", ".join(field_codes)
        nullable_str = "True" if getattr(self, 'nullable', False) else "False"
        return f"StructField('{self.name}', StructType([{fields_str}]), nullable={nullable_str})"

    def emit_schema_code_flink(self) -> str:
        raise NotImplementedError("StructColumn is not supported in Flink backend (Phase 1)")

@dataclass
class ArrayColumn(Column):
    element_type: Column = None
    min_length: int = 1  # At least 1 element
    max_length: int = 5
    nullable: bool = True

    @property
    def type(self):
        return "array"

    @property
    def type_signature(self) -> str:
        elem_sig = self.element_type.type_signature if self.element_type else "?"
        return f"array<{elem_sig}>"

    def sample(self) -> list:
        if self.element_type is None:
            raise ValueError("element_type must be specified for ArrayColumn")
        length = sample_int(self.min_length, self.max_length)
        return [self.element_type.sample() for _ in range(length)]

    def sample_code(self, ctx=None, **kwargs) -> str:
        """Generate code to create an array literal."""
        if self.element_type is None:
            raise ValueError("element_type must be specified for ArrayColumn")
        if ctx and ctx.allow_null and self.nullable and sample_biased_bool(0.05):
            return "None"
        length = sample_int(self.min_length, self.max_length)
        elements = [self.element_type.sample_code(ctx=ctx) for _ in range(length)]
        elements_str = ", ".join(elements)
        return f"[{elements_str}]"

    def emit_schema_code(self) -> str:
        if self.element_type is None:
            raise ValueError("element_type must be specified for ArrayColumn")

        # Map element type to Spark type string
        elem_type = self.element_type.type
        if elem_type == "int":
            elem_spark = "IntegerType()"
        elif elem_type == "string":
            elem_spark = "StringType()"
        elif elem_type == "float":
            elem_spark = "FloatType()"
        elif elem_type == "double":
            elem_spark = "DoubleType()"
        elif elem_type == "bool":
            elem_spark = "BooleanType()"
        elif elem_type == "binary":
            elem_spark = "BinaryType()"
        else:
            elem_spark = "StringType()"

        null_str = "True" if getattr(self, 'nullable', False) else "False"
        return f"StructField('{self.name}', ArrayType({elem_spark}), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        raise NotImplementedError("ArrayColumn is not supported in Flink backend (Phase 1)")

@dataclass
class MapColumn(Column):
    key_type: Column = None
    value_type: Column = None
    min_length: int = 1  # At least 1 key-value pair
    max_length: int = 5
    nullable: bool = True

    @property
    def type(self):
        return "map"

    @property
    def type_signature(self) -> str:
        key_sig = self.key_type.type_signature if self.key_type else "?"
        val_sig = self.value_type.type_signature if self.value_type else "?"
        return f"map<{key_sig},{val_sig}>"

    def sample(self) -> dict:
        if self.key_type is None or self.value_type is None:
            raise ValueError("key_type and value_type must be specified for MapColumn")
        length = sample_int(self.min_length, self.max_length)
        return {self.key_type.sample(): self.value_type.sample() for _ in range(length)}

    def sample_code(self, ctx=None, **kwargs) -> str:
        """Generate code to create a map literal."""
        if self.key_type is None or self.value_type is None:
            raise ValueError("key_type and value_type must be specified for MapColumn")
        length = sample_int(self.min_length, self.max_length)
        pairs = [f"{self.key_type.sample_code(ctx=ctx)}: {self.value_type.sample_code(ctx=ctx)}"
                 for _ in range(length)]
        pairs_str = ", ".join(pairs)
        return f"{{{pairs_str}}}"

    def emit_schema_code(self) -> str:
        if self.key_type is None or self.value_type is None:
            raise ValueError("key_type and value_type must be specified for MapColumn")

        # Map key type to Spark type string
        key_type_name = self.key_type.type
        if key_type_name == "int":
            key_spark = "IntegerType()"
        elif key_type_name == "string":
            key_spark = "StringType()"
        elif key_type_name == "float":
            key_spark = "FloatType()"
        elif key_type_name == "double":
            key_spark = "DoubleType()"
        elif key_type_name == "bool":
            key_spark = "BooleanType()"
        elif key_type_name == "binary":
            key_spark = "BinaryType()"
        else:
            key_spark = "StringType()"

        # Map value type to Spark type string
        value_type_name = self.value_type.type
        if value_type_name == "int":
            value_spark = "IntegerType()"
        elif value_type_name == "string":
            value_spark = "StringType()"
        elif value_type_name == "float":
            value_spark = "FloatType()"
        elif value_type_name == "double":
            value_spark = "DoubleType()"
        elif value_type_name == "bool":
            value_spark = "BooleanType()"
        elif value_type_name == "binary":
            value_spark = "BinaryType()"
        else:
            value_spark = "StringType()"

        null_str = "True" if getattr(self, 'nullable', False) else "False"
        return f"StructField('{self.name}', MapType({key_spark}, {value_spark}), nullable={null_str})"

    def emit_schema_code_flink(self) -> str:
        raise NotImplementedError("MapColumn is not supported in Flink backend (Phase 1)")

@dataclass
class Table:
    columns: List[Column]
    qualifier: str = None  # alias name
    name: str = None # Table name (varname), not the qualifier

    def __post_init__(self):
        if self.qualifier is not None:
            for col in self.columns:
                col.qualifier = self.qualifier
        return 

    def copy(self) -> 'Table':
        new_columns = [replace(col) for col in self.columns]
        return Table(columns=new_columns)

    def get_columns(self, required_types: List[str] = None) -> List[Column]:
        if required_types is None:
            return self.columns

        result = []
        for column in self.columns:
            if column.type in required_types:
                result.append(column)
                continue
            # Handle 'array<elem>' and 'array<any>' patterns for ArrayColumn.
            # 'array' itself is already handled above (column.type == 'array').
            if isinstance(column, ArrayColumn) and column.element_type is not None:
                elem_type = column.element_type.type
                if f'array<{elem_type}>' in required_types or 'array<any>' in required_types:
                    result.append(column)
                    continue
            
        return result
    
    """ Return a new Table with specified columns removed.
        Uses case-insensitive matching to match Spark's drop() behavior.
        Silently ignores columns that don't exist. """
    def drop_columns(self, dropped: List[str]) -> 'Table':
        dropped_lower = {d.lower() for d in dropped}
        new_columns = [col for col in self.columns if col.name is None or col.name.lower() not in dropped_lower]
        return Table(columns=new_columns)
    
    """ Return a new Table with columns from another Table added. """
    def join_columns(self, other: 'Table', excluded: Union[List[str], str] = None) -> 'Table':
        if excluded is not None:
            if isinstance(excluded, str):
                excluded = [excluded]
            other = other.drop_columns(excluded)
        columns = self.columns + other.columns
        return Table(columns=columns)

    """ Return a new Table with a new column added, if the column name does exist, overwrite it. """
    def add_column(self, new_column: Column) -> 'Table':
        raise NotImplementedError("add_column not implemented yet.")
    
    def emit_schema_code(self) -> str:
        fields_code = ", ".join([col.emit_schema_code() for col in self.columns])
        return f"""StructType([{fields_code}])"""

    def emit_schema_code_flink(self) -> str:
        fields_code = ", ".join([col.emit_schema_code_flink() for col in self.columns])
        return f"DataTypes.ROW([{fields_code}])"

    def equals(self, other: 'Table', check_order: bool = True) -> bool:
        """Check if two tables have compatible schemas.

        Args:
            other: Another Table to compare with
            check_order: If True, column order must match. If False, only column presence matters.
                        For EXCEPT operations, order should be checked (default True).

        Returns:
            True if tables have compatible schemas
        """
        if not isinstance(other, Table):
            return False

        if len(self.columns) != len(other.columns):
            return False

        if check_order:
            # Columns must be in same order
            return all(col1.equals(col2) for col1, col2 in zip(self.columns, other.columns))
        else:
            # Columns can be in any order - compare as sets
            self_cols = {col.name: col for col in self.columns}
            other_cols = {col.name: col for col in other.columns}

            if set(self_cols.keys()) != set(other_cols.keys()):
                return False

            return all(self_cols[name].equals(other_cols[name]) for name in self_cols.keys())

    def is_compatible_shape(self, other: 'Table') -> bool:
        """Check if two tables have compatible shapes (same column count and matching types).
        Only compares column count and type, not names or nullability."""
        if not isinstance(other, Table):
            return False

        return (len(self.columns) == len(other.columns) and
                all(col1.type_signature == col2.type_signature for col1, col2 in zip(self.columns, other.columns)))

@dataclass
class TableFactory:
    num_cols_lower: int = 5
    num_cols_upper: int = 5
    def get_table(self, ctx=None, **kwargs) -> 'Table':
        num_cols = sample_int(self.num_cols_lower, self.num_cols_upper)

        # Step 1: Pre-generate unique column names
        col_names = []
        for _ in range(num_cols):
            col_name = sample_column_name()
            while col_name in col_names:
                col_name = sample_column_name()
            col_names.append(col_name)

        # Step 2: Create columns with pre-generated names
        columns = []
        primitive_types = [IntColumn, FloatColumn, StringColumn, BoolColumn]
        available_column_types = [IntColumn, FloatColumn, StringColumn, BoolColumn, DateColumn, TimestampColumn]
        if ctx is None or getattr(ctx, 'allow_array', True):
            available_column_types.append(ArrayColumn)
        if ctx is None or getattr(ctx, 'allow_struct', True):
            available_column_types.append(StructColumn)

        for col_name in col_names:
            nullable = True # always let columns be nullable to increase generation diversity
            col_class = sample_from(available_column_types)

            if issubclass(col_class, PrimitiveColumn):
                col = col_class(name=col_name, nullable=nullable)
            elif issubclass(col_class, ArrayColumn):
                element_type = sample_from(primitive_types)(name=None, nullable=False)
                col = ArrayColumn(name=col_name, element_type=element_type, nullable=nullable)
            elif issubclass(col_class, StructColumn):
                # StructColumn with unique field names
                num_fields = sample_int(1, 3)
                field_names = []
                for _ in range(num_fields):
                    field_name = sample_column_name()
                    while field_name in field_names:
                        field_name = sample_column_name()
                    field_names.append(field_name)

                fields = {
                    field_name: sample_from(primitive_types)(name=None, nullable=True)
                    for field_name in field_names
                }
                col = StructColumn(name=col_name, fields=fields, nullable=nullable)
            else:
                raise GenerationError("Unsupported column type")

            columns.append(col)

        table = Table(name=None, columns=columns)
        if not self.is_ok(table):
            raise TableSchemaInvalidError("Generated table schema is not valid")

        return table
    
    def is_ok(self, table: Table) -> bool:
        # Check for case-insensitive uniqueness to avoid Spark ambiguity issues
        cols_lower = set()
        for col in table.columns:
            # Skip columns with None names
            if col.name is None:
                continue
            col_lower = col.name.lower()
            if col_lower in cols_lower:
                return False
            cols_lower.add(col_lower)
        return True