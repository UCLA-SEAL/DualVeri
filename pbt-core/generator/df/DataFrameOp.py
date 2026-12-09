from generator.shape import Table
from generator.program.GenContext import GenContext
from dataclasses import dataclass
from generator.util import sample_from
from generator.data.data import Data
@dataclass
class DataFrameOp:
    """
    is_ok() determines if the operation is valid with assigned parameters.
    """
    def is_ok(self, ctx: GenContext) -> bool:
        raise NotImplementedError("Subclasses should implement this method.")

    """
    decide_parameters decides on the parameters for the operation.
    Each subclass should implement its own decide_parameters method, an output_shape field will be set inside.
    """
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'DataFrameOp':
        raise NotImplementedError("Subclasses should implement this method.")

    """
    emit_code emits the code for the operation.
    """
    def emit_code(self, **kwargs) -> str:
        raise NotImplementedError("Subclasses should implement this method.")

    @property
    def op_name(self) -> str:
        raise NotImplementedError("Subclasses should implement this method.")

    @property
    def version(self) -> str:
        """Minimum PySpark version required for this op. Override in subclasses."""
        return "1.0"

    def is_supported(self, ctx_version: str) -> bool:
        """Return True if ctx_version satisfies this op's minimum version requirement."""
        if not ctx_version or not ctx_version[0].isdigit():
            # Non-Spark backend (e.g. 'flink'): version gate doesn't apply;
            # factory registration controls what's available.
            return True
        def parse(v: str):
            return tuple(int(x) for x in v.split('.'))
        v1 = parse(ctx_version)
        v2 = parse(self.version)
        n = max(len(v1), len(v2))
        v1 = v1 + (0,) * (n - len(v1))
        v2 = v2 + (0,) * (n - len(v2))
        return v1 >= v2

    def emit_code_flink(self, **kwargs) -> str:
        raise NotImplementedError(f"{type(self).__name__} does not support Flink backend")

@dataclass
class SourceDataFrameOp(DataFrameOp):
    def emit_code(self, **kwargs) -> str:
        raise NotImplementedError("Subclasses should implement this method.")
    
@dataclass
class SourceParquetDataFrameOp(SourceDataFrameOp):
    """ This is an op, that creates a DataFrame by reading parquet data. """
    parquet_path: str

    def decide_parameters(self, shape: Table, **kwargs) -> 'SourceDataFrameOp':
        self.output_shape = shape
        return self
    
    def emit_code(self, **kwargs) -> str:
        return f"spark_session.read.parquet('{self.parquet_path}')"

@dataclass
class SourceInMemoryDataFrameOp(SourceDataFrameOp):
    """ This is an op, that creates a DataFrame from in-memory data. """
    def decide_parameters(self, shape: Table, **kwargs) -> 'SourceInMemoryDataFrameOp':
        self.output_shape = shape
        self.data = Data(table=shape).decide_parameters(**kwargs)
        return self
    
    def emit_code(self, **kwargs) -> str:
        data_code = self.data.emit_data_code()
        schema_code = self.output_shape.emit_schema_code()
        return f"spark_session.createDataFrame(data={data_code}, schema={schema_code})"

    def emit_code_flink(self, **kwargs) -> str:
        data_code = self.data.emit_data_code()
        schema_code = self.output_shape.emit_schema_code_flink()
        return f"t_env.from_elements({data_code}, {schema_code})"

@dataclass
class SourceRefDataFrameOp(SourceDataFrameOp):
    """Source op that references an existing DataFrame variable by name.

    Used by IREProgram joining programs whose source nodes are the sinks
    of independently-generated sub-programs.
    """
    var_name: str = None

    def decide_parameters(self, shape: 'Table', **kwargs) -> 'SourceRefDataFrameOp':
        self.output_shape = shape
        return self

    def is_ok(self, ctx: GenContext) -> bool:
        return True

    def emit_code(self, **kwargs) -> str:
        return self.var_name

    @property
    def op_name(self) -> str:
        return "SourceRefDataFrameOp"


@dataclass
class UnaryDataFrameOp(DataFrameOp):
    father_df: str
    pass

@dataclass
class BinaryDataFrameOp(DataFrameOp):
    father1_df: str
    father2_df: str

    pass