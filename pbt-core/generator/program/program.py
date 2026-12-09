from dataclasses import dataclass
from typing import List
from generator.program.GenContext import GenContext
from generator.DAG.DAG import DAG, Node, SingleSinkDAGGen, DAGGen
from generator.df.DataFrameOp import SourceInMemoryDataFrameOp
from error.Error import GenerationError

@dataclass
class Program:
    dag: DAG = None
    ctx: GenContext = None

    def __post_init__(self):
        if self.ctx is None:
            self.ctx = GenContext(table_shape=dict(), pyspark_version='4.1.1')

    # ── per-node helpers (overridable by subclasses) ──────────────────────────

    def _decide_source_node(self, node: Node, **kwargs) -> None:
        shape = self.ctx.table_factory.get_table(ctx=self.ctx, **kwargs)
        node.data = self.ctx.data_factory.get_data(table=shape, ctx=self.ctx, **kwargs)
        node.op = SourceInMemoryDataFrameOp().decide_parameters(shape=shape, ctx=self.ctx, **kwargs)
        self.ctx.table_shape[node.name] = node.op.output_shape

    def _decide_unary_node(self, node: Node, **kwargs) -> None:
        father_name = node.parents[0].name
        node.op = self.ctx.unary_factory.get_op(father_name, ctx=self.ctx, **kwargs)
        self.ctx.table_shape[node.name] = node.op.output_shape

    def _decide_binary_node(self, node: Node, **kwargs) -> None:
        node.op = self.ctx.binary_factory.get_op(
            node.parents[0].name, node.parents[1].name, ctx=self.ctx, **kwargs
        )
        self.ctx.table_shape[node.name] = node.op.output_shape

    # ─────────────────────────────────────────────────────────────────────────

    def decide_parameters(self, dag_gen: DAGGen, **kwargs) -> 'Program':
        self.dag = dag_gen.sample_dag(**kwargs)

        for node in self.dag.nodes:
            num_parents = len(node.parents)
            if num_parents == 0:
                self._decide_source_node(node, **kwargs)
            elif num_parents == 1:
                self._decide_unary_node(node, **kwargs)
            elif num_parents == 2:
                self._decide_binary_node(node, **kwargs)
            else:
                raise GenerationError(f"Node {node.name} has unsupported number of parents: {num_parents}")

        return self
    

    def emit_body_lines(self, **kwargs) -> List[str]:
        """Return the DAG body as a flat list of code lines (no startup, no show).

        Each line is a top-level assignment or assert. Callers can indent them
        to embed the body inside function definitions (e.g. for hard isolation).
        """
        lines = []
        for node in self.dag.nodes:
            node_code = node.op.emit_code(**kwargs)
            lines.append(f"{node.name} = {node_code}")
            excepted_columns = len(node.op.output_shape.columns)
            lines.append(
                f"assert len({node.name}.columns) == {excepted_columns}, "
                f"f'Expected {excepted_columns} columns, got {{len({node.name}.columns)}}'"
            )
        return lines

    """Generate imports and session creation code for PySpark"""
    def emit_startup_code(self, **kwargs) -> str:
        return (
            "from pyspark.sql import SparkSession\n"
            "from pyspark.sql.types import *\n"
            "from pyspark.sql import functions as F\n"
            "from pyspark.sql import Window as W\n"
            "import math\n"
            "import datetime\n"
            #"spark_session = SparkSession.builder.appName('pbt-core').getOrCreate()\n"
            'spark_session = (SparkSession.builder.appName("pbt-core")'
            #'.master("local[1]")'
            '.config("spark.ui.enabled", "false")'
            '.config("spark.sql.shuffle.partitions", "2")'
            '.config("spark.default.parallelism", "2")'
            '.config("spark.sql.crossJoin.enabled", "true")'
            '.getOrCreate())\n'
        )
    
    def emit_code(self, show: bool = True, additional_code: list = None,
                  profile: bool = False, **kwargs) -> str:
        if profile:
            code_lines = [
                "import time",
                "__hypo_t0 = time.time()",
                self.emit_startup_code(**kwargs),
                "__hypo_t1 = time.time()",
            ]
        else:
            code_lines = [self.emit_startup_code(**kwargs)]

        for node in self.dag.nodes:
            node_code = node.op.emit_code(**kwargs)
            code_lines.append(f"{node.name} = {node_code}")
            
            """ assert the column size is correct """
            excepted_columns = len(node.op.output_shape.columns)
            code_lines.append(f"assert len({node.name}.columns) == {excepted_columns}, f'Expected {excepted_columns} columns, got {{len({node.name}.columns)}}'")
        
        sink_node = self.dag.nodes[-1]

        if show:
            end_show = f"{sink_node.name}.show()"
            code_lines.append(end_show)
        else:
            end_show = f"#{sink_node.name}.show()"
            code_lines.append(end_show)

        if profile:
            code_lines.extend([
                "__hypo_t2 = time.time()",
                "__hypo_profile = {",
                '    "startup_s": __hypo_t1 - __hypo_t0,',
                '    "body_s": __hypo_t2 - __hypo_t1,',
                '    "total_exec_s": __hypo_t2 - __hypo_t0,',
                '    "spark_master": spark_session.sparkContext.master,',
                "}",
            ])
        
        if additional_code is not None:
            code_lines.extend(additional_code)

        return "\n".join(code_lines)

    
if __name__ == "__main__":
    import random
    random.seed(42)
    program = Program().decide_parameters(dag_gen=SingleSinkDAGGen(10, 20, 30))
