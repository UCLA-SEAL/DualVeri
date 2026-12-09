from generator.program.GenContext import GenContext
from generator.util import sample_from_with_weights
from generator.df.DataFrameOp import UnaryDataFrameOp

from generator.df.UnaryOp.alias import AliasOp
from generator.df.UnaryOp.cache import CacheOp
from generator.df.UnaryOp.drop import DropOp
from generator.df.UnaryOp.filter import FilterOp
from generator.df.UnaryOp.distinct import DistinctOp
from generator.df.UnaryOp.sort import SortOp
from generator.df.UnaryOp.withColumn import WithColumnOp
from generator.df.UnaryOp.select import SelectOp
from generator.df.UnaryOp.dropDuplicates import DropDuplicatesOp
from generator.df.UnaryOp.rename import RenameOp
from generator.df.UnaryOp.GroupByAgg import GroupByAggOp
from generator.df.UnaryOp.fill import FillOp
from generator.df.UnaryOp.coalesce import CoalesceOp
from generator.df.UnaryOp.repartition import RepartitionOp
from generator.df.UnaryOp.window import WindowOp
from generator.df.UnaryOp.rollup import RollupOp
from generator.df.UnaryOp.cube import CubeOp

class UnaryDataFrameOpFactory:
    """ This method serves as a factory of unary DataFrameOp subclasses. """
    weighted_choices = [
        #(CacheOp, 0.01),
        (FilterOp, 1),
        (AliasOp, 0.2),
        (DropOp, 0.05),
        (DistinctOp, 0.5),
        (SortOp, 0.5),
        (WithColumnOp, 1),
        (SelectOp, 1),
        (DropDuplicatesOp, 0.5),
        (RenameOp, 0.5),
        (GroupByAggOp, 1),
        (FillOp, 0.5),
        (CoalesceOp, 0.1),
        (RepartitionOp, 0.1),
        (WindowOp, 0.5),
        (RollupOp, 0.3),
        (CubeOp, 0.2),
    ]
    def get_op(self, father_df: str, ctx: GenContext, **kwargs) -> 'UnaryDataFrameOp':
        chosen_op_class = sample_from_with_weights(self.weighted_choices)
        while not ctx.allow_qualifier and chosen_op_class in [AliasOp]:
            chosen_op_class = sample_from_with_weights(self.weighted_choices)
        return chosen_op_class(father_df).decide_parameters(ctx=ctx, **kwargs)