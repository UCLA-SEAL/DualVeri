
from generator.df.BinaryOp.join import JoinOp, CrossJoinOp
from generator.df.BinaryOp.union import UnionOp
from generator.df.BinaryOp.intersect import IntersectOp, IntersectAllOp
from generator.df.DataFrameOp import BinaryDataFrameOp
from generator.util import sample_from_with_weights
import importlib

# Import ExceptOp from except module (except is a keyword, so use importlib)
_except_module = importlib.import_module('generator.df.BinaryOp.except')
ExceptOp = _except_module.ExceptOp

class BinaryDataFrameOpFactory:
    MAX_TRIES = 5
    """ This method serves as a factory of binary DataFrameOp subclasses. """
    weighted_choices = [
        (JoinOp, 2),
        (CrossJoinOp, 0.5),
        (UnionOp, 1),
        (IntersectOp, 0.5),
        (IntersectAllOp, 0.5),
        (ExceptOp, 0.5),
    ]
    def get_op(self, father1_df: str, father2_df: str, **kwargs) -> 'BinaryDataFrameOp':
        for _ in range(self.MAX_TRIES):
            try:
                chosen_op_class = sample_from_with_weights(self.weighted_choices)
                return chosen_op_class(father1_df=father1_df, father2_df=father2_df).decide_parameters(**kwargs)
            except Exception as e:
                if _ == self.MAX_TRIES - 1:
                    raise e
                