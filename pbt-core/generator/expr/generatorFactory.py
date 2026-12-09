from typing import List, Dict, Tuple, Type
from generator.expr.expr import GeneratorExpr
from generator.function.GeneratorFunc import ExplodeFunc
from generator.util import sample_from_with_weights
from dataclasses import dataclass
from error.Error import GenerationError

# Define the generator expression registry with (class, params_dict, weight) tuples
GENERATOR_REGISTRY: Dict[str, List[Tuple[Type[GeneratorExpr], Dict, float]]] = {
    'explode': [
        (ExplodeFunc, {}, 1),
    ],
}


@dataclass
class GeneratorExprFactory:
    """Factory for generating expressions that transform/generate rows.

    This factory produces generator expressions like explode, which can change
    the number of rows or structure of the data.
    """

    MAX_TRIES: int = 3
    MAX_DEPTH: int = 5

    def get_expr(self, ctx, from_tables: List[str], **kwargs) -> GeneratorExpr:
        """Generate a generator expression.

        Args:
            ctx: GenContext
            from_tables: List of table names to select columns from
            **kwargs: Additional arguments to pass to decide_parameters

        Returns:
            A GeneratorExpr instance with decide_parameters() already called,
            or raises GenerationError if generation fails.
        """
        for attempt in range(self.MAX_TRIES):
            try:
                return self._get_expr(ctx, from_tables, **kwargs)
            except GenerationError as e:
                if attempt == self.MAX_TRIES - 1:
                    raise e

    def _get_expr(self, ctx, from_tables: List[str], **kwargs) -> GeneratorExpr:
        """Internal method to generate a single generator expression."""
        # Collect eligible generator expr classes from registry
        weighted_choices = []

        # Add all available generator expressions
        for gen_type in GENERATOR_REGISTRY:
            for cls, params, weight in GENERATOR_REGISTRY[gen_type]:
                weighted_choices.append(((cls, params), weight))

        if not weighted_choices:
            raise GenerationError("No generator expressions available in registry")

        # Sample a generator expression class and its default params
        chosen_expr_class, default_params = sample_from_with_weights(weighted_choices)

        # Prepare parameters for the chosen expression
        expr_params = dict(default_params)  # Copy default params

        # Create the expression and decide its parameters
        expr = chosen_expr_class()
        return expr.decide_parameters(ctx=ctx, from_tables=from_tables, **{**kwargs, **expr_params})
