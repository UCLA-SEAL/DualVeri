from typing import List, Dict, Tuple, Type
from generator.expr.expr import IntLiteral, FloatLiteral, StringLiteral
from generator.expr.columnref import Expr, ColumnRef
from generator.expr.comparison import ComparisonExpr
from generator.function.PredicateFunc import (
    IsNaNFunc, IsNullFunc, IsNotNullFunc,
    IsInExpr, NotIsInExpr, LikeExpr, RLikeExpr,
    CaseWhenFunc, EqualNullSafeFunc,
)
from generator.expr.bool import NotExpr, AndExpr, OrExpr
from generator.function.StringFunc import (
    # → string
    LowerFunc, UpperFunc, InitcapFunc, ReverseFunc,
    TrimFunc, LTrimFunc, RTrimFunc,
    RepeatFunc, SubstringFunc, SubstringIndexFunc,
    LPadFunc, RPadFunc, RegexpReplaceFunc,
    OverlayFunc, LeftFunc, RightFunc, ReplaceFunc,
    # → int
    LengthFunc, AsciiFunc, InstrFunc,
    BitLengthFunc, CharLengthFunc, OctetLengthFunc,
    # → bool
    ContainsFunc, StartsWithFunc, EndsWithFunc,
    # → array<string>
    SplitFunc,
)
from generator.expr.between import BetweenExpr
from generator.function.HOFFunc import (
    TransformFunc, FilterArrayFunc, ExistsFunc, ForallFunc,
)
from generator.function.ArrayFunc import (
    ArrayContainsFunc, ArraysOverlapFunc,
    ArrayMaxFunc, ArrayMinFunc, ArrayJoinFunc,
    ArrayDistinctFunc, ArrayRemoveFunc, ArrayRepeatFunc, ArrayInsertFunc,
    ArrayExceptFunc, ArrayIntersectFunc, ArrayUnionFunc,
)
from generator.udf.ScalarUDFs import (
    UDFAbsInt, UDFSquareInt, UDFNegateInt, UDFNegateDouble,
    UDFStrLen, UDFStrUpper, UDFStrLower, UDFStrReverse, UDFStrStrip,
    UDFIsEven, UDFIsPositive, UDFIsNull,
)
from generator.function.DateTimeFunc import (
    # date or timestamp → int
    YearFunc, MonthFunc, DayOfMonthFunc, WeekOfYearFunc,
    DayOfWeekFunc, DayOfYearFunc,
    # timestamp → int
    HourFunc, MinuteFunc, SecondFunc,
    # date + int → date
    DateAddFunc, DateSubFunc,
    # date + months → date
    AddMonthsFunc,
    # two dates → int
    DateDiffFunc,
    # date or timestamp → string
    DateFormatFunc,
    # timestamp + timezone → timestamp
    FromUtcTimestampFunc,
)
from generator.util import sample_from_with_weights
from dataclasses import dataclass
from error.Error import GenerationError

# Define the expression registry with (class, params_dict, weight) tuples
# '*' entries are available to all required_types
EXPR_REGISTRY: Dict[str, List[Tuple[Type[Expr], Dict, float]]] = {
    # '*' represents any-type expressions, through specifying required_types
    '*': [
        (ColumnRef, {}, 2),
    ],
    'int': [
        (IntLiteral,      {}, 1),
        (ArrayMaxFunc,    {'required_element_types': ['int']}, 0.3),
        (ArrayMinFunc,    {'required_element_types': ['int']}, 0.3),
        (CaseWhenFunc,    {'required_value_types': ['int']}, 0.3),
        (UDFAbsInt,       {}, 0.3),
        (UDFSquareInt,    {}, 0.2),
        (UDFNegateInt,    {}, 0.2),
        (UDFStrLen,       {}, 0.2),
        (LengthFunc,      {}, 0.4),
        (AsciiFunc,       {}, 0.3),
        (InstrFunc,       {}, 0.3),
        (BitLengthFunc,   {}, 0.3),
        (CharLengthFunc,  {}, 0.3),
        (OctetLengthFunc, {}, 0.3),
        # datetime → int
        (YearFunc,        {}, 0.3),
        (MonthFunc,       {}, 0.3),
        (DayOfMonthFunc,  {}, 0.3),
        (WeekOfYearFunc,  {}, 0.2),
        (DayOfWeekFunc,   {}, 0.2),
        (DayOfYearFunc,   {}, 0.2),
        (HourFunc,        {}, 0.2),
        (MinuteFunc,      {}, 0.2),
        (SecondFunc,      {}, 0.2),
        (DateDiffFunc,    {}, 0.2),
    ],
    'float': [
        (FloatLiteral,  {}, 1),
        (ArrayMaxFunc,  {'required_element_types': ['float']}, 0.3),
        (ArrayMinFunc,  {'required_element_types': ['float']}, 0.3),
        (CaseWhenFunc,  {'required_value_types': ['float']}, 0.3),
    ],
    'double': [
        (UDFNegateDouble, {}, 0.3),
        (ArrayMaxFunc,    {'required_element_types': ['double']}, 0.3),
        (ArrayMinFunc,    {'required_element_types': ['double']}, 0.3),
        (CaseWhenFunc,    {'required_value_types': ['double']}, 0.3),
    ],
    'date': [
        (DateAddFunc,    {}, 0.5),
        (DateSubFunc,    {}, 0.5),
        (AddMonthsFunc,  {}, 0.5),
        (CaseWhenFunc,   {'required_value_types': ['date']}, 0.3),
    ],
    'timestamp': [
        (FromUtcTimestampFunc, {}, 0.4),
        (CaseWhenFunc,         {'required_value_types': ['timestamp']}, 0.3),
    ],
    'string': [
        (StringLiteral,      {}, 1),
        (UDFStrUpper,        {}, 0.3),
        (UDFStrLower,        {}, 0.3),
        (UDFStrReverse,      {}, 0.2),
        (UDFStrStrip,        {}, 0.2),
        (DateFormatFunc,     {}, 0.3),
        (LowerFunc,          {}, 0.5),
        (UpperFunc,          {}, 0.5),
        (InitcapFunc,        {}, 0.3),
        (ReverseFunc,        {}, 0.3),
        (TrimFunc,           {}, 0.3),
        (LTrimFunc,          {}, 0.2),
        (RTrimFunc,          {}, 0.2),
        (RepeatFunc,         {}, 0.3),
        (SubstringFunc,      {}, 0.4),
        (SubstringIndexFunc, {}, 0.3),
        (LPadFunc,           {}, 0.3),
        (RPadFunc,           {}, 0.3),
        (RegexpReplaceFunc,  {}, 0.3),
        (OverlayFunc,        {}, 0.3),
        (LeftFunc,           {}, 0.3),
        (RightFunc,          {}, 0.3),
        (ReplaceFunc,        {}, 0.3),
        (ArrayMaxFunc,       {'required_element_types': ['string']}, 0.3),
        (ArrayMinFunc,       {'required_element_types': ['string']}, 0.3),
        (ArrayJoinFunc,      {}, 0.3),
        (CaseWhenFunc,       {'required_value_types': ['string']}, 0.3),
    ],
    'bool': [
        (ComparisonExpr, {'left_types': ['int', 'float', 'double'], 'right_types': ['int', 'float', 'double']}, 1),
        (UDFIsEven,      {}, 0.2),
        (UDFIsPositive,  {}, 0.2),
        (UDFIsNull,      {}, 0.15),
        (ExistsFunc,          {}, 0.3),
        (ForallFunc,          {}, 0.3),
        (ArrayContainsFunc,   {}, 0.3),
        (ArraysOverlapFunc,   {}, 0.3),
        (EqualNullSafeFunc,   {}, 0.3),
        (CaseWhenFunc,        {'required_value_types': ['bool']}, 0.3),
        (IsNaNFunc,      {'base_types': ['int', 'float', 'double']}, 0.5),
        (IsNullFunc,     {'base_types': ['int', 'float', 'double']}, 0.5),
        (IsNotNullFunc,  {'base_types': ['int', 'float', 'double']}, 0.5),
        (IsInExpr,       {}, 0.5),
        (NotIsInExpr,    {}, 0.5),
        (LikeExpr,       {}, 0.3),
        (RLikeExpr,      {}, 0.3),
        (ContainsFunc,   {}, 0.3),
        (StartsWithFunc, {}, 0.3),
        (EndsWithFunc,   {}, 0.3),
        (NotExpr,        {}, 0.3),
        (AndExpr,        {}, 0.2),
        (OrExpr,         {}, 0.2),
        (BetweenExpr,    {}, 0.4),
    ],
    'array': [
        (SplitFunc,           {}, 1),
        (TransformFunc,       {}, 0.4),
        (FilterArrayFunc,     {}, 0.4),
        (ArrayDistinctFunc,   {}, 0.4),
        (ArrayRemoveFunc,     {}, 0.4),
        (ArrayRepeatFunc,     {}, 0.3),
        (ArrayInsertFunc,     {}, 0.3),
        (ArrayExceptFunc,     {}, 0.4),
        (ArrayIntersectFunc,  {}, 0.4),
        (ArrayUnionFunc,      {}, 0.4),
    ],
}

@dataclass
class ExprFactory:
    """Unified expression factory that generates expressions of required types."""

    required_types: List[str]
    MAX_TRIES: int = 10
    MAX_DEPTH: int = 5

    def get_expr(self, ctx, from_tables: List[str], rem_depth: int = None, **kwargs) -> Expr:
        """Generate an expression of one of the required types.

        Args:
            ctx: GenContext
            from_tables: List of table names to select columns from
            rem_depth: Remaining depth for nested expressions (default: MAX_DEPTH)
            **kwargs: Additional arguments to pass to decide_parameters

        Returns:
            An Expr instance with decide_parameters() already called
        """
        if rem_depth is None:
            rem_depth = self.MAX_DEPTH

        if rem_depth <= 0:
            raise GenerationError("Maximum expression depth reached")

        for attempt in range(self.MAX_TRIES):
            try:
                return self._get_expr(ctx, from_tables, rem_depth - 1, **kwargs)
            except GenerationError as e:
                if attempt == self.MAX_TRIES - 1:
                    raise e

    def _get_expr(self, ctx, from_tables: List[str], rem_depth: int, **kwargs) -> Expr:
        """Internal method to generate a single expression."""
        # Collect eligible expr classes from registry
        weighted_choices = []

        # Add entries from requested types
        for req_type in self.required_types:
            if req_type in EXPR_REGISTRY:
                for cls, params, weight in EXPR_REGISTRY[req_type]:
                    weighted_choices.append(((cls, params), weight))

        # Only add '*' entries if '*' is explicitly requested in required_types
        if '*' in EXPR_REGISTRY:
            for cls, params, weight in EXPR_REGISTRY['*']:
                weighted_choices.append(((cls, params), weight))

        if not weighted_choices:
            raise GenerationError(f"No expression choices available for types: {self.required_types}")

        # Sample an expression class and its default params
        chosen_expr_class, default_params = sample_from_with_weights(weighted_choices)

        # Prepare parameters for the chosen expression
        expr_params = dict(default_params)  # Copy default params

        # For ColumnRef from '*', pass the required_types to constrain the column selection
        if chosen_expr_class == ColumnRef and '*' in self.required_types:
            # If user explicitly asked for '*', don't constrain
            pass
        elif chosen_expr_class == ColumnRef:
            # If user asked for specific types (e.g., 'int', 'bool'), ColumnRef should be constrained to those types
            expr_params['required_types'] = self.required_types

        # Create the expression and decide its parameters
        expr = chosen_expr_class()
        return expr.decide_parameters(ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **{**kwargs, **expr_params})