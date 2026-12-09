import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

abbrev ArrayPositionZeroDoubleReverseInput := List (Option Int)
abbrev ArrayPositionZeroDoubleReverseOutput := Option Nat

def array_position_zero_double_reverseLhs :
    Expr ArrayPositionZeroDoubleReverseInput
      ArrayPositionZeroDoubleReverseOutput :=
  Expr.arrayPosition
    (((Expr.id : Expr ArrayPositionZeroDoubleReverseInput
        ArrayPositionZeroDoubleReverseInput).compose
      (Expr.reverse : Expr ArrayPositionZeroDoubleReverseInput
        ArrayPositionZeroDoubleReverseInput)).compose
      (Expr.reverse : Expr ArrayPositionZeroDoubleReverseInput
        ArrayPositionZeroDoubleReverseInput))
    (Expr.lit (some (0 : Int) : Option Int))

def array_position_zero_double_reverseRhs :
    Expr ArrayPositionZeroDoubleReverseInput
      ArrayPositionZeroDoubleReverseOutput :=
  Expr.arrayPosition
    (Expr.id : Expr ArrayPositionZeroDoubleReverseInput
      ArrayPositionZeroDoubleReverseInput)
    (Expr.lit (some (0 : Int) : Option Int))

theorem array_position_zero_double_reverse_funcEq :
    array_position_zero_double_reverseLhs ≃
      array_position_zero_double_reverseRhs := by
  intro xs
  simp [array_position_zero_double_reverseLhs,
    array_position_zero_double_reverseRhs, runExpr]

def array_position_zero_double_reverse :
    HoePair ArrayPositionZeroDoubleReverseInput
      ArrayPositionZeroDoubleReverseOutput :=
  { lhs := array_position_zero_double_reverseLhs
    rhs := array_position_zero_double_reverseRhs
    funcEq := array_position_zero_double_reverse_funcEq }

theorem array_position_zero_double_reverse_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name ArrayPositionZeroDoubleReverseInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt (FindCol.proof (RowSchema := RowSchema)
          (name := col_name)
          (ColType := ArrayPositionZeroDoubleReverseInput))
          ArrayPositionZeroDoubleReverseOutput)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_position_zero_double_reverseLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_position_zero_double_reverseRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteWithColumnUpdate
    col_name pre post input

theorem array_position_zero_double_reverse_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrayPositionZeroDoubleReverseInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕
          [{ name := out_name,
             type := ArrayPositionZeroDoubleReverseOutput }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_position_zero_double_reverseLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_position_zero_double_reverseRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteWithColumnAdd
    in_name out_name pre post input

theorem array_position_zero_double_reverse_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrayPositionZeroDoubleReverseInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        [{ name := out_name,
           type := ArrayPositionZeroDoubleReverseOutput }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteSelect
    in_name out_name pre post input

theorem array_position_zero_double_reverse_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name ArrayPositionZeroDoubleReverseInput]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseLhs)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteOrderBy
    in_name ascending pre post input

theorem array_position_zero_double_reverse_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrayPositionZeroDoubleReverseInput]
    [DecidableEq
      (Row [{ name := out_name,
              type := ArrayPositionZeroDoubleReverseOutput }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped
        [{ name := out_name,
           type := ArrayPositionZeroDoubleReverseOutput }]
        RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteGroupBy
    in_name out_name pre post input

theorem array_position_zero_double_reverse_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name ArrayPositionZeroDoubleReverseInput]
    [DecidableEq
      (Row [{ name := key_name,
              type := ArrayPositionZeroDoubleReverseOutput }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                array_position_zero_double_reverseRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_position_zero_double_reverse.rewriteDropDuplicates
    in_name key_name pre post input
