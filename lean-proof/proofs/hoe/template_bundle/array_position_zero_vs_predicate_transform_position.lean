import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def array_position_zero_vs_predicate_transform_positionLhs :
    Expr (List (Option Int)) (Option Nat) :=
  Expr.arrayPosition
    (Expr.transform
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.eq
        (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)))))
    (Expr.lit (some true))

def array_position_zero_vs_predicate_transform_positionRhs :
    Expr (List (Option Int)) (Option Nat) :=
  Expr.arrayPosition
    (Expr.id : Expr (List (Option Int)) (List (Option Int)))
    (Expr.lit (some (0 : Int)))

theorem array_position_zero_vs_predicate_transform_position_idxOf? :
    ∀ xs : List (Option Int),
      @List.idxOf? (Option Bool) instBEqOfDecidableEq (some true)
          (xs.map fun a => some (a == some (0 : Int))) =
        @List.idxOf? (Option Int) instBEqOfDecidableEq (some (0 : Int)) xs := by
  intro xs
  induction xs with
  | nil => simp [List.idxOf?]
  | cons x xs ih =>
      simp [List.idxOf?_cons, ih]

theorem array_position_zero_vs_predicate_transform_position_funcEq :
    array_position_zero_vs_predicate_transform_positionLhs ≃
      array_position_zero_vs_predicate_transform_positionRhs := by
  intro xs
  simpa [array_position_zero_vs_predicate_transform_positionLhs,
    array_position_zero_vs_predicate_transform_positionRhs, runExpr]
    using array_position_zero_vs_predicate_transform_position_idxOf? xs

def array_position_zero_vs_predicate_transform_position :
    HoePair (List (Option Int)) (Option Nat) where
  lhs := array_position_zero_vs_predicate_transform_positionLhs
  rhs := array_position_zero_vs_predicate_transform_positionRhs
  funcEq := array_position_zero_vs_predicate_transform_position_funcEq

theorem array_position_zero_vs_predicate_transform_position_withColumnUpdate :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (col_name : ColName)
      [FindCol RowSchema col_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat
          (Schema.replaceAt FindCol.proof (Option Nat))).toType
        PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.withColumnUpdate col_name
                ((Expr.byName col_name).compose
                  array_position_zero_vs_predicate_transform_positionLhs))
              Pipeline.nil +++
            post)
          input =
        runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.withColumnUpdate col_name
                ((Expr.byName col_name).compose
                  array_position_zero_vs_predicate_transform_positionRhs))
              Pipeline.nil +++
            post)
          input := by
  exact
    array_position_zero_vs_predicate_transform_position.rewriteWithColumnUpdate

theorem array_position_zero_vs_predicate_transform_position_withColumnAdd :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := Option Nat }])).toType
        PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.withColumnAdd out_name
                ((Expr.byName in_name).compose
                  array_position_zero_vs_predicate_transform_positionLhs))
              Pipeline.nil +++
            post)
          input =
        runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.withColumnAdd out_name
                ((Expr.byName in_name).compose
                  array_position_zero_vs_predicate_transform_positionRhs))
              Pipeline.nil +++
            post)
          input := by
  exact
    array_position_zero_vs_predicate_transform_position.rewriteWithColumnAdd

theorem array_position_zero_vs_predicate_transform_position_select :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat [{ name := out_name, type := Option Nat }]).toType
        PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  ((Expr.byName in_name).compose
                    array_position_zero_vs_predicate_transform_positionLhs)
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
                    array_position_zero_vs_predicate_transform_positionRhs)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
          input := by
  exact array_position_zero_vs_predicate_transform_position.rewriteSelect

theorem array_position_zero_vs_predicate_transform_position_orderBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [Ord (Option Nat)]
      (ascending : Bool)
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  ((Expr.byName in_name).compose
                    array_position_zero_vs_predicate_transform_positionLhs)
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
                    array_position_zero_vs_predicate_transform_positionRhs)
                  ascending])
              Pipeline.nil +++
            post)
          input := by
  exact array_position_zero_vs_predicate_transform_position.rewriteOrderBy

theorem array_position_zero_vs_predicate_transform_position_groupBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [DecidableEq (Row [{ name := out_name, type := Option Nat }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.grouped [{ name := out_name, type := Option Nat }]
          RowSchema).toType
        PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.groupBy
                (Expr.consRow out_name
                  ((Expr.byName in_name).compose
                    array_position_zero_vs_predicate_transform_positionLhs)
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
                    array_position_zero_vs_predicate_transform_positionRhs)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
          input := by
  exact array_position_zero_vs_predicate_transform_position.rewriteGroupBy

theorem array_position_zero_vs_predicate_transform_position_dropDuplicates :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name key_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [DecidableEq (Row [{ name := key_name, type := Option Nat }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
          (pre +++
            Pipeline.consOp
              (DFOp.dropDuplicates
                (Expr.consRow key_name
                  ((Expr.byName in_name).compose
                    array_position_zero_vs_predicate_transform_positionLhs)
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
                    array_position_zero_vs_predicate_transform_positionRhs)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
          input := by
  exact array_position_zero_vs_predicate_transform_position.rewriteDropDuplicates
