import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

set_option linter.unusedSimpArgs false
set_option linter.flexible false

namespace StringLikeAnyCharGapAtoB

lemma like_percent (xs : List Char) :
    matchLike '\\' ['%'] xs = true := by
  induction xs with
  | nil =>
      simp [matchLike, matchLike._unary.eq_def]
  | cons _ xs ih =>
      simp [matchLike, matchLike._unary.eq_def, ih]

lemma like_b_percent (xs : List Char) :
    matchLike '\\' ['b', '%'] xs =
      match xs with
      | [] => false
      | c :: _ => c == 'b' := by
  cases xs with
  | nil =>
      simp [matchLike, matchLike._unary.eq_def]
  | cons _ _ =>
      simp [matchLike, matchLike._unary.eq_def, like_percent]

lemma like_u_b_percent (xs : List Char) :
    matchLike '\\' ['_', 'b', '%'] xs =
      match xs with
      | [] => false
      | _ :: [] => false
      | _ :: c :: _ => c == 'b' := by
  cases xs with
  | nil =>
      simp [matchLike, matchLike._unary.eq_def]
  | cons _ cs =>
      cases cs with
      | nil =>
          simp [matchLike, matchLike._unary.eq_def]
      | cons _ _ =>
          simp [matchLike, matchLike._unary.eq_def, like_b_percent]

def hasAAnyBWithOneGap : List Char → Bool
  | c₁ :: c₂ :: c₃ :: cs =>
      (c₁ == 'a' && c₃ == 'b') || hasAAnyBWithOneGap (c₂ :: c₃ :: cs)
  | _ => false

lemma like_string_scan (xs : List Char) :
    matchLike '\\' "%a_b%".toList xs = hasAAnyBWithOneGap xs := by
  induction xs with
  | nil =>
      simp [matchLike, matchLike._unary.eq_def, hasAAnyBWithOneGap]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [matchLike, matchLike._unary.eq_def, hasAAnyBWithOneGap]
      | cons y ys =>
          cases ys with
          | nil =>
              simp [matchLike, matchLike._unary.eq_def, hasAAnyBWithOneGap]
          | cons z zs =>
              simp only [hasAAnyBWithOneGap]
              rw [← ih]
              simp [matchLike, matchLike._unary.eq_def, like_percent,
                like_b_percent, like_u_b_percent]

end StringLikeAnyCharGapAtoB

open StringLikeAnyCharGapAtoB

def string_like_any_char_gap_ato_bBuiltin : Expr String Bool :=
  Expr.like Expr.id (Expr.lit "%a_b%") '\\'

def string_like_any_char_gap_ato_bUdf : Expr String Bool :=
  Expr.udf "string_like_any_char_gap_ato_b" fun x =>
    some (hasAAnyBWithOneGap x.toList)

theorem string_like_any_char_gap_ato_b_funcEq (x : String) :
    runExpr string_like_any_char_gap_ato_bUdf x =
      runExpr string_like_any_char_gap_ato_bBuiltin x := by
  simp [runExpr, string_like_any_char_gap_ato_bUdf,
    string_like_any_char_gap_ato_bBuiltin]
  exact (like_string_scan x.toList).symm

def string_like_any_char_gap_ato_b : UdfPair String Bool where
  builtin := string_like_any_char_gap_ato_bBuiltin
  udf := string_like_any_char_gap_ato_bUdf
  funcEq := string_like_any_char_gap_ato_b_funcEq

theorem string_like_any_char_gap_ato_b_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_like_any_char_gap_ato_bBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose string_like_any_char_gap_ato_bUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteWithColumnUpdate
    col_name pre post input

theorem string_like_any_char_gap_ato_b_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              string_like_any_char_gap_ato_bBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteFilter in_name pre post input

theorem string_like_any_char_gap_ato_b_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_like_any_char_gap_ato_bBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_like_any_char_gap_ato_b_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_like_any_char_gap_ato_bBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteSelect
    in_name out_name pre post input

theorem string_like_any_char_gap_ato_b_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String]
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
                string_like_any_char_gap_ato_bBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteOrderBy
    in_name ascending pre post input

theorem string_like_any_char_gap_ato_b_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Bool }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_like_any_char_gap_ato_bBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteGroupBy
    in_name out_name pre post input

theorem string_like_any_char_gap_ato_b_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_like_any_char_gap_ato_bBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose string_like_any_char_gap_ato_bUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_like_any_char_gap_ato_b.rewriteDropDuplicates
    in_name key_name pre post input
