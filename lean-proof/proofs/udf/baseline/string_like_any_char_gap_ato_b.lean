import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

def string_like_any_char_gap_ato_bGapAny : List Char → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | c₁ :: c₂ :: c₃ :: cs =>
      (c₁ == 'a' && c₃ == 'b') ||
        string_like_any_char_gap_ato_bGapAny (c₂ :: c₃ :: cs)

def string_like_any_char_gap_ato_bBuiltin : Expr String Bool :=
  Expr.like Expr.id (Expr.lit "%a_b%") '\\'

def string_like_any_char_gap_ato_bUdf : Expr String Bool :=
  Expr.udf "string_like_any_char_gap_ato_b" fun x =>
    some (string_like_any_char_gap_ato_bGapAny x.toList)

theorem string_like_any_char_gap_ato_b_match_percent
    (xs : List Char) : matchLike '\\' ['%'] xs = true := by
  induction xs with
  | nil => simp [matchLike]
  | cons c xs ih => simp [matchLike, ih]

theorem string_like_any_char_gap_ato_b_match
    (xs : List Char) :
    matchLike '\\' ['%', 'a', '_', 'b', '%'] xs =
      string_like_any_char_gap_ato_bGapAny xs := by
  induction xs with
  | nil => simp [string_like_any_char_gap_ato_bGapAny, matchLike]
  | cons c xs ih =>
      cases xs with
      | nil => simp [string_like_any_char_gap_ato_bGapAny, matchLike]
      | cons d xs =>
          cases xs with
          | nil => simp [string_like_any_char_gap_ato_bGapAny, matchLike]
          | cons e xs =>
              simp [string_like_any_char_gap_ato_bGapAny, matchLike, ih,
                string_like_any_char_gap_ato_b_match_percent]

theorem string_like_any_char_gap_ato_b_funcEq (x : String) :
    runExpr string_like_any_char_gap_ato_bBuiltin x =
      runExpr string_like_any_char_gap_ato_bUdf x := by
  simp [string_like_any_char_gap_ato_bBuiltin,
    string_like_any_char_gap_ato_bUdf, runExpr,
    string_like_any_char_gap_ato_b_match]

theorem string_like_any_char_gap_ato_b_composeEq
    {α : Type} (e : Expr α String) (x : α) :
    runExpr (Expr.compose e string_like_any_char_gap_ato_bBuiltin) x =
      runExpr (Expr.compose e string_like_any_char_gap_ato_bUdf) x := by
  cases h : runExpr e x <;>
    simp [runExpr, h, string_like_any_char_gap_ato_b_funcEq]

abbrev StringLikeAnyCharGapAtoBKey (name : ColName) : Schema :=
  [⟨name, Bool⟩]

def string_like_any_char_gap_ato_bSome : Expr Bool (Option Bool) :=
  Expr.udf "some" fun b => some (some b)

def string_like_any_char_gap_ato_bRowExpr
    {S : Schema} (name : ColName) (e : Expr (Row S) String)
    (term : Expr String Bool) :
    Expr (Row S) (Row (StringLikeAnyCharGapAtoBKey name)) :=
  Expr.pair
    (Expr.compose (Expr.compose e term) string_like_any_char_gap_ato_bSome)
    (Expr.lit ())

theorem string_like_any_char_gap_ato_bRowExpr_eq
    {S : Schema} (name : ColName) (e : Expr (Row S) String) (row : Row S) :
    runExpr (string_like_any_char_gap_ato_bRowExpr name e
      string_like_any_char_gap_ato_bBuiltin) row =
      runExpr (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bUdf) row := by
  simp [string_like_any_char_gap_ato_bRowExpr,
    string_like_any_char_gap_ato_bSome, runExpr]
  cases h : runExpr e row <;>
    simp [h, string_like_any_char_gap_ato_b_funcEq]

theorem string_like_any_char_gap_ato_b_filter
    {In Out : Type} {S : Schema}
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.filter (Expr.compose e string_like_any_char_gap_ato_bBuiltin)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.filter (Expr.compose e string_like_any_char_gap_ato_bUdf)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_filter_equiv_of_funext
      (string_like_any_char_gap_ato_b_composeEq e))

theorem string_like_any_char_gap_ato_b_withColumnUpdate
    {In Out : Type} {S : Schema} (name : ColName) {α : Type}
    [FindCol S name α]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (Expr.compose e string_like_any_char_gap_ato_bBuiltin)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (Expr.compose e string_like_any_char_gap_ato_bUdf)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      (string_like_any_char_gap_ato_b_composeEq e))

theorem string_like_any_char_gap_ato_b_withColumnAdd
    {In Out : Type} {S : Schema} (name : ColName)
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.flat (S ⊕ [⟨name, Bool⟩])).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (Expr.compose e string_like_any_char_gap_ato_bBuiltin)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (Expr.compose e string_like_any_char_gap_ato_bUdf)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      (string_like_any_char_gap_ato_b_composeEq e))

theorem string_like_any_char_gap_ato_b_select
    {In Out : Type} {S : Schema} (name : ColName)
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.flat (StringLikeAnyCharGapAtoBKey name)).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bBuiltin)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bUdf)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (string_like_any_char_gap_ato_bRowExpr_eq name e))

theorem string_like_any_char_gap_ato_b_groupBy
    {In Out : Type} {S : Schema} (name : ColName)
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.grouped (StringLikeAnyCharGapAtoBKey name) S).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bBuiltin)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bUdf)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (string_like_any_char_gap_ato_bRowExpr_eq name e))

theorem string_like_any_char_gap_ato_b_dropDuplicates
    {In Out : Type} {S : Schema} (name : ColName)
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bBuiltin)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_like_any_char_gap_ato_bRowExpr name e
        string_like_any_char_gap_ato_bUdf)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (string_like_any_char_gap_ato_bRowExpr_eq name e))

theorem string_like_any_char_gap_ato_b_orderBy
    {In Out : Type} {S : Schema} (ascending : Bool)
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out)
    (e : Expr (Row S) String) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (Expr.compose e string_like_any_char_gap_ato_bBuiltin) ascending]) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (Expr.compose e string_like_any_char_gap_ato_bUdf) ascending]) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    string_like_any_char_gap_ato_b_composeEq]

end LeanDBProof