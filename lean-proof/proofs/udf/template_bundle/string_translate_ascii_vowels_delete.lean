import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

set_option linter.flexible false


def string_translate_ascii_vowels_deleteMap (c : Char) : Option Char :=
  if c = 'a' then some '4'
  else if c = 'e' then some '3'
  else if c = 'i' then some '1'
  else if c = 'o' then some '0'
  else if c = 'u' then none
  else if c = 'y' then none
  else some c

lemma string_translate_ascii_vowels_deleteMap_eq (c : Char) :
    string_translate_ascii_vowels_deleteMap c =
      (match List.findIdx? (fun x => x == c) ['a', 'e', 'i', 'o', 'u', 'y'] with
      | none => some c
      | some i => ['4', '3', '1', '0'][i]?) := by
  by_cases ha : c = 'a'
  · subst c
    decide
  by_cases he : c = 'e'
  · subst c
    decide
  by_cases hi : c = 'i'
  · subst c
    decide
  by_cases ho : c = 'o'
  · subst c
    decide
  by_cases hu : c = 'u'
  · subst c
    decide
  by_cases hy : c = 'y'
  · subst c
    decide
  · have ha' : ¬ 'a' = c := by
      intro h
      exact ha h.symm
    have he' : ¬ 'e' = c := by
      intro h
      exact he h.symm
    have hi' : ¬ 'i' = c := by
      intro h
      exact hi h.symm
    have ho' : ¬ 'o' = c := by
      intro h
      exact ho h.symm
    have hu' : ¬ 'u' = c := by
      intro h
      exact hu h.symm
    have hy' : ¬ 'y' = c := by
      intro h
      exact hy h.symm
    simp [string_translate_ascii_vowels_deleteMap, ha, he, hi, ho, hu, hy,
      List.findIdx?, List.findIdx?.go, BEq.beq, ha', he', hi', ho', hu', hy']

def string_translate_ascii_vowels_deleteBuiltin : Expr String String :=
  Expr.translate Expr.id (Expr.lit "aeiouy") (Expr.lit "4310")

def string_translate_ascii_vowels_deleteFun (x : String) : Option String :=
  some <| String.ofList <|
    x.toList.filterMap string_translate_ascii_vowels_deleteMap

def string_translate_ascii_vowels_deleteUdf : Expr String String :=
  Expr.udf "string_translate_ascii_vowels_delete"
    string_translate_ascii_vowels_deleteFun

lemma string_translate_ascii_vowels_delete_funcEq :
    ∀ x, runExpr string_translate_ascii_vowels_deleteUdf x =
      runExpr string_translate_ascii_vowels_deleteBuiltin x := by
  intro x
  simp [string_translate_ascii_vowels_deleteUdf,
    string_translate_ascii_vowels_deleteBuiltin,
    string_translate_ascii_vowels_deleteFun, runExpr, String.translate]
  apply congrArg String.ofList
  apply List.filterMap_congr
  intro c _hc
  exact string_translate_ascii_vowels_deleteMap_eq c

def string_translate_ascii_vowels_delete : UdfPair String String where
  builtin := string_translate_ascii_vowels_deleteBuiltin
  udf := string_translate_ascii_vowels_deleteUdf
  funcEq := string_translate_ascii_vowels_delete_funcEq

theorem string_translate_ascii_vowels_delete_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_translate_ascii_vowels_deleteBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_translate_ascii_vowels_deleteUdf))
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteWithColumnUpdate
    col_name pre post input

theorem string_translate_ascii_vowels_delete_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_translate_ascii_vowels_deleteBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_translate_ascii_vowels_deleteUdf))
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_translate_ascii_vowels_delete_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      [{ name := out_name, type := String }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_translate_ascii_vowels_deleteBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_translate_ascii_vowels_deleteUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteSelect
    in_name out_name pre post input

theorem string_translate_ascii_vowels_delete_rewriteOrderBy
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
                string_translate_ascii_vowels_deleteBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose string_translate_ascii_vowels_deleteUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteOrderBy
    in_name ascending pre post input

theorem string_translate_ascii_vowels_delete_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := String }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_translate_ascii_vowels_deleteBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_translate_ascii_vowels_deleteUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteGroupBy
    in_name out_name pre post input

theorem string_translate_ascii_vowels_delete_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := key_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_translate_ascii_vowels_deleteBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose string_translate_ascii_vowels_deleteUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_translate_ascii_vowels_delete.rewriteDropDuplicates
    in_name key_name pre post input
