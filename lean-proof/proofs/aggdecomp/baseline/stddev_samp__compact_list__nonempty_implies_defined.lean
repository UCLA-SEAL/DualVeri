import LeanDBProof.Basic

namespace LeanDBProof

abbrev StddevSampValueName : ColName := "stddev_samp"
abbrev CompactValuesName : ColName := "compact_values"
abbrev CompactCountName : ColName := "compact_count"
abbrev CompactAnyName : ColName := "compact_any"

def AggSchema : Schema :=
  [⟨StddevSampValueName, Real⟩]

def RecombineSchema : Schema :=
  [ ⟨CompactValuesName, List Real⟩
  , ⟨CompactCountName, Nat⟩
  , ⟨CompactAnyName, Bool⟩
  ]

def stddev_samp {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName Real] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow StddevSampValueName
    (Expr.when
      (Expr.lt (Expr.count colName) (Expr.lit 2))
      (Expr.null : Expr (Database RowSchema) Real)
      (Expr.lit 0))
    Expr.nilRow

def compact_list {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema) → Row RecombineSchema :=
  fun db =>
    let vals := db.filterMap fun row =>
      Row.getCol (ColumnRef.appendRight KeySchema ColumnRef.head) row
    (some vals, some vals.length, some (!vals.isEmpty), ())

def nonempty_implies_defined :
    Option (Row AggSchema) → Row RecombineSchema → Prop :=
  fun global rec =>
    Row.getCol
        (ColumnRef.tail (ColumnRef.tail ColumnRef.head)) rec = some true →
      global.isSome

theorem runExpr_stddev_samp_isSome
    {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName Real] (db : Database RowSchema) :
    (runExpr (stddev_samp (RowSchema := RowSchema) colName) db).isSome := by
  simp [stddev_samp, runExpr]
  rfl

theorem stddev_samp_compact_list_nonempty_implies_defined
    {InputSchema RowSchema KeySchema : Schema}
    (colName : ColName) [FindCol RowSchema colName Real]
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline (Database InputSchema) (Database RowSchema))
    (input : Database InputSchema)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    nonempty_implies_defined
      (runExpr (stddev_samp (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (compact_list (KeySchema := KeySchema)
        (runPipeline
          (pre +++
            Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg (stddev_samp (RowSchema := RowSchema) colName))
                Pipeline.nil))
          input)) := by
  intro _
  exact runExpr_stddev_samp_isSome colName (runPipeline pre input)

end LeanDBProof
