import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

def int_bitwise_not_twos_complement_identityBuiltin : Expr Int Int :=
  Expr.bitwiseNot

def int_bitwise_not_twos_complement_identityUdf : Expr Int Int :=
  Expr.udf "int_bitwise_not_twos_complement_identity"
    (fun x : Int => some (-x - 1))

theorem int_bitwise_not_twos_complement_identity_funcEq (x : Int) :
    runExpr int_bitwise_not_twos_complement_identityBuiltin x =
      runExpr int_bitwise_not_twos_complement_identityUdf x := by
  simp [int_bitwise_not_twos_complement_identityBuiltin,
    int_bitwise_not_twos_complement_identityUdf, runExpr]

def int_bitwise_not_twos_complement_identityBuiltinCol {RowSchema : Schema}
    (name : ColName) [FindCol RowSchema name Int] : Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName name)
    int_bitwise_not_twos_complement_identityBuiltin

def int_bitwise_not_twos_complement_identityUdfCol {RowSchema : Schema}
    (name : ColName) [FindCol RowSchema name Int] : Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName name)
    int_bitwise_not_twos_complement_identityUdf

theorem int_bitwise_not_twos_complement_identity_colEq {RowSchema : Schema}
    (name : ColName) [FindCol RowSchema name Int] (row : Row RowSchema) :
    runExpr (int_bitwise_not_twos_complement_identityBuiltinCol name) row =
      runExpr (int_bitwise_not_twos_complement_identityUdfCol name) row := by
  simp [int_bitwise_not_twos_complement_identityBuiltinCol,
    int_bitwise_not_twos_complement_identityUdfCol, runExpr,
    int_bitwise_not_twos_complement_identity_funcEq]

def int_bitwise_not_twos_complement_identityBuiltinRow {RowSchema : Schema}
    (src out : ColName) [FindCol RowSchema src Int] :
    Expr (Row RowSchema) (Row [⟨out, Int⟩]) :=
  Expr.consRow out
    (int_bitwise_not_twos_complement_identityBuiltinCol src) Expr.nilRow

def int_bitwise_not_twos_complement_identityUdfRow {RowSchema : Schema}
    (src out : ColName) [FindCol RowSchema src Int] :
    Expr (Row RowSchema) (Row [⟨out, Int⟩]) :=
  Expr.consRow out
    (int_bitwise_not_twos_complement_identityUdfCol src) Expr.nilRow

theorem int_bitwise_not_twos_complement_identity_rowEq {RowSchema : Schema}
    (src out : ColName) [FindCol RowSchema src Int] (row : Row RowSchema) :
    runExpr (int_bitwise_not_twos_complement_identityBuiltinRow src out) row =
      runExpr (int_bitwise_not_twos_complement_identityUdfRow src out) row := by
  simp [int_bitwise_not_twos_complement_identityBuiltinRow,
    int_bitwise_not_twos_complement_identityUdfRow, runExpr,
    int_bitwise_not_twos_complement_identity_colEq]

theorem pipeline_context_of_DFOp_equiv {InputKind OutputKind : DataKind}
    {In Out : Type} {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt) (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (fun y => runPipeline post y) (opEq (runPipeline pre x))

theorem int_bitwise_not_twos_complement_identity_withColumnUpdate
    {RowSchema : Schema} {In Out α : Type} (src target : ColName)
    [FindCol RowSchema src Int] [finder : FindCol RowSchema target α]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Int)) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate (finder := finder) target
        (int_bitwise_not_twos_complement_identityBuiltinCol src)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate (finder := finder) target
        (int_bitwise_not_twos_complement_identityUdfCol src)) post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext target
      (int_bitwise_not_twos_complement_identity_colEq src)) pre post x

theorem int_bitwise_not_twos_complement_identity_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (src newName : ColName)
    [FindCol RowSchema src Int] (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [⟨newName, Int⟩])) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        (int_bitwise_not_twos_complement_identityBuiltinCol src)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        (int_bitwise_not_twos_complement_identityUdfCol src)) post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (int_bitwise_not_twos_complement_identity_colEq src)) pre post x

theorem int_bitwise_not_twos_complement_identity_select
    {RowSchema : Schema} {In Out : Type} (src outName : ColName)
    [FindCol RowSchema src Int] (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [⟨outName, Int⟩]) Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (int_bitwise_not_twos_complement_identityBuiltinRow src outName)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (int_bitwise_not_twos_complement_identityUdfRow src outName)) post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (int_bitwise_not_twos_complement_identity_rowEq src outName)) pre post x

theorem int_bitwise_not_twos_complement_identity_orderBy
    {RowSchema : Schema} {In Out : Type} (src : ColName) (ascending : Bool)
    [FindCol RowSchema src Int] (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (int_bitwise_not_twos_complement_identityBuiltinCol src) ascending])
      post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (int_bitwise_not_twos_complement_identityUdfCol src) ascending])
      post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp [SortKey.lexCompare, SortKey.byExpr,
        int_bitwise_not_twos_complement_identity_colEq])) pre post x

theorem int_bitwise_not_twos_complement_identity_groupBy
    {RowSchema : Schema} {In Out : Type} (src keyName : ColName)
    [FindCol RowSchema src Int] (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (GroupedDatabase [⟨keyName, Int⟩] RowSchema) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (int_bitwise_not_twos_complement_identityBuiltinRow src keyName))
      post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (int_bitwise_not_twos_complement_identityUdfRow src keyName))
      post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (int_bitwise_not_twos_complement_identity_rowEq src keyName)) pre post x

theorem int_bitwise_not_twos_complement_identity_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (src keyName : ColName)
    [FindCol RowSchema src Int] (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (int_bitwise_not_twos_complement_identityBuiltinRow src keyName))
      post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (int_bitwise_not_twos_complement_identityUdfRow src keyName))
      post) x := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (int_bitwise_not_twos_complement_identity_rowEq src keyName)) pre post x
