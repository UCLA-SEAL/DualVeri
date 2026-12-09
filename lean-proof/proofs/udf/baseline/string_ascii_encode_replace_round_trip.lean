import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def string_ascii_encode_replace_round_tripBuiltin : Expr String String :=
  Expr.compose (Expr.cast : Expr String ByteArray)
    (Expr.cast : Expr ByteArray String)

noncomputable def string_ascii_encode_replace_round_tripUdf : Expr String String :=
  Expr.udf "string_ascii_encode_replace_round_trip" (fun x => some x)

theorem string_ascii_encode_replace_round_trip_cast_id (x : String) :
    (Castable.cast (Castable.cast x : ByteArray) : String) = x := by
  cases x with
  | ofByteArray b hb =>
      unfold Castable.cast
      dsimp [instCastableStringByteArray, instCastableByteArrayString]
      simp [String.fromUTF8?, hb, String.fromUTF8]

theorem string_ascii_encode_replace_round_trip_funcEq (x : String) :
    runExpr string_ascii_encode_replace_round_tripBuiltin x =
      runExpr string_ascii_encode_replace_round_tripUdf x := by
  simp [string_ascii_encode_replace_round_tripBuiltin,
    string_ascii_encode_replace_round_tripUdf, runExpr,
    string_ascii_encode_replace_round_trip_cast_id]

noncomputable def string_ascii_encode_replace_round_tripRowBuiltin
    {RowSchema : Schema} {name : ColName}
    (col : ColumnRef RowSchema name String) : Expr (Row RowSchema) String :=
  Expr.compose (Expr.col col) string_ascii_encode_replace_round_tripBuiltin

noncomputable def string_ascii_encode_replace_round_tripRowUdf
    {RowSchema : Schema} {name : ColName}
    (col : ColumnRef RowSchema name String) : Expr (Row RowSchema) String :=
  Expr.compose (Expr.col col) string_ascii_encode_replace_round_tripUdf

theorem string_ascii_encode_replace_round_trip_row_funcEq
    {RowSchema : Schema} {name : ColName}
    (col : ColumnRef RowSchema name String) (row : Row RowSchema) :
    runExpr (string_ascii_encode_replace_round_tripRowBuiltin col) row =
      runExpr (string_ascii_encode_replace_round_tripRowUdf col) row := by
  simp [string_ascii_encode_replace_round_tripRowBuiltin,
    string_ascii_encode_replace_round_tripRowUdf, runExpr,
    string_ascii_encode_replace_round_trip_funcEq]

theorem string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem string_ascii_encode_replace_round_trip_withColumnUpdate
    {RowSchema : Schema} {In Out : Type} (updateName inputName : ColName)
    {oldType : Type} [FindCol RowSchema updateName oldType]
    (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof) String)).toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate updateName
        (string_ascii_encode_replace_round_tripRowBuiltin col)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate updateName
        (string_ascii_encode_replace_round_tripRowUdf col)) post) input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact string_ascii_encode_replace_round_trip_row_funcEq col

theorem string_ascii_encode_replace_round_trip_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (addName inputName : ColName)
    (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := addName, type := String }])).toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd addName
        (string_ascii_encode_replace_round_tripRowBuiltin col)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd addName
        (string_ascii_encode_replace_round_tripRowUdf col)) post) input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  exact string_ascii_encode_replace_round_trip_row_funcEq col

noncomputable def string_ascii_encode_replace_round_tripRow1Builtin
    {RowSchema : Schema} {inputName : ColName} (outName : ColName)
    (col : ColumnRef RowSchema inputName String) :
    Expr (Row RowSchema) (Row [{ name := outName, type := String }]) :=
  Expr.consRow outName
    (string_ascii_encode_replace_round_tripRowBuiltin col) Expr.nilRow

noncomputable def string_ascii_encode_replace_round_tripRow1Udf
    {RowSchema : Schema} {inputName : ColName} (outName : ColName)
    (col : ColumnRef RowSchema inputName String) :
    Expr (Row RowSchema) (Row [{ name := outName, type := String }]) :=
  Expr.consRow outName
    (string_ascii_encode_replace_round_tripRowUdf col) Expr.nilRow

theorem string_ascii_encode_replace_round_trip_row1_funcEq
    {RowSchema : Schema} {inputName : ColName} (outName : ColName)
    (col : ColumnRef RowSchema inputName String) (row : Row RowSchema) :
    runExpr (string_ascii_encode_replace_round_tripRow1Builtin outName col)
        row =
      runExpr (string_ascii_encode_replace_round_tripRow1Udf outName col) row := by
  simp [string_ascii_encode_replace_round_tripRow1Builtin,
    string_ascii_encode_replace_round_tripRow1Udf, runExpr,
    string_ascii_encode_replace_round_trip_row_funcEq]

theorem string_ascii_encode_replace_round_trip_select
    {RowSchema : Schema} {In Out : Type} (outName inputName : ColName)
    (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := String }]).toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (string_ascii_encode_replace_round_tripRow1Builtin outName col)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (string_ascii_encode_replace_round_tripRow1Udf outName col)) post)
      input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  exact string_ascii_encode_replace_round_trip_row1_funcEq outName col

theorem string_ascii_encode_replace_round_trip_orderBy
    {RowSchema : Schema} {In Out : Type} (inputName : ColName)
    (ascending : Bool) (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (string_ascii_encode_replace_round_tripRowBuiltin col) ascending]) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (string_ascii_encode_replace_round_tripRowUdf col) ascending]) post)
      input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    string_ascii_encode_replace_round_trip_row_funcEq]

theorem string_ascii_encode_replace_round_trip_groupBy
    {RowSchema : Schema} {In Out : Type} (keyName inputName : ColName)
    [DecidableEq (Row [{ name := keyName, type := String }])]
    (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := keyName, type := String }] RowSchema).toType
        Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (string_ascii_encode_replace_round_tripRow1Builtin keyName col)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (string_ascii_encode_replace_round_tripRow1Udf keyName col)) post)
      input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  exact string_ascii_encode_replace_round_trip_row1_funcEq keyName col

theorem string_ascii_encode_replace_round_trip_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (keyName inputName : ColName)
    [DecidableEq (Row [{ name := keyName, type := String }])]
    (col : ColumnRef RowSchema inputName String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (string_ascii_encode_replace_round_tripRow1Builtin keyName col)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (string_ascii_encode_replace_round_tripRow1Udf keyName col)) post)
      input := by
  apply string_ascii_encode_replace_round_trip_pipeline_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  exact string_ascii_encode_replace_round_trip_row1_funcEq keyName col
