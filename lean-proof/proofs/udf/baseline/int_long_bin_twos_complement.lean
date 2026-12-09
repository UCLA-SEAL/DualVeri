import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def int_long_bin_twos_complementBuiltin : Expr Int String :=
  Expr.bin

def int_long_bin_twos_complementFn (x : Int) : Option String :=
  some (String.ofList (Nat.toDigits 2 x.toNat))

noncomputable def int_long_bin_twos_complementUdf : Expr Int String :=
  Expr.udf "int_long_bin_twos_complement" int_long_bin_twos_complementFn

noncomputable def int_long_bin_twos_complementOnCol
    {RowSchema : Schema} (col : ColumnRef RowSchema "a" Int)
    (e : Expr Int String) : Expr (Row RowSchema) String :=
  Expr.compose (Expr.col col) e

noncomputable def int_long_bin_twos_complementRow
    {RowSchema : Schema} (col : ColumnRef RowSchema "a" Int)
    (name : ColName) (e : Expr Int String) :
    Expr (Row RowSchema) (Row [⟨name, String⟩]) :=
  Expr.consRow name (int_long_bin_twos_complementOnCol col e) Expr.nilRow

theorem int_long_bin_twos_complement_funcEq (x : Int) :
    runExpr int_long_bin_twos_complementBuiltin x =
      runExpr int_long_bin_twos_complementUdf x := by
  rfl

theorem int_long_bin_twos_complement_withColumnUpdate
    {RowSchema : Schema} {name : ColName} {Old : Type}
    [finder : FindCol RowSchema name Old] {In Out : Type}
    (col : ColumnRef RowSchema "a" Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof String)).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.withColumnUpdate name
                (int_long_bin_twos_complementOnCol col
                  int_long_bin_twos_complementBuiltin))
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.withColumnUpdate name
                (int_long_bin_twos_complementOnCol col
                  int_long_bin_twos_complementUdf))
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl

theorem int_long_bin_twos_complement_withColumnAdd
    {RowSchema : Schema} {name : ColName} {In Out : Type}
    (col : ColumnRef RowSchema "a" Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨name, String⟩])).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.withColumnAdd name
                (int_long_bin_twos_complementOnCol col
                  int_long_bin_twos_complementBuiltin))
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.withColumnAdd name
                (int_long_bin_twos_complementOnCol col
                  int_long_bin_twos_complementUdf))
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl

theorem int_long_bin_twos_complement_select
    {RowSchema : Schema} {name : ColName} {In Out : Type}
    (col : ColumnRef RowSchema "a" Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [⟨name, String⟩]).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.select
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementBuiltin))
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.select
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementUdf))
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl

theorem int_long_bin_twos_complement_orderBy
    {RowSchema : Schema} {In Out : Type}
    (col : ColumnRef RowSchema "a" Int) (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  (int_long_bin_twos_complementOnCol col
                    int_long_bin_twos_complementBuiltin)
                  ascending])
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  (int_long_bin_twos_complementOnCol col
                    int_long_bin_twos_complementUdf)
                  ascending])
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl

theorem int_long_bin_twos_complement_groupBy
    {RowSchema : Schema} {name : ColName} {In Out : Type}
    [DecidableEq (Row [⟨name, String⟩])]
    (col : ColumnRef RowSchema "a" Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [⟨name, String⟩] RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.groupBy
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementBuiltin))
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.groupBy
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementUdf))
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl

theorem int_long_bin_twos_complement_dropDuplicates
    {RowSchema : Schema} {name : ColName} {In Out : Type}
    [DecidableEq (Row [⟨name, String⟩])]
    (col : ColumnRef RowSchema "a" Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.dropDuplicates
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementBuiltin))
              Pipeline.nil) +++ post))
        input =
      runPipeline
        (pre +++
          ((Pipeline.consOp
              (DFOp.dropDuplicates
                (int_long_bin_twos_complementRow col name
                  int_long_bin_twos_complementUdf))
              Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  rfl
