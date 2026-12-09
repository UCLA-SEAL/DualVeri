import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

/-- Rows produced from one input row by `posexplodeOuter`. -/
noncomputable def posexplodeOuterRows
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) (row : Row RowSchema) :
    Database
      (idSchema ⊕
        [{ name := posName, type := ℕ }, { name := colName, type := elemType }]) :=
  match runExpr extractId row with
  | none => []
  | some idRow =>
    match runExpr extractArray row with
    | some (elem :: rest) =>
      List.map
        (fun x =>
          match x with
          | (e, pos) =>
            Row.append idSchema
              [{ name := posName, type := ℕ },
                { name := colName, type := elemType }]
              idRow (some pos, e, ()))
        (elem :: rest).zipIdx
    | _ =>
      [Row.append idSchema
        [{ name := posName, type := ℕ }, { name := colName, type := elemType }]
        idRow (none, none, ())]

/-- The expanded bag specified by `posexplodeOuter`, row by row. -/
noncomputable def posexplodeOuterExpanded
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) (db : Database RowSchema) :
    Database
      (idSchema ⊕
        [{ name := posName, type := ℕ }, { name := colName, type := elemType }]) :=
  db.flatMap (posexplodeOuterRows extractId extractArray posName colName)

/-- Bag relation for `posexplodeOuter`: output is exactly the expanded multiset. -/
def PosexplodeOuterBagRel
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName)
    (input : Database RowSchema)
    (output : Database
      (idSchema ⊕
        [{ name := posName, type := ℕ }, { name := colName, type := elemType }])) :
    Prop :=
  output.Perm
    (posexplodeOuterExpanded extractId extractArray posName colName input)

/-- After any workload prefix, `posexplodeOuter` produces exactly the row-wise
expanded output bag, preserving multiplicities and ignoring order only via
`List.Perm`. -/
theorem posexplodeOuter_prefix_bagRel
    {In : Type} {RowSchema idSchema : Schema} {elemType : Type}
    (input : In) (pre : Pipeline In (Database RowSchema))
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    let D : Database RowSchema := runPipeline pre input
    let op := DFOp.posexplodeOuter extractId extractArray posName colName
    PosexplodeOuterBagRel extractId extractArray posName colName D
      (runPipeline (pre +++ Pipeline.consOp op Pipeline.nil) input) := by
  dsimp only
  rw [runPipeline_append]
  unfold PosexplodeOuterBagRel posexplodeOuterExpanded posexplodeOuterRows
  simp only [runDFOp, runPipeline, List.zipIdx_cons, zero_add, List.map_cons]
  exact List.Perm.refl _

end LeanDBProof
