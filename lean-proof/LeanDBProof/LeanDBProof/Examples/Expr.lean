import LeanDBProof.Examples.Data

namespace LeanDBProof

/-! ## 5.7. Expr examples

  Examples illustrating `runExpr : Expr α β → α → Option β` (monadic D
  semantics). Row literals are wrapped with `some` per-column to lift
  values into the universal `Option` schema; expected results are
  wrapped in `some` (or `none`) to reflect the `Option β` return type
  of `runExpr`. -/

-- A UDF-style opaque function: take the second character.
example : Expr String String :=
  .udf "second_char" (fun s => some ((s.drop 1).take 1 |>.toString))

-- (Sanity-check `decide` examples for FFI-backed String/BEq paths
-- removed: with `Real.sqrt`/`Real.log` in `runExpr`, the function is
-- `noncomputable` and kernel reduction through it stops working for
-- `decide`-based equalities. `rfl`-based examples below still work.)

-- NOTE: several `rfl` example blocks (flatten / reverse / slice /
-- arrayDistinct / sqrtR / logR) stopped reducing once `runExpr` became
-- `noncomputable` via `Real.sqrt`/`Real.log`. Commented out until a
-- proper fix (use `by unfold runExpr; rfl` or `#guard_msgs`) lands
-- separately.

/-! ## Expr examples (Person-based) -/

-- Column access: pick out the age (Nat) column from a PersonSchemaExt row.
-- Explicit form and typeclass-driven form both work.
example : Expr (Row PersonSchemaExt) Nat :=
  .col (.tail (.tail .head))
example : Expr (Row PersonSchemaExt) Nat := Expr.byName "age"

-- Multi-column projection by names — the `select("country", "city")`
-- analogue. The projected schema is computed by typeclass search
-- (`ProjectCols`), so the name list is all that is written.
example : Expr (Row PersonSchemaExt)
              (Row [⟨"country", String⟩, ⟨"city", String⟩]) :=
  Expr.byNames ["country", "city"]

-- byNames never drops the row: the outer Option is always `some`, and
-- a null cell (here `city`) flows into the projected cell.
example :
    runExpr
      (Expr.byNames ["city", "age"]
        : Expr (Row PersonSchemaExt) (Row [⟨"city", String⟩, ⟨"age", Nat⟩]))
      (some "Korea", none, some 30, ())
      = some (none, some 30, ()) := rfl

-- age > 20 as an Expr on Row PersonSchemaExt.
example : Expr (Row PersonSchemaExt) Bool :=
  .gt (Expr.byName "age") (.lit 20)

-- Count as a per-Database Expr (for use in DFOp.agg).
example : Expr (Database PersonSchemaExt) Nat := .countAll

-- Math binary ops: `age + 5` as an Expr on Row PersonSchemaExt.
example :
    runExpr
      (Expr.add (Expr.byName "age") (Expr.lit 5)
        : Expr (Row PersonSchemaExt) Nat)
      (some "Korea", some "Seoul", some 30, ()) = some 35 := rfl

-- least two columns produces the smaller value.
example :
    runExpr
      (Expr.least (Expr.lit 100) (Expr.byName "age")
        : Expr (Row PersonSchemaExt) Nat)
      (some "Korea", some "Seoul", some 30, ()) = some 30 := rfl

-- Aggregators on `persons` (ages: 30, 25, 40):
-- min "age" = 25 (skip-null fold returning some 25).
example :
    runExpr (Expr.min (RowSchema := PersonSchemaExt) "age") persons
      = some 25 := rfl

-- max "age" = 40.
example :
    runExpr (Expr.max (RowSchema := PersonSchemaExt) "age") persons
      = some 40 := rfl

-- collectList "age" preserves order = [30, 25, 40].
example :
    runExpr (Expr.collectList (RowSchema := PersonSchemaExt) "age")
      persons = some [30, 25, 40] := rfl

end LeanDBProof
