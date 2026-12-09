import LeanDBProof.Examples.Op

namespace LeanDBProof

/-! ## Pipeline examples -/

-- Type-signature examples.

-- Identity pipeline.
example : Pipeline (Database PersonSchema) (Database PersonSchema) := .nil

-- A simple pipeline: filter + count on PersonSchema.
example : Pipeline (Database PersonSchema) Nat :=
  .consOp (.filter (.gt (Expr.byName "age") (.lit 20)))
  (.consAction .count .nil)

-- filter (age > 20) + count.
example : Pipeline (Database PersonSchema) Nat :=
  .consOp (.filter (.gt (Expr.byName "age") (.lit 20)))
  (.consAction .count .nil)

-- filter (city == "Seoul") + collect.
example : Pipeline (Database PersonSchema) (Database PersonSchema) :=
  .consOp (.filter (.eq (Expr.byName "city") (.lit "Seoul")))
  (.consAction .collect .nil)

-- filter only (returns the DB): ending with .nil means input type = output type.
example : Pipeline (Database PersonSchema) (Database PersonSchema) :=
  .consOp (.filter (.lit true)) .nil


end LeanDBProof
