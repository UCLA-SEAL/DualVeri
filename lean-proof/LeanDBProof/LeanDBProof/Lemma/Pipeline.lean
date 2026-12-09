import LeanDBProof.Basic

namespace LeanDBProof

/-! # Pipeline / DFOp / Row congruence lemmas

  Framework-level infrastructure shared across every meta-property. All
  results live over project types (`Pipeline`, `DFOp`, `Expr`, `Row`,
  `ColumnRef`, `Schema`) — no `Database.groupBy` content (that is in
  `Lemma/GroupBy.lean`) and no pure-`List` math (that is in
  `Lemma/ListUtil.lean`). -/

/-! ## 1. runPipeline distributes over Pipeline.append -/

theorem runPipeline_append
    {In Mid Out : Type} (left : Pipeline In Mid) (right : Pipeline Mid Out)
    (x : In) :
    runPipeline (left +++ right) x
      = runPipeline right (runPipeline left x) := by
  induction left with
  | nil =>
    show runPipeline (Pipeline.nil +++ right) x
       = runPipeline right (runPipeline Pipeline.nil x)
    rw [show runPipeline .nil x = x from rfl]
    show runPipeline (Pipeline.nil +++ right) x
       = runPipeline right x
    rw [show Pipeline.nil +++ right = right from rfl]
  | consOp op rest ih =>
    show runPipeline (Pipeline.consOp op rest +++ right) x
       = runPipeline right (runPipeline (Pipeline.consOp op rest) x)
    rw [show runPipeline (Pipeline.consOp op rest) x
           = runPipeline rest (runDFOp op x) from rfl]
    show runPipeline (rest +++ right) (runDFOp op x)
       = runPipeline right (runPipeline rest (runDFOp op x))
    rw [ih right (runDFOp op x)]
  | consAction t rest ih => simp [Pipeline.append, runPipeline, ih]

/-! ## 2. DFOp ≈ — basic and equality variants -/

/-- Equal DFOps are equivalent. -/
theorem DFOp.equiv_of_eq {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind} (h : op = opAlt) :
    op ≈ opAlt := fun _ => by rw [h]

/-- Equivalent DFOps yield equivalent `consOp` fragments. -/
theorem consOp_equiv_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {Out : Type}
    {op opAlt : DFOp InputKind OutputKind} (opEquiv : op ≈ opAlt)
    (rest : Pipeline OutputKind.toType Out) :
    (Pipeline.consOp op rest) ≋ (Pipeline.consOp opAlt rest) := by
  intro db
  show runPipeline rest (runDFOp op db)
     = runPipeline rest (runDFOp opAlt db)
  rw [opEquiv db]

/-! ## 3. Expr-level equivalence (≃) lifts into DFOp ≈ for each constructor

  Per-constructor congruence lemmas: Expr-level semantic equivalence
  (`expr ≃ exprAlt`, i.e. pointwise `runExpr` equality) lifts into DFOp
  equivalence for each DFOp shape. -/

theorem DFOp_filter_equiv_of_funext {RowSchema : Schema}
    {expr exprAlt : Expr (Row RowSchema) Bool}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.filter expr : DFOp (.flat RowSchema) (.flat RowSchema))
      ≈ DFOp.filter exprAlt := by
  -- `≈` unfolds to `∀ db, runDFOp op db = runDFOp opAlt db`. Under
  -- monadic runExpr, the filter predicate is
  -- `fun row => (runExpr expr row).getD false` (null → drop, matches
  -- Spark's WHERE).
  intro db
  show db.filter (fun row => (runExpr expr row).getD false)
     = db.filter (fun row => (runExpr exprAlt row).getD false)
  congr 1
  funext row
  rw [exprEq row]

theorem DFOp_select_equiv_of_funext {RowSchema RowSchema' : Schema}
    {expr exprAlt : Expr (Row RowSchema) (Row RowSchema')}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.select expr : DFOp (.flat RowSchema) (.flat RowSchema'))
      ≈ DFOp.select exprAlt := by
  intro db
  show db.filterMap (runExpr expr) = db.filterMap (runExpr exprAlt)
  congr 1
  exact funext exprEq

/-- `DFOp.withColumnUpdate name e` is congruent in `e` up to pointwise
    `runExpr` equality. The cell-replace shape `Row.replaceCellAt
    finder.proof (runExpr e row) row` depends on `e` only through its
    runExpr result, so the equivalence is immediate. -/
theorem DFOp_withColumnUpdate_equiv_of_funext
    {RowSchema : Schema} (name : ColName)
    {α β : Type} [finder : FindCol RowSchema name α]
    {e1 e2 : Expr (Row RowSchema) β}
    (funcEq : e1 ≃ e2) :
    (DFOp.withColumnUpdate name e1 :
        DFOp (.flat RowSchema)
             (.flat (Schema.replaceAt finder.proof β)))
      ≈ DFOp.withColumnUpdate name e2 := by
  intro db
  show db.map (fun row => Row.replaceCellAt finder.proof (runExpr e1 row) row)
     = db.map (fun row => Row.replaceCellAt finder.proof (runExpr e2 row) row)
  congr 1
  funext row
  rw [funcEq row]

/-- `DFOp.withColumnAdd name e` is congruent in `e` up to pointwise
    `runExpr` equality. The tail-append shape `Row.append _ _ row
    (runExpr e row, ())` depends on `e` only through its runExpr
    result. -/
theorem DFOp_withColumnAdd_equiv_of_funext
    {RowSchema : Schema} (name : ColName) {β : Type}
    {e1 e2 : Expr (Row RowSchema) β}
    (funcEq : e1 ≃ e2) :
    (DFOp.withColumnAdd name e1 :
        DFOp (.flat RowSchema)
             (.flat (RowSchema ⊕ [⟨name, β⟩])))
      ≈ DFOp.withColumnAdd name e2 := by
  intro db
  show db.map (fun row =>
        Row.append RowSchema [⟨name, β⟩] row (runExpr e1 row, ()))
     = db.map (fun row =>
        Row.append RowSchema [⟨name, β⟩] row (runExpr e2 row, ()))
  congr 1
  funext row
  rw [funcEq row]

theorem DFOp_groupBy_equiv_of_funext {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    {expr exprAlt : Expr (Row RowSchema) (Row KeySchema)}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.groupBy expr :
      DFOp (.flat RowSchema) (.grouped KeySchema RowSchema))
      ≈ DFOp.groupBy exprAlt := by
  intro db
  show Database.groupBy
        (fun row => (runExpr expr row).getD (Row.allNull _)) db
     = Database.groupBy
        (fun row => (runExpr exprAlt row).getD (Row.allNull _)) db
  congr 1
  funext row
  rw [exprEq row]

/-- `DFOp.orderBy` is congruent in the lex-comparator built from its
    `SortKey` list. If two key-lists yield pointwise-equal lex
    comparators, the resulting `DFOp.orderBy` operations are equivalent. -/
theorem DFOp_orderBy_equiv_of_funext {RowSchema : Schema}
    {keys keysAlt : List (SortKey RowSchema)}
    (lexEq : ∀ r1 r2, SortKey.lexCompare keys r1 r2
                    = SortKey.lexCompare keysAlt r1 r2) :
    (DFOp.orderBy keys : DFOp (.flat RowSchema) (.flat RowSchema))
      ≈ DFOp.orderBy keysAlt := by
  intro db
  show db.mergeSort (fun r1 r2 =>
        SortKey.lexCompare keys r1 r2 != Ordering.gt)
     = db.mergeSort (fun r1 r2 =>
        SortKey.lexCompare keysAlt r1 r2 != Ordering.gt)
  congr 1
  funext r1
  funext r2
  rw [lexEq r1 r2]

theorem DFOp_agg_equiv_of_funext
    {KeySchema RowSchema AggSchema : Schema}
    {expr exprAlt : Expr (Database RowSchema) (Row AggSchema)}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.agg expr :
      DFOp (.grouped KeySchema RowSchema) (.flat (KeySchema ⊕ AggSchema)))
      ≈ DFOp.agg exprAlt := by
  -- Under monadic runExpr the agg case uses `filterMap`: pairs whose
  -- aggregator returns `none` (e.g. min/max on all-null group) are
  -- dropped from the result.
  intro gdb
  show gdb.filterMap (fun pair =>
        (runExpr expr pair.subDB).map (fun aggRow =>
          Row.append _ _ pair.key aggRow))
     = gdb.filterMap (fun pair =>
        (runExpr exprAlt pair.subDB).map (fun aggRow =>
          Row.append _ _ pair.key aggRow))
  congr 1
  funext pair
  rw [exprEq pair.subDB]

/-- `DFOp.aggAll` is congruent in its aggregator Expr: pointwise
    `runExpr` equality lifts to DFOp equivalence. Mirrors
    `DFOp_agg_equiv_of_funext` for the whole-DataFrame shape. -/
theorem DFOp_aggAll_equiv_of_funext
    {RowSchema AggSchema : Schema}
    {expr exprAlt : Expr (Database RowSchema) (Row AggSchema)}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.aggAll expr : DFOp (.flat RowSchema) (.flat AggSchema))
      ≈ DFOp.aggAll exprAlt := by
  intro db
  show [(runExpr expr db).getD (Row.allNull _)]
     = [(runExpr exprAlt db).getD (Row.allNull _)]
  rw [exprEq db]

/-! ## 4. Row-level column-transform congruence -/

-- Pointwise equality of `f` and `g` lifts to pointwise equality of
-- `Row.transformAtCol colRef f` and `Row.transformAtCol colRef g`.
-- Under the universal Option lift, the transform takes
-- `Option ColType → Option ColType` (caller controls null handling).
theorem Row.transformAtCol_eq_of_funext :
    ∀ {RowSchema : Schema} {name : ColName} {ColType : Type}
      (colRef : ColumnRef RowSchema name ColType)
      (f g : Option ColType → Option ColType), (∀ x, f x = g x) →
      ∀ (row : Row RowSchema),
        Row.transformAtCol colRef f row
          = Row.transformAtCol colRef g row
  | _, _, _, .head,    f, g, funcEq, (_, _) => by
      simp [Row.transformAtCol, funcEq]
  | _, _, _, .tail h', f, g, funcEq, (x, tail) => by
      simp only [Row.transformAtCol]
      exact congrArg (Prod.mk x)
        (Row.transformAtCol_eq_of_funext h' f g funcEq tail)

/-- General congruence for `DFOp.dropDuplicates` in its key Expr:
    pointwise `runExpr` equality of two key Exprs lifts to DFOp
    equivalence. Mirrors `DFOp_groupBy_equiv_of_funext`. -/
theorem DFOp_dropDuplicates_equiv_of_funext {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    {expr exprAlt : Expr (Row RowSchema) (Row KeySchema)}
    (exprEq : expr ≃ exprAlt) :
    (DFOp.dropDuplicates expr : DFOp (.flat RowSchema) (.flat RowSchema))
      ≈ DFOp.dropDuplicates exprAlt := by
  intro db
  show (Database.groupBy
          (fun row => (runExpr expr row).getD (Row.allNull _)) db).filterMap
            (·.subDB.head?)
     = (Database.groupBy
          (fun row => (runExpr exprAlt row).getD (Row.allNull _)) db).filterMap
            (·.subDB.head?)
  congr 1
  congr 1
  funext row
  rw [exprEq row]

/-! ## 5. Row.getCol over Row.append with an `appendRight`-lifted proof -/

-- Concatenating a prefix row before a suffix row doesn't affect column
-- lookups for columns that live in the suffix schema. Specifically: if
-- `colRef : ColumnRef Suffix name ColType`, then looking up the
-- column in `Row.append prefixRow suffixRow` — using `colRef` lifted
-- to `Prefix ⊕ Suffix` via `ColumnRef.appendRight` — returns the same
-- value as `Row.getCol colRef suffixRow`. The prefix part is
-- transparently walked over.
--
-- (`ColumnRef.appendRight Prefix colRef` lifts a column witness for
--  `Suffix` to one for `Prefix ⊕ Suffix` by walking past the prefix
--  entries to reach the original column position in the suffix.)
theorem Row.getCol_appendRight :
    ∀ {Suffix : Schema} {name : ColName} {ColType : Type}
      (colRef : ColumnRef Suffix name ColType)
      (Prefix : Schema)
      (prefixRow : Row Prefix) (suffixRow : Row Suffix),
      Row.getCol (ColumnRef.appendRight Prefix colRef)
                 (Row.append Prefix Suffix prefixRow suffixRow)
        = Row.getCol colRef suffixRow
  | _, _, _, _,          [],        _,                    _         => rfl
  | _, _, _, colRef, _ :: rest, (_, prefixTail),      suffixRow => by
      simp only [ColumnRef.appendRight, Row.append, Row.getCol]
      exact Row.getCol_appendRight colRef rest prefixTail suffixRow

end LeanDBProof
