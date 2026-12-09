import LeanDBProof.Basic
open LeanDBProof

namespace SubsumpScopeCheck

/-! Scope evidence for the PS5-derived Subsump catalog
    (`proof_pipeline/candidate_generation/subsump/catalog`, v2 PS5 run).

    Subsump pairs an operator with a *bag (multiset) relation* between the
    input rows and the suffix output. For every in-scope operator the
    catalog's `lean_expr` is written as a concrete workload suffix; for
    every in-scope relation the predicate shape is exercised. A
    `decide` battery checks each structurally decidable round's
    op-local bag invariant on concrete databases (`List.Perm` /
    `List.Subperm` are decidable for `DecidableEq` rows); Real-valued
    aggregations (avg / median) are typechecked but not
    decide-evaluated. The universally-quantified invariant proof is the
    step2 task, lifted through the Bag skeleton
    (PropertySkeleton/{Raw,Bundle}/Subsump, `Subsump_bag` /
    `SubsumpSpec.replace`); the fillna / `bag_eq_per_row_map` pair
    (round_014) is the worked reference corollary. -/

-- carriers: Int-valued (k key, v value) and Bool-valued (k key, b flag)
abbrev S2 : Schema := [⟨"k", Int⟩, ⟨"v", Int⟩]
abbrev SB : Schema := [⟨"k", Int⟩, ⟨"b", Bool⟩]
abbrev K1 : Schema := [⟨"k", Int⟩]

-- `List.decidablePerm`/`decide` need `DecidableEq (Row T)`, but
-- instance search cannot reduce schema-level functions (`Schema.append`
-- / `dropAll` / `renameAll` / …, all plain defs) to a literal column
-- list. Register each battery output row type via its definitional
-- unfolding instead.
instance : DecidableEq (Row (Schema.renameAll "v" "w" S2)) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (Schema.renameAllFold [("v", "w")] S2)) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (Schema.withNames S2 ["a", "b"])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (Schema.dropAll "v" S2)) :=
  inferInstanceAs (DecidableEq (Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"e", Int⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"s", Int⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"m", Int⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"p", Int⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"c", Nat⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Nat × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"l", List Int⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option (List Int) × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"a", Bool⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Bool × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"o", Bool⟩])) :=
  inferInstanceAs (DecidableEq (Option Int × Option Bool × Unit))
instance : DecidableEq
    (Row (K1 ⊕ [⟨"variable", String⟩, ⟨"value", Int⟩])) :=
  inferInstanceAs
    (DecidableEq (Option Int × Option String × Option Int × Unit))
instance : DecidableEq (Row (K1 ⊕ [⟨"p", Nat⟩, ⟨"e", Int⟩])) :=
  inferInstanceAs
    (DecidableEq (Option Int × Option Nat × Option Int × Unit))
instance : DecidableEq
    (Row (K1 ⊕ [some (10 : Int), some 20].map
      (fun v => (⟨PivotColName.render v, Nat⟩ : Column)))) :=
  inferInstanceAs
    (DecidableEq (Option Int × Option Nat × Option Nat × Unit))

def db0 : Database S2 := []
def db3 : Database S2 :=
  [(some 1, (some 10, ())), (some 1, (some 20, ())), (some 2, (some 10, ()))]
def db4 : Database S2 :=
  [(some 1, (some 10, ())), (none, (some 20, ())),
   (some 1, (none, ())), (some 3, (some 30, ()))]
def dbB : Database SB :=
  [(some 1, (some true, ())), (some 1, (some false, ())),
   (some 2, (some true, ()))]

-- ===== row-level suffixes (mirror card's instances) =====

noncomputable def opFilter : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp
    (DFOp.filter (Expr.compose (Expr.byName "v") (Expr.gt Expr.id (Expr.lit 0))))
    Pipeline.nil

noncomputable def opOrderBy : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp (DFOp.orderBy [SortKey.byExpr (Expr.byName "v") true])
    Pipeline.nil

noncomputable def opDistinct : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp DFOp.distinct Pipeline.nil

def opDrop : Pipeline (Database S2) (Database (Schema.dropAll "v" S2)) :=
  Pipeline.consOp (DFOp.drop "v") Pipeline.nil

noncomputable def opSelect : Pipeline (Database S2) (Database K1) :=
  Pipeline.consOp
    (DFOp.select (Expr.consRow "k" (Expr.byName "k") Expr.nilRow))
    Pipeline.nil

noncomputable def opWithColumn :
    Pipeline (Database S2) (Database (S2 ⊕ [⟨"w", Int⟩])) :=
  Pipeline.consOp (DFOp.withColumnAdd "w" (Expr.byName "v")) Pipeline.nil

noncomputable def opWithColumns :
    Pipeline (Database S2)
      (Database ((S2 ⊕ [⟨"w1", Int⟩]) ⊕ [⟨"w2", Int⟩])) :=
  Pipeline.consOp (DFOp.withColumnAdd "w1" (Expr.byName "v"))
    (Pipeline.consOp (DFOp.withColumnAdd "w2" (Expr.lit (0 : Int)))
      Pipeline.nil)

def opWithColumnRenamed :
    Pipeline (Database S2) (Database (Schema.renameAll "v" "w" S2)) :=
  Pipeline.consOp (DFOp.withColumnRenamed "v" "w") Pipeline.nil

def opWithColumnsRenamed :
    Pipeline (Database S2)
      (Database (Schema.renameAllFold [("v", "w")] S2)) :=
  Pipeline.consOp (DFOp.withColumnsRenamed [("v", "w")]) Pipeline.nil

def opToDF :
    Pipeline (Database S2) (Database (Schema.withNames S2 ["a", "b"])) :=
  Pipeline.consOp (DFOp.toDF ["a", "b"] (by rfl)) Pipeline.nil

noncomputable def opFillna : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp (DFOp.fillna "v" (0 : Int)) Pipeline.nil

noncomputable def opReplace : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp (DFOp.replace "v" (10 : Int) (99 : Int)) Pipeline.nil

noncomputable def opDropna : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp
    (DFOp.dropna [Expr.colIsNotNull "k", Expr.colIsNotNull "v"] 2)
    Pipeline.nil

def opLimit (n : Nat) : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp (DFOp.limit n) Pipeline.nil

def opOffset (n : Nat) : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp (DFOp.offset n) Pipeline.nil

noncomputable def opDropDuplicates : Pipeline (Database S2) (Database S2) :=
  Pipeline.consOp
    (DFOp.dropDuplicates (Expr.consRow "k" (Expr.byName "k") Expr.nilRow))
    Pipeline.nil

noncomputable def opMelt2 :
    Pipeline (Database S2)
      (Database (K1 ⊕ [⟨"variable", String⟩, ⟨"value", Int⟩])) :=
  Pipeline.consOp
    (DFOp.melt (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      [("k", Expr.byName "k"), ("v", Expr.byName "v")]
      "variable" "value")
    Pipeline.nil

noncomputable def opExplode2 :
    Pipeline (Database S2) (Database (K1 ⊕ [⟨"e", Int⟩])) :=
  Pipeline.consOp
    (DFOp.explode (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.consArr (Expr.lit (1 : Int))
        (Expr.consArr (Expr.lit 2) Expr.nilArr))
      "e")
    Pipeline.nil

noncomputable def opExplodeOuter0 :
    Pipeline (Database S2) (Database (K1 ⊕ [⟨"e", Int⟩])) :=
  Pipeline.consOp
    (DFOp.explodeOuter (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.nilArr : Expr (Row S2) (List (Option Int)))
      "e")
    Pipeline.nil

noncomputable def opPosexplode2 :
    Pipeline (Database S2)
      (Database (K1 ⊕ [⟨"p", Nat⟩, ⟨"e", Int⟩])) :=
  Pipeline.consOp
    (DFOp.posexplode (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.consArr (Expr.lit (1 : Int))
        (Expr.consArr (Expr.lit 2) Expr.nilArr))
      "p" "e")
    Pipeline.nil

noncomputable def opPosexplodeOuter0 :
    Pipeline (Database S2)
      (Database (K1 ⊕ [⟨"p", Nat⟩, ⟨"e", Int⟩])) :=
  Pipeline.consOp
    (DFOp.posexplodeOuter (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.nilArr : Expr (Row S2) (List (Option Int)))
      "p" "e")
    Pipeline.nil

noncomputable def opInline2 :
    Pipeline (Database S2) (Database (K1 ⊕ [⟨"s", Int⟩])) :=
  Pipeline.consOp
    (DFOp.inline (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.consArr (Expr.consRow "s" (Expr.lit (1 : Int)) Expr.nilRow)
        (Expr.consArr (Expr.consRow "s" (Expr.lit 2) Expr.nilRow)
          Expr.nilArr)))
    Pipeline.nil

noncomputable def opInlineOuter0 :
    Pipeline (Database S2) (Database (K1 ⊕ [⟨"s", Int⟩])) :=
  Pipeline.consOp
    (DFOp.inlineOuter (Expr.consRow "k" (Expr.byName "k") Expr.nilRow)
      (Expr.nilArr : Expr (Row S2) (List (Option (Row [⟨"s", Int⟩])))))
    Pipeline.nil

-- ===== grouped / global aggregation suffixes =====

noncomputable def keyK : Expr (Row S2) (Row K1) :=
  Expr.consRow "k" (Expr.byName "k") Expr.nilRow
noncomputable def keyKB : Expr (Row SB) (Row K1) :=
  Expr.consRow "k" (Expr.byName "k") Expr.nilRow

noncomputable def gbAgg {A : Schema}
    (agg : Expr (Database S2) (Row A)) :
    Pipeline (Database S2) (Database (K1 ⊕ A)) :=
  Pipeline.consOp (DFOp.groupBy keyK)
    (Pipeline.consOp (DFOp.agg agg) Pipeline.nil)

noncomputable def gbAggB {A : Schema}
    (agg : Expr (Database SB) (Row A)) :
    Pipeline (Database SB) (Database (K1 ⊕ A)) :=
  Pipeline.consOp (DFOp.groupBy keyKB)
    (Pipeline.consOp (DFOp.agg agg) Pipeline.nil)

noncomputable def aaAgg {A : Schema}
    (agg : Expr (Database S2) (Row A)) :
    Pipeline (Database S2) (Database A) :=
  Pipeline.consOp (DFOp.aggAll agg) Pipeline.nil

noncomputable def aaAggB {A : Schema}
    (agg : Expr (Database SB) (Row A)) :
    Pipeline (Database SB) (Database A) :=
  Pipeline.consOp (DFOp.aggAll agg) Pipeline.nil


-- Real-valued aggregations: expressible (in scope) but not
-- decide-evaluable — typecheck-only evidence, per the catalog note.
abbrev SReal : Schema := [⟨"k", Int⟩, ⟨"v", Real⟩]
noncomputable def opAggAvg :
    Pipeline (Database SReal) (Database [⟨"a", Real⟩]) :=
  Pipeline.consOp
    (DFOp.aggAll (Expr.consRow "a" (Expr.avg "v") Expr.nilRow))
    Pipeline.nil
noncomputable def opAggMedian :
    Pipeline (Database SReal) (Database [⟨"m", Real⟩]) :=
  Pipeline.consOp
    (DFOp.aggAll (Expr.consRow "m" (Expr.median "v") Expr.nilRow))
    Pipeline.nil
noncomputable def opGroupByMedian :
    Pipeline (Database SReal) (Database ([⟨"k", Int⟩] ⊕ [⟨"m", Real⟩])) :=
  Pipeline.consOp
    (DFOp.groupBy (Expr.consRow "k" (Expr.byName "k") Expr.nilRow))
    (Pipeline.consOp
      (DFOp.agg (Expr.consRow "m" (Expr.median "v") Expr.nilRow))
      Pipeline.nil)

-- ===== decide battery: bag invariants on concrete inputs =====

-- bag_sub rounds: filter R001, distinct R003, dropDuplicates R011,
-- limit R012, dropna R013, offset R038
example : (runPipeline opFilter db4).Subperm db4 := by decide
example : (runPipeline opDistinct db3).Subperm db3 := by decide
example : (runPipeline opDropDuplicates db3).Subperm db3 := by decide
example : (runPipeline (opLimit 2) db3).Subperm db3 := by decide
example : (runPipeline opDropna db4).Subperm db4 := by decide
example : (runPipeline (opOffset 2) db3).Subperm db3 := by decide

-- bag_eq rounds: orderBy R002 (mergeSort is WF recursion — closed by
-- the permutation lemma instead of decide), renames R005/R060, toDF R017
example : (runPipeline opOrderBy db3).Perm db3 :=
  List.mergeSort_perm db3 _
example : (runPipeline opWithColumnRenamed db3).Perm db3 := by decide
example : (runPipeline opWithColumnsRenamed db3).Perm db3 := by decide
example : (runPipeline opToDF db3).Perm db3 := by decide

-- bag_eq_per_row_map rounds: drop R004, select R007, fillna R014,
-- replace R016
example : (runPipeline opDrop db3).Perm (db3.map (Row.dropAll "v")) := by decide
example : (runPipeline opSelect db3).Perm
    (db3.map (fun r => (r.1, ()))) := by decide
example : (runPipeline opFillna db4).Perm
    (db4.map (fun r => (r.1, (some (r.2.1.getD 0), ())))) := by decide
example : (runPipeline opReplace db3).Perm
    (db3.map (fun r =>
      (r.1, (r.2.1.map (fun x => if x = 10 then 99 else x), ())))) := by decide

-- bag_super_proj rounds: withColumn R009, withColumns R053
example : ((runPipeline opWithColumn db3).map
    (fun r => (r.1, (r.2.1, ())))).Perm db3 := by decide
example : ((runPipeline opWithColumns db3).map
    (fun r => (r.1, (r.2.1, ())))).Perm db3 := by decide

-- bag_eq_row_expansion rounds: explode R010, unpivot R023,
-- explode_outer R049, posexplode R058, inline R072
example : (runPipeline opExplode2 db3).Perm
    (db3.flatMap (fun r =>
      [(r.1, (some 1, ())), (r.1, (some 2, ()))])) := by decide
example : (runPipeline opMelt2 db3).Perm
    (db3.flatMap (fun r =>
      [(r.1, (some "k", (r.1, ()))),
       (r.1, (some "v", (r.2.1, ())))])) := by decide
example : (runPipeline opExplodeOuter0 db3).Perm
    (db3.map (fun r => (r.1, (none, ())))) := by decide
example : (runPipeline opPosexplode2 db3).Perm
    (db3.flatMap (fun r =>
      [(r.1, (some 0, (some 1, ()))),
       (r.1, (some 1, (some 2, ())))])) := by decide
example : (runPipeline opInline2 db3).Perm
    (db3.flatMap (fun r =>
      [(r.1, (some 1, ())), (r.1, (some 2, ()))])) := by decide
-- outer variants on an empty array: one null-extended row per input row
example : (runPipeline opPosexplodeOuter0 db3).Perm
    (db3.map (fun r => (r.1, (none, (none, ()))))) := by decide
example : (runPipeline opInlineOuter0 db3).Perm
    (db3.map (fun r => (r.1, (none, ())))) := by decide

-- bag_eq_grouped_aggregate rounds over db3
-- (groups: k=1 -> values {10, 20}; k=2 -> values {10})
example : (runPipeline (gbAgg (Expr.consRow "c" Expr.countAll Expr.nilRow)) db3).Perm
    [(some 1, (some 2, ())), (some 2, (some 1, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "s" (Expr.sum "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 30, ())), (some 2, (some 10, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "m" (Expr.max "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 20, ())), (some 2, (some 10, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "m" (Expr.min "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 10, ())), (some 2, (some 10, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "c" (Expr.countDistinct "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 2, ())), (some 2, (some 1, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "s" (Expr.sumDistinct "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 30, ())), (some 2, (some 10, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "l" (Expr.collectList "v") Expr.nilRow)) db3).Perm
    [(some 1, (some [10, 20], ())), (some 2, (some [10], ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "l" (Expr.collectSet "v") Expr.nilRow)) db3).Perm
    [(some 1, (some [10, 20], ())), (some 2, (some [10], ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "c" (Expr.count "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 2, ())), (some 2, (some 1, ()))] := by decide
example : (runPipeline (gbAgg (Expr.consRow "p" (Expr.product "v") Expr.nilRow)) db3).Perm
    [(some 1, (some 200, ())), (some 2, (some 10, ()))] := by decide

-- Bool-column grouped aggregates: count_if R088, bool_and R092,
-- bool_or R093 (groups over dbB: k=1 -> {true, false}; k=2 -> {true})
example : (runPipeline (gbAggB (Expr.consRow "c" (Expr.countIf "b") Expr.nilRow)) dbB).Perm
    [(some 1, (some 1, ())), (some 2, (some 1, ()))] := by decide
example : (runPipeline (gbAggB (Expr.consRow "a" (Expr.boolAnd "b") Expr.nilRow)) dbB).Perm
    [(some 1, (some false, ())), (some 2, (some true, ()))] := by decide
example : (runPipeline (gbAggB (Expr.consRow "o" (Expr.boolOr "b") Expr.nilRow)) dbB).Perm
    [(some 1, (some true, ())), (some 2, (some true, ()))] := by decide

-- bag_eq_global_aggregate rounds (DFOp.aggAll) over db3
-- (v values: 10, 20, 10)
example : runPipeline (aaAgg (Expr.consRow "c" Expr.countAll Expr.nilRow)) db3
    = [(some 3, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "s" (Expr.sum "v") Expr.nilRow)) db3
    = [(some 40, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "m" (Expr.max "v") Expr.nilRow)) db3
    = [(some 20, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "m" (Expr.min "v") Expr.nilRow)) db3
    = [(some 10, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "c" (Expr.countDistinct "v") Expr.nilRow)) db3
    = [(some 2, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "l" (Expr.collectList "v") Expr.nilRow)) db3
    = [(some [10, 20, 10], ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "l" (Expr.collectSet "v") Expr.nilRow)) db3
    = [(some [10, 20], ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "p" (Expr.product "v") Expr.nilRow)) db3
    = [(some 2000, ())] := by decide
example : runPipeline (aaAgg (Expr.consRow "c" (Expr.count "v") Expr.nilRow)) db3
    = [(some 3, ())] := by decide
-- agg_count_if R087 over the Bool carrier (true rows: 2 of 3)
example : runPipeline (aaAggB (Expr.consRow "c" (Expr.countIf "b") Expr.nilRow)) dbB
    = [(some 2, ())] := by decide
-- global aggregation always emits one row, even on empty input
example : runPipeline (aaAgg (Expr.consRow "c" Expr.countAll Expr.nilRow)) db0
    = [(some 0, ())] := by decide

-- pivot_count (R041) is out of scope — the pivot aggregate 'count' is
-- under-determined in the (op, bag_rel) pairing (count(*) vs count(col));
-- see op.json. Battery removed.

end SubsumpScopeCheck
