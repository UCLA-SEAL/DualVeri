import LeanDBProof.Examples.Expr

namespace LeanDBProof

/-! ## DFOp examples (one per constructor) -/

-- One example per DFOp constructor, using PersonSchemaExt.

-- filter: keep rows where age > 20. Using Expr.byName for the column lookup.
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .filter (.gt (Expr.byName "age") (.lit 20))

-- dropna: keep rows with ≥ 1 non-null among country/city (how='all'
-- over that subset).
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .dropna [Expr.colIsNotNull "country", Expr.colIsNotNull "city"] 1

-- fillna: null ages become 0 (one column per op).
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .fillna "age" 0

-- replace: country value substitution.
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .replace "country" "Korea" "KR"

-- select: identity (using Expr.id); simpler examples await a row-builder
-- vocabulary in Expr (e.g. dropping a column needs row construction).
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .select .id

-- distinct: deduplicate rows (schema unchanged).
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) := .distinct

-- groupBy: partition by country.
-- Uses udf to wrap the String into a single-column Row.
example : DFOp (.flat PersonSchemaExt) (.grouped CountryKey PersonSchemaExt) :=
  .groupBy (.compose (Expr.byName "country")
              (.udf "wrap_country" (fun s => some (s, ()))))

-- agg: per-group count, producing a one-column aggregate row.
example : DFOp (.grouped CountryKey PersonSchemaExt)
              (.flat (CountryKey ⊕ [⟨"count", Nat⟩])) :=
  .agg (.compose .countAll (.udf "wrap_count" (fun n => some (n, ()))))

-- aggAll: whole-DataFrame count (PySpark `df.agg(F.count('*'))`) — no
-- grouping key, so the output schema is just the aggregate row's.
example : DFOp (.flat PersonSchemaExt) (.flat [⟨"total", Nat⟩]) :=
  .aggAll (.consRow "total" .countAll .nilRow)

-- orderBy: order persons by ascending age. `byExpr` builds a SortKey
-- from a column-extracting Expr and a direction.
noncomputable example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .orderBy [SortKey.byExpr
    (Expr.byName (RowSchema := PersonSchemaExt) "age") true]

-- limit: keep first 2 rows.
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .limit 2

-- offset: skip first 1 row.
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .offset 1

-- dropDuplicates: dedup by `country` (single-column key). `KeySchema`
-- is not determined by the DFOp result type (output schema = input
-- schema), so we name it explicitly to guide elaboration.
example : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt) :=
  .dropDuplicates (KeySchema := CountryKey)
    (.compose (Expr.byName "country")
       (.udf "wrap_country" (fun s => some (s, ()))))

-- summary: emit a constant single-row summary table regardless of input.
example : DFOp (.flat PersonSchemaExt) (.flat [⟨"label", String⟩]) :=
  .summary [("summary", ())]

-- melt example: wide quarterly-sales schema (one row per region with q1/q2/q3
-- columns) reshaped to long form (one row per (region, quarter) with a
-- single `sales` value column).
abbrev SalesSchema : Schema :=
  [⟨"region", String⟩, ⟨"q1", Nat⟩, ⟨"q2", Nat⟩, ⟨"q3", Nat⟩]

abbrev SalesId : Schema := [⟨"region", String⟩]

-- (melt DFOp example temporarily disabled during D refactor; udf
-- argument types and `Expr.byName` output are now `Option`-wrapped.
-- To be restored in Phase 6 cleanup.)
/-
example : DFOp (.flat SalesSchema)
              (.flat (SalesId ⊕
                        [⟨"quarter", String⟩, ⟨"sales", Nat⟩])) :=
  .melt (idSchema := SalesId) (valueType := Nat)
    (extractId :=
      .compose (Expr.byName "region") (.udf "wrapRegion" (fun s => (s, ()))))
    (valueCols := [
      ("q1", Expr.byName "q1"),
      ("q2", Expr.byName "q2"),
      ("q3", Expr.byName "q3")])
    (variableName := "quarter")
    (valueName := "sales")
-/

/-! ### stack examples (k args cut into n rows) -/

def quarterlySales : Database SalesSchema :=
  [(some "east", some 10, some 20, some 30, ())]

-- stack, unpivot pattern:
--   selectExpr("region",
--     "stack(3, 'q1', q1, 'q2', q2, 'q3', q3) as (quarter, sales)")
-- Each ⌈6/3⌉ = 2-arg group becomes one row-building Expr.
example : DFOp (.flat SalesSchema)
              (.flat (SalesId ⊕ [⟨"quarter", String⟩, ⟨"sales", Nat⟩])) :=
  .stack (Expr.byNames ["region"])
    [.consRow "quarter" (.lit "q1") (.consRow "sales" (.byName "q1") .nilRow),
     .consRow "quarter" (.lit "q2") (.consRow "sales" (.byName "q2") .nilRow),
     .consRow "quarter" (.lit "q3") (.consRow "sales" (.byName "q3") .nilRow)]

example :
    runDFOp
      (DFOp.stack (Expr.byNames ["region"])
        [.consRow "quarter" (.lit "q1")
           (.consRow "sales" (.byName "q1") .nilRow),
         .consRow "quarter" (.lit "q2")
           (.consRow "sales" (.byName "q2") .nilRow),
         .consRow "quarter" (.lit "q3")
           (.consRow "sales" (.byName "q3") .nilRow)]
        : DFOp (.flat SalesSchema)
               (.flat (SalesId ⊕ [⟨"quarter", String⟩, ⟨"sales", Nat⟩])))
      quarterlySales
      = [(some "east", some "q1", some 10, ()),
         (some "east", some "q2", some 20, ()),
         (some "east", some "q3", some 30, ())] := rfl

-- stack, ragged pattern: "stack(2, q1, q2, q3) as (x, y)" — k=3 args
-- into n=2 rows of ⌈3/2⌉ = 2 columns; the short final group is padded
-- with NULL (`Expr.null`). No id columns (extractId = nilRow).
example :
    runDFOp
      (DFOp.stack .nilRow
        [.consRow "x" (.byName "q1") (.consRow "y" (.byName "q2") .nilRow),
         .consRow "x" (.byName "q3") (.consRow "y" .null .nilRow)]
        : DFOp (.flat SalesSchema)
               (.flat ([] ⊕ [⟨"x", Nat⟩, ⟨"y", Nat⟩])))
      quarterlySales
      = [(some 10, some 20, ()),
         (some 30, none, ())] := rfl

/-! ### Explode-family examples (array → rows) -/

-- Order rows with an `items` array column. The element type is
-- `Option String` per the element-nullability convention (same as
-- `Expr.transform`'s output). The three rows cover the three cases the
-- explode variants treat differently: o1 has elements (one of them a
-- null *element*), o2 an empty array, o3 a null array.
abbrev OrderId : Schema := [⟨"order", String⟩]

abbrev OrderSchema : Schema :=
  [⟨"order", String⟩, ⟨"items", List (Option String)⟩]

def orders : Database OrderSchema :=
  [(some "o1", some [some "apple", none], ()),
   (some "o2", some [], ()),
   (some "o3", none, ())]

-- Shared id projection: the one-name select list ["order"], built by
-- `Expr.byNames` (a `consRow` chain under the hood, so a null `order`
-- cell flows into the id cell — the row itself is never dropped).
def extractOrderId : Expr (Row OrderSchema) (Row OrderId) :=
  Expr.byNames ["order"]

example : DFOp (.flat OrderSchema)
              (.flat (OrderId ⊕ [⟨"item", String⟩])) :=
  .explode (idSchema := OrderId) extractOrderId (.byName "items") "item"

example : DFOp (.flat OrderSchema)
              (.flat (OrderId ⊕ [⟨"item", String⟩])) :=
  .explodeOuter (idSchema := OrderId) extractOrderId (.byName "items")
    "item"

example : DFOp (.flat OrderSchema)
              (.flat (OrderId ⊕ [⟨"pos", Nat⟩, ⟨"item", String⟩])) :=
  .posexplode (idSchema := OrderId) extractOrderId (.byName "items")
    "pos" "item"

example : DFOp (.flat OrderSchema)
              (.flat (OrderId ⊕ [⟨"pos", Nat⟩, ⟨"item", String⟩])) :=
  .posexplodeOuter (idSchema := OrderId) extractOrderId (.byName "items")
    "pos" "item"

-- inline: the array elements are themselves rows (structs); their
-- columns are spliced into the output schema instead of occupying a
-- single element column.
abbrev ItemDetail : Schema := [⟨"sku", String⟩, ⟨"qty", Nat⟩]

abbrev DetailedOrderSchema : Schema :=
  [⟨"order", String⟩, ⟨"details", List (Option (Row ItemDetail))⟩]

def detailedOrders : Database DetailedOrderSchema :=
  [(some "o1", some [some (some "sku-a", some 2, ()), none], ()),
   (some "o2", none, ())]

def extractDetailId : Expr (Row DetailedOrderSchema) (Row OrderId) :=
  Expr.byNames ["order"]

example : DFOp (.flat DetailedOrderSchema)
              (.flat (OrderId ⊕ ItemDetail)) :=
  .inline (idSchema := OrderId) extractDetailId (.byName "details")

example : DFOp (.flat DetailedOrderSchema)
              (.flat (OrderId ⊕ ItemDetail)) :=
  .inlineOuter (idSchema := OrderId) extractDetailId (.byName "details")

/-! ## Action examples (one per constructor) -/

-- One example per Action constructor, using PersonSchemaExt.

-- count: total number of rows.
example : Action PersonSchemaExt Nat := .count

-- collect: return the full list of rows as the reduction result.
example : Action PersonSchemaExt (Database PersonSchemaExt) := .collect

-- reduce: sum of ages via foldr (start at 0, add age of each row).
-- (Disabled during D refactor: `age` is now `Option Nat`, so
-- `age + acc` requires `Option.getD 0 age + acc` or similar.
-- Phase 6 cleanup.)
/-
example : Action PersonSchemaExt Nat :=
  .reduce 0 (fun (_country, _city, age, _) acc => age + acc)
-/

-- first: returns Some (first row) or None on empty.
example : Action PersonSchemaExt (Option (Row PersonSchemaExt)) := .first

-- take: keep first n rows.
example : Action PersonSchemaExt (Database PersonSchemaExt) := .take 2

-- isEmpty: true iff database has zero rows.
example : Action PersonSchemaExt Bool := .isEmpty

-- tail: keep last n rows (dual of take).
example : Action PersonSchemaExt (Database PersonSchemaExt) := .tail 2

-- head / head? / toLocalIterator: PySpark-named aliases of
-- take / first / collect (identical runAction clauses).
example : Action PersonSchemaExt (Database PersonSchemaExt) := .head 2
example : Action PersonSchemaExt (Option (Row PersonSchemaExt)) := .head?
example : Action PersonSchemaExt (Database PersonSchemaExt) :=
  .toLocalIterator

/-! ## Execution examples (runDFOp / runAction)

  Concrete `runDFOp` / `runAction` evaluations on the `persons` database
  (`Database PersonSchemaExt`, three rows). Under D, every column value
  is `Option α`, so row literals carry `some` wrappers; predicate-style
  ops use `(runExpr ...).getD false` to drop null-pred rows.
-/

-- filter age > 25 drops the 25-year-old (Busan), keeping Seoul and Tokyo.
example :
    runDFOp
      (DFOp.filter (.gt (Expr.byName "age") (.lit 25))
        : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt))
      persons
    = [(some "Korea", some "Seoul", some 30, ()),
       (some "Japan", some "Tokyo", some 40, ())] := rfl

-- select identity: persons unchanged. (`Expr.id` returns each row
-- as-is wrapped in `some`, so `filterMap` keeps every row.)
example :
    runDFOp
      (DFOp.select Expr.id
        : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt))
      persons
    = persons := rfl

-- distinct: persons has no duplicates, so the result equals the input.
example :
    runDFOp
      (DFOp.distinct : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt))
      persons
    = persons := rfl

-- count: three rows.
example : runAction Action.count persons = 3 := rfl

-- collect: returns the database itself.
example : runAction Action.collect persons = persons := rfl

-- first: head row of `persons`.
example :
    runAction Action.first persons
      = some (some "Korea", some "Seoul", some 30, ()) := rfl

-- take 2: first two rows.
example :
    runAction (Action.take 2) persons
    = [(some "Korea", some "Seoul", some 30, ()),
       (some "Korea", some "Busan", some 25, ())] := rfl

-- isEmpty: false on non-empty `persons`.
example : runAction Action.isEmpty persons = false := rfl

-- isEmpty: true on empty list.
example :
    runAction (Action.isEmpty : Action PersonSchemaExt Bool) [] = true := rfl

-- limit 2: first 2 rows.
example :
    runDFOp
      (DFOp.limit 2 : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt))
      persons
      = [(some "Korea", some "Seoul", some 30, ()),
         (some "Korea", some "Busan", some 25, ())] := rfl

-- offset 1: drop the first row, keep the rest.
example :
    runDFOp
      (DFOp.offset 1 : DFOp (.flat PersonSchemaExt) (.flat PersonSchemaExt))
      persons
      = [(some "Korea", some "Busan", some 25, ()),
         (some "Japan", some "Tokyo", some 40, ())] := rfl

-- summary: input is ignored, the fixed constant is returned.
example :
    runDFOp
      (DFOp.summary [(some "summary", ())]
        : DFOp (.flat PersonSchemaExt) (.flat [⟨"label", String⟩]))
      persons
      = [(some "summary", ())] := rfl

-- aggAll: one row holding the whole-database count.
example :
    runDFOp
      (DFOp.aggAll (.consRow "total" .countAll .nilRow)
        : DFOp (.flat PersonSchemaExt) (.flat [⟨"total", Nat⟩]))
      persons
      = [(some 3, ())] := rfl

-- aggAll on EMPTY input still emits exactly one row (PySpark global-agg
-- shape; a keyed groupBy+agg would emit zero rows here).
example :
    runDFOp
      (DFOp.aggAll (.consRow "total" .countAll .nilRow)
        : DFOp (.flat PersonSchemaExt) (.flat [⟨"total", Nat⟩]))
      ([] : Database PersonSchemaExt)
      = [(some 0, ())] := rfl

-- groupingSets / rollup / cube: region × fruit sales, the example
-- traced against PySpark 4.1.1 in the verification probes.
abbrev RegionFruit : Schema :=
  [⟨"region", String⟩, ⟨"fruit", String⟩, ⟨"sales", Nat⟩]

abbrev RegionFruitKey : Schema :=
  [⟨"region", String⟩, ⟨"fruit", String⟩]

def regionFruitSales : Database RegionFruit :=
  [(some "seoul", some "apple", some 10, ()),
   (some "seoul", some "pear", some 20, ()),
   (some "busan", some "apple", some 30, ())]

def sumSales : Expr (Database RegionFruit) (Row [⟨"total", Nat⟩]) :=
  .consRow "total" (.sum "sales") .nilRow

-- rollup(region, fruit): three tables concatenated — the (region,
-- fruit) details, the per-region subtotals (fruit = NULL marker), and
-- the grand total. Matches the verified PySpark output row-for-row.
example :
    runDFOp
      (DFOp.rollup (Expr.byNames ["region", "fruit"]) sumSales
        : DFOp (.flat RegionFruit)
               (.flat (RegionFruitKey ⊕ [⟨"total", Nat⟩])))
      regionFruitSales
      = [(some "seoul", some "apple", some 10, ()),
         (some "seoul", some "pear", some 20, ()),
         (some "busan", some "apple", some 30, ()),
         (some "seoul", none, some 30, ()),
         (some "busan", none, some 30, ()),
         (none, none, some 60, ())] := rfl

-- cube(region, fruit): all four subsets — adds the per-fruit
-- subtotals to rollup's tables (mask order [t,t],[f,t],[t,f],[f,f];
-- within a table, group order is `(db.map key).dedup` order).
example :
    runDFOp
      (DFOp.cube (Expr.byNames ["region", "fruit"]) sumSales
        : DFOp (.flat RegionFruit)
               (.flat (RegionFruitKey ⊕ [⟨"total", Nat⟩])))
      regionFruitSales
      = [(some "seoul", some "apple", some 10, ()),
         (some "seoul", some "pear", some 20, ()),
         (some "busan", some "apple", some 30, ()),
         (none, some "pear", some 20, ()),
         (none, some "apple", some 40, ()),
         (some "seoul", none, some 30, ()),
         (some "busan", none, some 30, ()),
         (none, none, some 60, ())] := rfl

-- groupingSets with a single hand-picked set {fruit}: only that
-- table; the region column stays in the schema as NULL markers.
example :
    runDFOp
      (DFOp.groupingSets (Expr.byNames ["region", "fruit"]) sumSales
        [[false, true]]
        : DFOp (.flat RegionFruit)
               (.flat (RegionFruitKey ⊕ [⟨"total", Nat⟩])))
      regionFruitSales
      = [(none, some "pear", some 20, ()),
         (none, some "apple", some 40, ())] := rfl

-- Empty input: zero rows — no grand-total row (verified; contrast
-- with aggAll, which emits one row on empty input).
example :
    runDFOp
      (DFOp.rollup (Expr.byNames ["region", "fruit"]) sumSales
        : DFOp (.flat RegionFruit)
               (.flat (RegionFruitKey ⊕ [⟨"total", Nat⟩])))
      ([] : Database RegionFruit)
      = [] := rfl

-- pivot: the three verified probe cases.
abbrev PivotKV : Schema := [⟨"k", String⟩, ⟨"p", String⟩, ⟨"v", Nat⟩]

def pivotKVRows : Database PivotKV :=
  [(some "a", some "x", some 1, ()),
   (some "a", some "y", some 2, ()),
   (some "b", some "x", some 3, ()),
   (some "a", some "x", some 4, ())]

-- String values ["x","y","z"]: column per value in list order; the
-- empty-match cells ((b,y), and everyone's z) are null. Group order
-- is `(db.map key).dedup` order ([b, a] here).
example :
    runDFOp
      (DFOp.pivot (Expr.byNames ["k"]) (.byName "p")
        [some "x", some "y", some "z"] (.sum "v")
        : DFOp (.flat PivotKV)
               (.flat ([⟨"k", String⟩] ⊕
                  [⟨"x", Nat⟩, ⟨"y", Nat⟩, ⟨"z", Nat⟩])))
      pivotKVRows
      = [(some "b", some 3, none, none, ()),
         (some "a", some 5, some 2, none, ())] := rfl

abbrev RegionProd : Schema :=
  [⟨"region", String⟩, ⟨"product", Nat⟩, ⟨"sales", Nat⟩]

def regionProdRows : Database RegionProd :=
  [(some "seoul", some 1, some 10, ()),
   (some "seoul", some 2, some 20, ()),
   (some "busan", some 1, some 30, ())]

-- Nat values [2, 1, 99]: decimal column names, column order follows
-- the list (not sorted), and the data-absent 99 is an all-null column.
example :
    runDFOp
      (DFOp.pivot (Expr.byNames ["region"]) (.byName "product")
        [some 2, some 1, some 99] (.sum "sales")
        : DFOp (.flat RegionProd)
               (.flat ([⟨"region", String⟩] ⊕
                  [⟨"2", Nat⟩, ⟨"1", Nat⟩, ⟨"99", Nat⟩])))
      regionProdRows
      = [(some "seoul", some 20, some 10, none, ()),
         (some "busan", none, some 30, none, ())] := rfl

def regionProdNullRows : Database RegionProd :=
  [(some "seoul", some 1, some 10, ()),
   (some "seoul", some 2, some 20, ()),
   (some "busan", none, some 30, ())]

-- A `none` values entry is legal: its column is named "null" and
-- collects the rows whose pivot value is null (busan here).
example :
    runDFOp
      (DFOp.pivot (Expr.byNames ["region"]) (.byName "product")
        [some 1, none] (.sum "sales")
        : DFOp (.flat RegionProd)
               (.flat ([⟨"region", String⟩] ⊕
                  [⟨"1", Nat⟩, ⟨"null", Nat⟩])))
      regionProdNullRows
      = [(some "seoul", some 10, none, ()),
         (some "busan", none, some 30, ())] := rfl

-- pivot on empty input: zero rows (verified).
example :
    runDFOp
      (DFOp.pivot (Expr.byNames ["k"]) (.byName "p")
        [some "x"] (.sum "v")
        : DFOp (.flat PivotKV)
               (.flat ([⟨"k", String⟩] ⊕ [⟨"x", Nat⟩])))
      ([] : Database PivotKV)
      = [] := rfl

-- Schema-only ops (drop / rename / toDF): the verified probe table —
-- columns (a, b, c) holding (1, 2, 3).
abbrev TripleNat : Schema := [⟨"a", Nat⟩, ⟨"b", Nat⟩, ⟨"c", Nat⟩]

def tripleNatRows : Database TripleNat := [(some 1, some 2, some 3, ())]

-- drop "b": the column and its cells disappear; values untouched.
example :
    runDFOp
      (DFOp.drop "b"
        : DFOp (.flat TripleNat) (.flat [⟨"a", Nat⟩, ⟨"c", Nat⟩]))
      tripleNatRows
      = [(some 1, some 3, ())] := rfl

-- drop of a nonexistent name: verified no-op (never an error).
example :
    runDFOp
      (DFOp.drop "zz" : DFOp (.flat TripleNat) (.flat TripleNat))
      tripleNatRows
      = tripleNatRows := rfl

-- withColumnRenamed: schema-side rename, rows byte-identical;
-- nonexistent old name is a no-op.
example :
    runDFOp
      (DFOp.withColumnRenamed "a" "A"
        : DFOp (.flat TripleNat)
               (.flat [⟨"A", Nat⟩, ⟨"b", Nat⟩, ⟨"c", Nat⟩]))
      tripleNatRows
      = [(some 1, some 2, some 3, ())] := rfl
example :
    runDFOp
      (DFOp.withColumnRenamed "zz" "Z"
        : DFOp (.flat TripleNat) (.flat TripleNat))
      tripleNatRows
      = tripleNatRows := rfl

-- withColumnsRenamed is the SEQUENTIAL fold (verified): {a→b, b→c}
-- first makes two b's, then b→c renames both — all three columns end
-- up named "c" (duplicates allowed, exactly as in PySpark).
example :
    runDFOp
      (DFOp.withColumnsRenamed [("a", "b"), ("b", "c")]
        : DFOp (.flat TripleNat)
               (.flat [⟨"c", Nat⟩, ⟨"c", Nat⟩, ⟨"c", Nat⟩]))
      tripleNatRows
      = [(some 1, some 2, some 3, ())] := rfl

-- Entry order matters: the reversed map gives (b, c, c) instead.
example :
    runDFOp
      (DFOp.withColumnsRenamed [("b", "c"), ("a", "b")]
        : DFOp (.flat TripleNat)
               (.flat [⟨"b", Nat⟩, ⟨"c", Nat⟩, ⟨"c", Nat⟩]))
      tripleNatRows
      = [(some 1, some 2, some 3, ())] := rfl

-- toDF: positional rename of all columns; the arity proof is `rfl`
-- (a wrong-length list would not elaborate — Spark's verified error).
example :
    runDFOp
      (DFOp.toDF ["x", "y", "z"] rfl
        : DFOp (.flat TripleNat)
               (.flat [⟨"x", Nat⟩, ⟨"y", Nat⟩, ⟨"z", Nat⟩]))
      tripleNatRows
      = [(some 1, some 2, some 3, ())] := rfl

-- drop removes EVERY column with the name (verified): renaming a→c
-- first yields (c, b, c); dropping "c" then removes both, leaving b.
example :
    runDFOp
      (DFOp.drop "c"
        : DFOp (.flat [⟨"c", Nat⟩, ⟨"b", Nat⟩, ⟨"c", Nat⟩])
               (.flat [⟨"b", Nat⟩]))
      (runDFOp
        (DFOp.withColumnsRenamed [("a", "c")]
          : DFOp (.flat TripleNat)
                 (.flat [⟨"c", Nat⟩, ⟨"b", Nat⟩, ⟨"c", Nat⟩]))
        tripleNatRows)
      = [(some 2, ())] := rfl

-- explode: o1's two elements become two rows — its null *element* is
-- kept as a null cell; o2 (empty array) and o3 (null array) vanish.
example :
    runDFOp
      (DFOp.explode (idSchema := OrderId) extractOrderId
        (.byName "items") "item"
        : DFOp (.flat OrderSchema)
               (.flat (OrderId ⊕ [⟨"item", String⟩])))
      orders
      = [(some "o1", some "apple", ()),
         (some "o1", none, ())] := rfl

-- explodeOuter: o2 and o3 survive as one null-celled row each —
-- indistinguishable from o1's kept null element, exactly as in PySpark.
example :
    runDFOp
      (DFOp.explodeOuter (idSchema := OrderId) extractOrderId
        (.byName "items") "item"
        : DFOp (.flat OrderSchema)
               (.flat (OrderId ⊕ [⟨"item", String⟩])))
      orders
      = [(some "o1", some "apple", ()),
         (some "o1", none, ()),
         (some "o2", none, ()),
         (some "o3", none, ())] := rfl

-- posexplode: 0-based positions; the null element still occupies pos 1.
example :
    runDFOp
      (DFOp.posexplode (idSchema := OrderId) extractOrderId
        (.byName "items") "pos" "item"
        : DFOp (.flat OrderSchema)
               (.flat (OrderId ⊕ [⟨"pos", Nat⟩, ⟨"item", String⟩])))
      orders
      = [(some "o1", some 0, some "apple", ()),
         (some "o1", some 1, none, ())] := rfl

-- posexplodeOuter: padding rows carry null pos AND null element.
example :
    runDFOp
      (DFOp.posexplodeOuter (idSchema := OrderId) extractOrderId
        (.byName "items") "pos" "item"
        : DFOp (.flat OrderSchema)
               (.flat (OrderId ⊕ [⟨"pos", Nat⟩, ⟨"item", String⟩])))
      orders
      = [(some "o1", some 0, some "apple", ()),
         (some "o1", some 1, none, ()),
         (some "o2", none, none, ()),
         (some "o3", none, none, ())] := rfl

-- inline: struct columns are spliced; the null struct element degrades
-- to all-null cells; o2's null array vanishes.
example :
    runDFOp
      (DFOp.inline (idSchema := OrderId) extractDetailId
        (.byName "details")
        : DFOp (.flat DetailedOrderSchema)
               (.flat (OrderId ⊕ ItemDetail)))
      detailedOrders
      = [(some "o1", some "sku-a", some 2, ()),
         (some "o1", none, none, ())] := rfl

-- inlineOuter: o2 survives as an all-null-struct row.
example :
    runDFOp
      (DFOp.inlineOuter (idSchema := OrderId) extractDetailId
        (.byName "details")
        : DFOp (.flat DetailedOrderSchema)
               (.flat (OrderId ⊕ ItemDetail)))
      detailedOrders
      = [(some "o1", some "sku-a", some 2, ()),
         (some "o1", none, none, ()),
         (some "o2", none, none, ())] := rfl

-- dropna / fillna / replace: a small nullable two-column database
-- covering the row shapes the variants treat differently — fully
-- non-null, partially null, all-null.
abbrev NullablePair : Schema := [⟨"a", Nat⟩, ⟨"b", String⟩]

def nullablePairs : Database NullablePair :=
  [(some 1, some "x", ()),
   (some 2, none, ()),
   (none, none, ())]

-- dropna how='any' (threshold = subset size 2): only the fully
-- non-null row survives.
example :
    runDFOp
      (DFOp.dropna [Expr.colIsNotNull "a", Expr.colIsNotNull "b"] 2
        : DFOp (.flat NullablePair) (.flat NullablePair))
      nullablePairs
      = [(some 1, some "x", ())] := rfl

-- dropna how='all' (threshold = 1): only the all-null row is dropped.
example :
    runDFOp
      (DFOp.dropna [Expr.colIsNotNull "a", Expr.colIsNotNull "b"] 1
        : DFOp (.flat NullablePair) (.flat NullablePair))
      nullablePairs
      = [(some 1, some "x", ()),
         (some 2, none, ())] := rfl

-- dropna subset=['b']: rows with null `b` drop regardless of `a`.
example :
    runDFOp
      (DFOp.dropna [Expr.colIsNotNull "b"] 1
        : DFOp (.flat NullablePair) (.flat NullablePair))
      nullablePairs
      = [(some 1, some "x", ())] := rfl

-- fillna on `b`: null cells become "?", non-null cells unchanged,
-- other columns untouched.
example :
    runDFOp
      (DFOp.fillna "b" "?"
        : DFOp (.flat NullablePair) (.flat NullablePair))
      nullablePairs
      = [(some 1, some "x", ()),
         (some 2, some "?", ()),
         (none, some "?", ())] := rfl

-- replace on `a`: cells equal to 1 become 100; nulls stay null.
example :
    runDFOp
      (DFOp.replace "a" 1 100
        : DFOp (.flat NullablePair) (.flat NullablePair))
      nullablePairs
      = [(some 100, some "x", ()),
         (some 2, none, ()),
         (none, none, ())] := rfl

-- tail 2: last two rows.
example :
    runAction (Action.tail 2) persons
    = [(some "Korea", some "Busan", some 25, ()),
       (some "Japan", some "Tokyo", some 40, ())] := rfl

-- head 2 / head? / toLocalIterator: the PySpark-named aliases compute
-- exactly what take 2 / first / collect compute.
example :
    runAction (Action.head 2) persons
      = runAction (Action.take 2) persons := rfl
example :
    runAction Action.head? persons
      = runAction Action.first persons := rfl
example :
    runAction Action.toLocalIterator persons
      = runAction Action.collect persons := rfl

end LeanDBProof
