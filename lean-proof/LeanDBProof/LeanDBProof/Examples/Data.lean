import LeanDBProof.Basic

/-! # Demo schemas, demo data, and elaboration examples

This module hosts the concrete demo schemas (`PersonSchema`,
`PersonSchemaExt`, `CountryKey`, `SalesSchema`, `SalesId`), the
sample database `persons` and key extractor `byCountry`,
and every `example` / `#check` / `#eval` block that mentions any of
them. None of these are referenced by framework primitives; they live
here so `LeanDBProof/Basic.lean` exposes a clean framework surface.

Layout follows the original section order in `Basic.lean` for easy
cross-reference. -/

namespace LeanDBProof

/-! ## Demo schemas (Person / PersonExt) -/

-- A concrete example schema and a sample row with it, used throughout the
-- file. Declared as `abbrev` so typeclass search can unfold it (needed for
-- `DecidableEq (Row PersonSchema)` to derive from the generic Row instances).
abbrev PersonSchema : Schema := [⟨"city", String⟩, ⟨"age", Nat⟩]

example : Row PersonSchema := (some "Seoul", some 30, ())

-- Extended version with a `country` column (placed first), used later for the
-- groupBy example. Also `abbrev` for the same reducibility reason.
abbrev PersonSchemaExt : Schema :=
  [⟨"country", String⟩, ⟨"city", String⟩, ⟨"age", Nat⟩]

example : Row PersonSchemaExt := (some "Korea", some "Seoul", some 30, ())

-- Example: NoDup is decidable for concrete schemas.
example : Schema.NoDup PersonSchemaExt := by decide

-- Examples of ColumnRef proofs for PersonSchemaExt
-- = [⟨"country", String⟩, ⟨"city", String⟩, ⟨"age", Nat⟩].
example : ColumnRef PersonSchemaExt "country" String := .head
example : ColumnRef PersonSchemaExt "city"    String := .tail .head
example : ColumnRef PersonSchemaExt "age"     Nat    := .tail (.tail .head)

-- Examples: typeclass search finds the proof without an explicit chain.
example : ColumnRef PersonSchemaExt "country" String :=
  (inferInstance : FindCol PersonSchemaExt "country" String).proof
example : ColumnRef PersonSchemaExt "age" Nat :=
  (inferInstance : FindCol PersonSchemaExt "age" Nat).proof

-- Example: adding an "active" column on the right yields a 3-column schema.
example : Schema.append PersonSchema [⟨"active", Bool⟩]
        = [⟨"city", String⟩, ⟨"age", Nat⟩, ⟨"active", Bool⟩] := rfl

-- Example: append two rows into a combined row.
example : Row.append PersonSchema [⟨"active", Bool⟩]
            (some "Seoul", some 30, ()) (some true, ())
        = (some "Seoul", some 30, some true, ()) := rfl

-- Example: pull out the `city` field by name. Returns `Option String`
-- under the universal Option lift.
example :
    Row.getCol (.head : ColumnRef PersonSchema "city" String)
        (some "Seoul", some 30, ())
      = some "Seoul" := rfl

example :
    Row.getCol (.tail .head : ColumnRef PersonSchema "age" Nat)
        (some "Seoul", some 30, ())
      = some 30 := rfl

-- Example: append "!" to the city name, keeping the schema unchanged.
example :
    Row.transformAtCol (.head : ColumnRef PersonSchema "city" String)
        (Option.map (fun s => s ++ "!")) (some "Seoul", some 30, ())
      = (some "Seoul!", some 30, ()) := rfl

-- Example: increment age by 1 via the named-access variant.
example :
    Row.transformAtCol (.tail .head : ColumnRef PersonSchema "age" Nat)
        (Option.map (· + 1)) (some "Seoul", some 30, ())
      = (some "Seoul", some 31, ()) := rfl

-- A concrete 3-row example. Unfolding the type step by step:
--   Database PersonSchema
--     = List (Row PersonSchema)                            -- by Database
--     = List (Row [⟨"city", String⟩, ⟨"age", Nat⟩])
--     = List (Option String × Option Nat × Unit)           -- by Row (×2)
-- Under the universal Option lift, every column value is `Option`-wrapped
-- so a row literal carries `some` / `none` markers explicitly.
example : Database PersonSchema :=
  [(some "Seoul", some 30, ()), (some "Busan", some 25, ()),
   (some "Tokyo", some 40, ())]

-- A concrete example: persons grouped by a single-column key schema.
example : GroupedDatabase [⟨"country", String⟩] PersonSchema :=
  [⟨(some "Korea", ()), [(some "Seoul", some 30, ()),
                         (some "Busan", some 25, ())]⟩,
   ⟨(some "Japan", ()), [(some "Tokyo", some 40, ())]⟩]

-- Concrete DataKind tag values:
example : DataKind := .flat PersonSchema
example : DataKind := .grouped [⟨"country", String⟩] PersonSchema

-- `toType` unfolds each tag value to its runtime type:
--   (.flat PersonSchema).toType        = Database PersonSchema
--   (.grouped ... PersonSchema).toType = GroupedDatabase ... PersonSchema
example : (DataKind.flat PersonSchema).toType = Database PersonSchema := rfl
example : (DataKind.grouped [⟨"country", String⟩] PersonSchema).toType
            = GroupedDatabase [⟨"country", String⟩] PersonSchema := rfl

/-! ## GroupBy demo: `persons` and `byCountry` -/

-- Concrete example: group `PersonSchemaExt` rows by country.
abbrev CountryKey : Schema := [⟨"country", String⟩]

def persons : Database PersonSchemaExt :=
  [(some "Korea", some "Seoul", some 30, ()),
   (some "Korea", some "Busan", some 25, ()),
   (some "Japan", some "Tokyo", some 40, ())]

-- Extract the `country` column into a single-column key row.
def byCountry : Row PersonSchemaExt → Row CountryKey :=
  fun (country, _city, _age, _) => (country, ())

-- groupBy produces a GroupedDatabase: country (key row) paired with the full
-- rows in that group. For `persons` (keys = [Korea, Korea, Japan]), Mathlib
-- `dedup` returns `[Korea, Japan]` (it keeps the latest occurrence of each
-- key, which here happens to coincide with first-occurrence order).
-- Rows within each group preserve the original db order via `List.filter`.
example : Database.groupBy byCountry persons
    = [⟨(some "Korea", ()),
         [(some "Korea", some "Seoul", some 30, ()),
          (some "Korea", some "Busan", some 25, ())]⟩,
       ⟨(some "Japan", ()),
         [(some "Japan", some "Tokyo", some 40, ())]⟩] := rfl

end LeanDBProof
