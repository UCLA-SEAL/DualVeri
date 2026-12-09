import Std.Time

/-! # Date extras — Spark date functions over `Std.Time.PlainDate`

`Std.Time.PlainDate` uses the proleptic Gregorian calendar (the
146097-day / 400-year cycle algorithm), identical to Spark 3.0+'s
`DateType`: same leap rule, agreeing even on pre-1582 dates. These
helpers cover the catalog's date builtins that are NOT direct Std.Time
accessors: Spark-specific conversions (`dayofweek`/`weekday` indexing),
constructions needing `Offset` assembly (`date_add`/`date_sub`/
`make_date`), and the hand-rolled pieces with no Std.Time equivalent.
Pure passthroughs (`year`/`month`/`quarter`/`dayofyear`/`weekofyear`/
`unix_date`/`datediff`) are inlined in `runExpr` directly. All semantics
verified against Spark example outputs.

Helpers live in the `Std.Time.PlainDate` namespace so `Expr`'s
`runExpr` can call them as `PlainDate.xxx` / `date.xxx` with only
`open Std.Time (PlainDate)`. -/

namespace Std.Time
open Std.Time.Internal

/-- Parse a Spark weekday name (2-letter / 3-letter / full) → `Weekday`. -/
private def parseWeekday (s : String) : Option Weekday :=
  match s.toUpper with
  | "MO" | "MON" | "MONDAY"    => some .monday
  | "TU" | "TUE" | "TUESDAY"   => some .tuesday
  | "WE" | "WED" | "WEDNESDAY" => some .wednesday
  | "TH" | "THU" | "THURSDAY"  => some .thursday
  | "FR" | "FRI" | "FRIDAY"    => some .friday
  | "SA" | "SAT" | "SATURDAY"  => some .saturday
  | "SU" | "SUN" | "SUNDAY"    => some .sunday
  | _ => none

/-- Split a char list into maximal runs of equal chars. -/
private def groupRuns : List Char → List (List Char)
  | []      => []
  | c :: cs =>
    match groupRuns cs with
    | (h :: g) :: rest =>
        if c == h then (c :: h :: g) :: rest else [c] :: (h :: g) :: rest
    | rest => [c] :: rest

namespace PlainDate

/-- `make_date(y, m, d)`: build a date from integer components; an
    invalid month / day → `none` (non-ANSI Spark NULL semantics). -/
def ofInts (y m d : Int) : Option PlainDate := do
  let mo ← Bounded.LE.ofInt m
  let dd ← Bounded.LE.ofInt d
  PlainDate.ofYearMonthDay? (Year.Offset.ofInt y) mo dd

/-- Spark `dayofweek`: Sunday = 1 … Saturday = 7. -/
def sparkDayOfWeek (d : PlainDate) : Int := (d.weekday.toOrdinal.val % 7) + 1

/-- Spark `weekday`: Monday = 0 … Sunday = 6. -/
def sparkWeekday (d : PlainDate) : Int := d.weekday.toOrdinal.val - 1

/-- Spark `date_add` / `date_sub` by an integer day count. -/
def addDaysInt (d : PlainDate) (n : Int) : PlainDate := d.addDays (Day.Offset.ofInt n)
def subDaysInt (d : PlainDate) (n : Int) : PlainDate := d.subDays (Day.Offset.ofInt n)

/-- Spark `last_day`: last day of the date's month. -/
def lastDay (d : PlainDate) : PlainDate :=
  PlainDate.ofYearMonthDayClip d.year d.month
    (.clip (d.month.days d.year.isLeap).val.toNat (by decide))

/-- Spark `monthname`: three-letter English month abbreviation. -/
def monthName (d : PlainDate) : String :=
  let names := ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"]
  (names[d.month.toNat - 1]?).getD ""

/-- Spark `next_day(date, name)`: first date strictly after `date`
    falling on the named weekday; unknown name → `none`. -/
def nextDay (d : PlainDate) (name : String) : Option PlainDate :=
  (parseWeekday name).map (fun t =>
    let diff := (t.toOrdinal.val - d.weekday.toOrdinal.val + 7) % 7
    d.addDays (Day.Offset.ofInt (if diff = 0 then 7 else diff)))

/-- Spark `trunc(date, fmt)`: truncate to the start of year / quarter /
    month, or to Monday of the week; unknown `fmt` → `none`. -/
def truncTo (d : PlainDate) (fmt : String) : Option PlainDate :=
  match fmt.toUpper with
  | "YEAR" | "YYYY" | "YY" =>
      some (PlainDate.ofYearMonthDayClip d.year (.clip 1 (by decide)) (.clip 1 (by decide)))
  | "QUARTER" =>
      some (PlainDate.ofYearMonthDayClip d.year
        (.clip ((d.quarter.val - 1) * 3 + 1).toNat (by decide)) (.clip 1 (by decide)))
  | "MONTH" | "MM" | "MON" =>
      some (PlainDate.ofYearMonthDayClip d.year d.month (.clip 1 (by decide)))
  | "WEEK" =>
      some (d.subDays (Day.Offset.ofInt (d.weekday.toOrdinal.val - 1)))
  | _ => none

/-- Spark `date_format` for date-only patterns: runs of `y` / `M` / `d`
    become the zero-padded year / month / day (pad width = run length);
    all other chars are literal. Covers the catalog's `yyyy-MM-dd`. Time
    tokens are not modelled (date-only). -/
def formatPattern (d : PlainDate) (pattern : String) : String :=
  String.intercalate "" ((groupRuns pattern.toList).map (fun grp =>
    match grp with
    | []     => ""
    | c :: _ =>
      let len := grp.length
      let padTo (n : Int) : String :=
        let s := toString n
        String.ofList (List.replicate (len - s.length) '0') ++ s
      if c == 'y' then padTo d.year.toInt
      else if c == 'M' then padTo (d.month.toNat : Int)
      else if c == 'd' then padTo (d.day.toNat : Int)
      else String.ofList grp))

/-- Spark `add_months(date, n)`: add `n` months, clipping to the target
    month's length; if `date` is the last day of its month, the result
    is forced to the last day of the target month (end-of-month rule, in
    addition to Std.Time's plain clip). -/
def addMonthsSpark (d : PlainDate) (n : Int) : PlainDate :=
  let base := d.addMonthsClip (Month.Offset.ofInt n)
  if d.day.toNat = (d.month.days d.year.isLeap).val.toNat then lastDay base
  else base

/-- Spark `months_between(end, start)` for dates (no time component):
    the integer month difference when the days match or both are
    month-end, otherwise `monthDiff + (day_end - day_start) / 31`,
    rounded half-away-from-zero to 8 decimals (Spark default
    `roundOff = true`). -/
def monthsBetween (e s : PlainDate) : Rat :=
  let monthDiff : Int :=
    (e.year.toInt * 12 + e.month.toNat) - (s.year.toInt * 12 + s.month.toNat)
  let isLast (d : PlainDate) : Bool :=
    d.day.toNat = (d.month.days d.year.isLeap).val.toNat
  if e.day.toNat = s.day.toNat ∨ (isLast e ∧ isLast s) then (monthDiff : Rat)
  else
    let raw : Rat :=
      (monthDiff : Rat) + ((e.day.toNat : Rat) - (s.day.toNat : Rat)) / 31
    let mag : Rat := if raw < 0 then -raw else raw
    let r : Int := Rat.floor (mag * 100000000 + 1 / 2)
    (((if raw < 0 then -r else r) : Int) : Rat) / 100000000

end PlainDate
end Std.Time
