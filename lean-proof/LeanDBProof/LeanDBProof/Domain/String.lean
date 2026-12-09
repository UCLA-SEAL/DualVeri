/-! # String extras — Python-equivalent helpers Lean stdlib lacks

Hand-rolled Lean implementations of three Python operations the
UDF catalog uses, all in domains where Lean / Mathlib / Batteries
ship no equivalent:

* `String.toHexUpper` ≡ `s.encode('utf-8').hex().upper()` — Spark
  `F.hex` over `StringType`. Empirically verified byte-exact equal
  to Python on `""`, `"hello"`, `"ABC"`, `"Hello, World!"`,
  `"한글"`, `"🎉"` (empty / ASCII / multi-byte UTF-8 / astral-plane).

* `base64EncodeBytes` ≡ `base64.b64encode(bytes).decode('ascii')` —
  Spark `F.base64(col.cast('binary'))`. Same empirical verification
  set. Encoding bytes directly to a String absorbs Python's
  `.decode('ascii')` post-processing into the helper's return type
  (output is always ASCII).

* `String.levenshteinDist` — Wagner-Fischer DP edit distance over
  Unicode code points (`String.toList`). Matches Spark
  `F.levenshtein`.

* `String.translate` / `String.lpad` / `String.rpad` /
  `String.locate` — Spark `translate` / `lpad` / `rpad` / `locate`,
  per their SQL-source semantics (translate deletes unmatched chars
  and lets the first `from` occurrence win; lpad/rpad cycle the pad
  string and truncate; locate is 1-based with a 1-based start `pos`).
-/

/-- Hex character (uppercase) for a digit in [0, 15]. -/
private def hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

/-- UTF-8 byte-level uppercase hex encoding of a string: each byte
    becomes two uppercase hex digits. Matches Spark `F.hex` over
    `StringType` and Python `s.encode('utf-8').hex().upper()`. -/
def String.toHexUpper (s : String) : String :=
  String.intercalate "" ((String.toUTF8 s).toList.map (fun byte =>
    String.ofList [hexDigitChar (byte.toNat / 16),
                   hexDigitChar (byte.toNat % 16)]))

/-- Base64 alphabet index (0–63) to its character (`A–Z a–z 0–9 + /`). -/
private def base64Char (d : Nat) : Char :=
  if d < 26 then Char.ofNat ('A'.toNat + d)
  else if d < 52 then Char.ofNat ('a'.toNat + (d - 26))
  else if d < 62 then Char.ofNat ('0'.toNat + (d - 52))
  else if d == 62 then '+'
  else '/'

/-- Standard Base64 encoding of a byte list: each 3-byte group is 24
    bits split into four 6-bit indices; trailing 1- / 2-byte groups
    are padded with `=`. Matches Spark `F.base64` and Python
    `base64.b64encode(bytes).decode('ascii')`. -/
def base64EncodeBytes : List UInt8 → String
  | []       => ""
  | [b0]     =>
      let n := b0.toNat
      String.ofList [base64Char (n >>> 2), base64Char ((n <<< 4) &&& 63)]
        ++ "=="
  | [b0, b1] =>
      let n := (b0.toNat <<< 8) ||| b1.toNat
      String.ofList [base64Char (n >>> 10), base64Char ((n >>> 4) &&& 63),
                     base64Char ((n <<< 2) &&& 63)] ++ "="
  | b0 :: b1 :: b2 :: rest =>
      let n := (b0.toNat <<< 16) ||| (b1.toNat <<< 8) ||| b2.toNat
      String.ofList [base64Char (n >>> 18), base64Char ((n >>> 12) &&& 63),
                     base64Char ((n >>> 6) &&& 63), base64Char (n &&& 63)]
        ++ base64EncodeBytes rest

/-- One row of the Levenshtein DP table: given the previous row and
    the next source character, produce the next row. -/
private def levenshteinNextRow (target : List Char) (srcChar : Char)
    (rowIdx : Nat) (prevRow : List Nat) : List Nat :=
  ((target.zip (prevRow.zip prevRow.tail)).foldl
    (fun newRowRev tcp =>
      let left := newRowRev.headD rowIdx
      let cost := if tcp.1 == srcChar then 0 else 1
      min (tcp.2.1 + cost) (min (tcp.2.2 + 1) (left + 1)) :: newRowRev)
    [rowIdx]).reverse

/-- Levenshtein edit distance between two strings, over Unicode code
    points (`String.toList`). Matches Spark `F.levenshtein`. -/
def String.levenshteinDist (a b : String) : Nat :=
  let bChars := b.toList
  ((a.toList.foldl
    (fun (st : Nat × List Nat) srcChar =>
      (st.1 + 1, levenshteinNextRow bChars srcChar (st.1 + 1) st.2))
    (0, List.range (bChars.length + 1))).2).getLastD 0

/-- `String.translate` ≡ Spark `translate(input, from, to)`: replace
    each char of `input` that occurs in `from` with the char at the
    same index in `to`. If `from` is longer than `to`, the chars with
    no `to` counterpart are deleted. On a repeated char in `from`, the
    first occurrence wins (matches Spark's `buildDict` first-write
    guard). -/
def String.translate (input matching replace : String) : String :=
  let fromChars := matching.toList
  let toChars := replace.toList
  String.ofList (input.toList.filterMap (fun c =>
    match fromChars.findIdx? (· == c) with
    | none   => some c           -- not in `from`: keep as-is
    | some i => toChars[i]?))    -- mapped, or deleted when i ≥ |to|

/-- Cycle `pad` to exactly `k` chars; an empty `pad` yields no fill. -/
private def cyclePad (pad : List Char) (k : Nat) : List Char :=
  if pad.isEmpty then []
  else ((List.replicate (k / pad.length + 1) pad).flatten).take k

/-- `String.lpad` ≡ Spark `lpad(s, len, pad)`: left-pad `s` to length
    `len` with the `pad` string repeated; if `s` is longer than `len`
    the result is the first `len` chars. An empty `pad` leaves a short
    `s` unchanged. -/
def String.lpad (s : String) (len : Nat) (pad : String) : String :=
  let chars := s.toList
  if chars.length ≥ len then String.ofList (chars.take len)
  else String.ofList (cyclePad pad.toList (len - chars.length) ++ chars)

/-- `String.rpad` ≡ Spark `rpad(s, len, pad)`: right-pad mirror of
    `String.lpad`. -/
def String.rpad (s : String) (len : Nat) (pad : String) : String :=
  let chars := s.toList
  if chars.length ≥ len then String.ofList (chars.take len)
  else String.ofList (chars ++ cyclePad pad.toList (len - chars.length))

/-- `String.locate` ≡ Spark `locate(substr, s, pos)`: 1-based index of
    the first occurrence of `substr` in `s` at or after the 1-based
    `pos`; `0` if not found. -/
def String.locate (substr s : String) (pos : Nat) : Nat :=
  let sChars := s.toList
  let subChars := substr.toList
  let start := pos - 1
  match (List.range (sChars.length + 1)).find?
      (fun i => decide (start ≤ i) && subChars.isPrefixOf (sChars.drop i)) with
  | some i => i + 1
  | none   => 0

/-- SQL `LIKE` matcher over code points (Spark `like`): `%` matches any
    run including empty, `_` matches exactly one char; a char equal to
    `esc` makes the next pattern char a literal (so `esc%` matches a
    literal `%`). The match is whole-string anchored. -/
def matchLike (esc : Char) (pat text : List Char) : Bool :=
  match pat, text with
  | [],      t => t.isEmpty
  | p :: ps, t =>
      if p == esc then
        match ps, t with
        | q :: qs, c :: cs => c == q && matchLike esc qs cs
        | _,       _       => false        -- escape with no literal/text
      else if p == '%' then
        matchLike esc ps t ||
          (match t with
           | []      => false
           | _ :: cs => matchLike esc (p :: ps) cs)
      else if p == '_' then
        match t with
        | []      => false
        | _ :: cs => matchLike esc ps cs
      else
        match t with
        | []      => false
        | c :: cs => c == p && matchLike esc ps cs
  termination_by pat.length + text.length

/-- Digit value of a base char (`0-9A-Za-z` → `0-35`); `none` otherwise. -/
private def convDigitVal (c : Char) : Option Nat :=
  let n := c.toNat
  if n ≥ '0'.toNat ∧ n ≤ '9'.toNat then some (n - '0'.toNat)
  else if n ≥ 'A'.toNat ∧ n ≤ 'Z'.toNat then some (n - 'A'.toNat + 10)
  else if n ≥ 'a'.toNat ∧ n ≤ 'z'.toNat then some (n - 'a'.toNat + 10)
  else none

/-- `String.conv` ≡ Spark `conv(num, fromBase, toBase)` over arbitrary
    precision. Parses `num` (optional leading `-`) in `fromBase`, then
    renders it in `|toBase|` with uppercase digits; a negative `toBase`
    keeps the sign. NOTE: Spark works on unsigned 64-bit, so a negative
    input with positive `toBase` (64-bit wrap) is a documented gap; in
    range it agrees. Unparseable input / `|toBase| < 2` → `"0"`. -/
def String.conv (num : String) (fromBase : Nat) (toBase : Int) : String :=
  let chars := num.toList
  let (neg, ds) := match chars with
    | '-' :: rest => (true, rest)
    | _           => (false, chars)
  let magOpt := ds.foldl (fun acc c => do
      let a ← acc
      let d ← convDigitVal c
      if d < fromBase then some (a * fromBase + d) else none)
    (some 0)
  match magOpt with
  | none     => "0"
  | some mag =>
      let baseOut := toBase.natAbs
      if baseOut < 2 then "0"
      else
        let digits := String.ofList ((Nat.toDigits baseOut mag).map Char.toUpper)
        if neg ∧ toBase < 0 ∧ mag ≠ 0 then "-" ++ digits else digits

/-- Java `URLEncoder` unreserved set: alphanumerics plus `* - . _`. -/
private def isUrlUnreserved (c : Char) : Bool :=
  c.isAlphanum || c == '*' || c == '-' || c == '.' || c == '_'

/-- `String.urlEncode` ≡ Spark `url_encode` (Java `URLEncoder`,
    `application/x-www-form-urlencoded`): space → `+`, unreserved chars
    pass through, every other char's UTF-8 bytes become `%XY` uppercase. -/
def String.urlEncode (s : String) : String :=
  String.intercalate "" (s.toList.map (fun c =>
    if c == ' ' then "+"
    else if isUrlUnreserved c then String.singleton c
    else String.intercalate ""
      ((String.singleton c).toUTF8.toList.map (fun b =>
        "%" ++ String.ofList
          [hexDigitChar (b.toNat / 16), hexDigitChar (b.toNat % 16)]))))

/-- Insert thousands-separating commas into a run of digit chars. -/
private def groupThousands (digits : String) : String :=
  let withCommas := digits.toList.reverse.zipIdx.flatMap (fun (c, i) =>
    if i ≠ 0 ∧ i % 3 = 0 then [',', c] else [c])
  String.ofList withCommas.reverse

/-- `String.formatNumber` ≡ Spark `format_number(value, d)`: thousands
    commas on the integer part and `d` decimal places, rounded half-up
    (MySQL `FORMAT` style). `d = 0` drops the decimal point. -/
def String.formatNumber (value : Rat) (d : Nat) : String :=
  let neg := value < 0
  let mag : Rat := if neg then -value else value
  let scale : Nat := 10 ^ d
  let rounded : Nat := (Rat.floor (mag * (scale : Rat) + 1 / 2)).toNat
  let intStr := groupThousands (toString (rounded / scale))
  let body := if d = 0 then intStr
              else intStr ++ "." ++ String.lpad (toString (rounded % scale)) d "0"
  if neg ∧ rounded ≠ 0 then "-" ++ body else body
