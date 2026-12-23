/-!
# SpinelJson: spinel-sem が使う小さな JSON

`Lean.Data.Json` を import すると、Lean 本体（パーサ・エラボレータ）の初期化が起動のたびに走り、`spinel-sem` の起動時間の8割を占める
（docs/decisions/2026-12-23-cli-without-lean.md）。`harness/` とやりとりする形だけを、`Lean` を import せずに読み書きする。

- 数は整数だけ（`harness/ast.rb` は Integer・Float のリテラルを文字列で渡す）。小数・指数は読めないものとしてエラーにする
- 証明の外で、テストのための道具（`SpinelRun.lean` と同じ）
-/

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (fields : List (String × Json))
  deriving Inhabited

instance : Coe String Json := ⟨.str⟩

namespace Json

def mkObj (fields : List (String × Json)) : Json := .obj fields

def getObjVal? : Json → String → Except String Json
  | .obj fields, k => match fields.lookup k with
    | some v => .ok v
    | none => .error s!"property not found: {k}"
  | _, _ => .error "object expected"

def getStr? : Json → Except String String
  | .str s => .ok s
  | _ => .error "String expected"

def getBool? : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "Bool expected"

def getArr? : Json → Except String (Array Json)
  | .arr xs => .ok xs
  | _ => .error "Array expected"

/-! ## 書き出し -/

def hex4 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  "\\u" ++ String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

def escape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 0x20 || c.toNat == 0x7f then acc ++ hex4 c.toNat
    else acc.push c

partial def write (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ toString b
  | .num n => acc ++ toString n
  | .str s => acc ++ "\"" ++ escape s ++ "\""
  | .arr xs =>
    let (acc, _) := xs.foldl (init := (acc ++ "[", true)) fun (acc, first) x =>
      (write (if first then acc else acc ++ ",") x, false)
    acc ++ "]"
  | .obj fields =>
    let (acc, _) := fields.foldl (init := (acc ++ "{", true)) fun (acc, first) (k, v) =>
      (write ((if first then acc else acc ++ ",") ++ "\"" ++ escape k ++ "\":") v, false)
    acc ++ "}"

def compress (j : Json) : String := write "" j

/-! ## 読み込み（UTF-8 のバイト列の上で読む。`i` は次に読む位置。読んだものと、その次の位置を返す） -/

def err {α : Type} (i : Nat) (what : String) : Except String α := .error s!"offset {i}: {what}"

/-- 位置 `i` のバイト（終わりなら 0。JSON の構文に 0 は現れない）。 -/
def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

partial def skipWs (b : ByteArray) (i : Nat) : Nat :=
  let c := byteAt b i
  if c == 0x20 || c == 0x0a || c == 0x0d || c == 0x09 then skipWs b (i + 1) else i

def hexDigit? (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n && n ≤ 0x39 then some (n - 0x30)
  else if 0x61 ≤ n && n ≤ 0x66 then some (n - 0x61 + 10)
  else if 0x41 ≤ n && n ≤ 0x46 then some (n - 0x41 + 10)
  else none

def hexQuad (b : ByteArray) (i : Nat) : Except String Nat :=
  (List.range 4).foldlM (init := 0) fun acc k =>
    match hexDigit? (byteAt b (i + k)) with
    | some d => .ok (acc * 16 + d)
    | none => err (i + k) "hex digit expected"

/-- `"` の次の位置 `i` から文字列の終わりまで。`start` から `i` までは、まだ `acc` に足していないそのままのバイト。 -/
partial def parseStr (b : ByteArray) (acc : String) (start i : Nat) : Except String (String × Nat) :=
  let flush : Except String String :=
    if start == i then .ok acc
    else match String.fromUTF8? (b.extract start i) with
      | some s => .ok (acc ++ s)
      | none => err start "invalid UTF-8"
  if i ≥ b.size then err i "unterminated string" else
  match byteAt b i with
  | 0x22 => do pure (← flush, i + 1)
  | 0x5c => do
    let acc ← flush
    let next (c : Char) := parseStr b (acc.push c) (i + 2) (i + 2)
    match byteAt b (i + 1) with
    | 0x22 => next '"'
    | 0x5c => next '\\'
    | 0x2f => next '/'
    | 0x62 => next '\x08'
    | 0x66 => next '\x0c'
    | 0x6e => next '\n'
    | 0x72 => next '\r'
    | 0x74 => next '\t'
    | 0x75 =>
      let hi ← hexQuad b (i + 2)
      if 0xd800 ≤ hi && hi < 0xdc00 then
        unless byteAt b (i + 6) == 0x5c && byteAt b (i + 7) == 0x75 do err (i + 6) "low surrogate expected"
        let lo ← hexQuad b (i + 8)
        unless 0xdc00 ≤ lo && lo < 0xe000 do err (i + 8) "low surrogate expected"
        parseStr b (acc.push (Char.ofNat (0x10000 + (hi - 0xd800) * 0x400 + (lo - 0xdc00)))) (i + 12) (i + 12)
      else if 0xdc00 ≤ hi && hi < 0xe000 then err i "unexpected low surrogate"
      else parseStr b (acc.push (Char.ofNat hi)) (i + 6) (i + 6)
    | _ => err (i + 1) "unknown escape"
  | c => if c < 0x20 then err i "control character in a string" else parseStr b acc start (i + 1)

partial def parseDigits (b : ByteArray) (acc i : Nat) : Nat × Nat :=
  let c := (byteAt b i).toNat
  if 0x30 ≤ c && c ≤ 0x39 then parseDigits b (acc * 10 + (c - 0x30)) (i + 1) else (acc, i)

def parseNum (b : ByteArray) (i : Nat) : Except String (Json × Nat) := do
  let neg := byteAt b i == 0x2d
  let i0 := if neg then i + 1 else i
  let (n, i1) := parseDigits b 0 i0
  if i1 == i0 then err i "a JSON value expected"
  let c := byteAt b i1
  if c == 0x2e || c == 0x65 || c == 0x45 then err i1 "only integers are supported"
  pure (.num (if neg then -(n : Int) else n), i1)

def keyword (b : ByteArray) (i : Nat) (w : String) (v : Json) : Except String (Json × Nat) :=
  if b.extract i (i + w.utf8ByteSize) == w.toUTF8 then .ok (v, i + w.utf8ByteSize) else err i "a JSON value expected"

mutual
partial def parseValue (b : ByteArray) (i : Nat) : Except String (Json × Nat) :=
  let i := skipWs b i
  match byteAt b i with
  | 0x7b =>
    let j := skipWs b (i + 1)
    if byteAt b j == 0x7d then .ok (.obj [], j + 1) else parseFields b [] j
  | 0x5b =>
    let j := skipWs b (i + 1)
    if byteAt b j == 0x5d then .ok (.arr #[], j + 1) else parseItems b #[] j
  | 0x22 => do
    let (s, i) ← parseStr b "" (i + 1) (i + 1)
    pure (.str s, i)
  | 0x74 => keyword b i "true" (.bool true)
  | 0x66 => keyword b i "false" (.bool false)
  | 0x6e => keyword b i "null" .null
  | _ => parseNum b i

partial def parseItems (b : ByteArray) (acc : Array Json) (i : Nat) : Except String (Json × Nat) := do
  let (v, i) ← parseValue b i
  let i := skipWs b i
  match byteAt b i with
  | 0x2c => parseItems b (acc.push v) (i + 1)
  | 0x5d => pure (.arr (acc.push v), i + 1)
  | _ => err i "',' or ']' expected"

partial def parseFields (b : ByteArray) (acc : List (String × Json)) (i : Nat) : Except String (Json × Nat) := do
  let i := skipWs b i
  unless byteAt b i == 0x22 do err i "a field name expected"
  let (k, i) ← parseStr b "" (i + 1) (i + 1)
  let i := skipWs b i
  unless byteAt b i == 0x3a do err i "':' expected"
  let (v, i) ← parseValue b (i + 1)
  let i := skipWs b i
  match byteAt b i with
  | 0x2c => parseFields b ((k, v) :: acc) (i + 1)
  -- 同じ名前が2つあれば、後のものが勝つ（`lookup` は先頭から探す）
  | 0x7d => pure (.obj ((k, v) :: acc), i + 1)
  | _ => err i "',' or '}' expected"
end

def parse (s : String) : Except String Json := do
  let b := s.toUTF8
  let (v, i) ← parseValue b 0
  let i := skipWs b i
  unless i == b.size do err i "unexpected text after the JSON value"
  pure v

end Json
