import Lean.Data.Json
import SpinelSem
import SpinelSem.Print

/-!
# spinel-sem: 意味論の評価器を CLI として動かす

`harness/` から呼ぶ。stdin に `harness/ast.rb` が出力した JSON の AST を受け取り、
評価器 `SpinelSem.runProgram` で実行する。

    spinel-sem <cruby|spinel> [fuel] < program.json
    spinel-sem gen     # DSL の例から生成したプログラムを JSON で出す
    spinel-sem lean-src <Module> <path> < program.json   # AST を Lean のソースにする

出力の約束（CRuby の振る舞いに合わせ、ハーネスが同じ方法で比較できるようにする）:
- プログラムの stdout をそのまま stdout に出す
- Ruby の例外で止まったら stderr に `spinel-sem: <メッセージ> (<例外クラス>)` を出し、終了ステータス 1
- fuel 切れは `(LeanOutOfFuel)`、意味論の対象外は `(LeanOutOfModel)` を出し、終了ステータス 3
- JSON が読めないときは終了ステータス 4

この CLI（JSON の読み込みと、コンパイルされた評価器の実行）は証明の外で、テストのための道具。
-/

open Lean (Json)
open SpinelSem

namespace SpinelRun

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?

def arr (j : Json) (k : String) : Except String (Array Json) := do (← field j k).getArr?

partial def decodeExpr (j : Json) : Except String Expr := do
  match ← str j "t" with
  | "int" =>
    let s ← str j "v"
    match s.toInt? with
    | some n => pure (.int n)
    | none => throw s!"bad integer literal: {s}"
  | "true" => pure (.bool true)
  | "false" => pure (.bool false)
  | "nil" => pure .nil
  | "var" => pure (.var (← str j "name"))
  | "assign" => pure (.assign (← str j "name") (← decodeExpr (← field j "value")))
  | "neg" => pure (.neg (← decodeExpr (← field j "arg")))
  | "binop" =>
    let op ← str j "op"
    match BinOp.ofName? op with
    | some o => pure (.binop o (← decodeExpr (← field j "lhs")) (← decodeExpr (← field j "rhs")))
    | none => throw s!"unknown operator: {op}"
  | "if" =>
    pure (.ite (← decodeExpr (← field j "cond")) (← decodeExpr (← field j "then"))
      (← decodeExpr (← field j "else")))
  | "seq" => pure (.seq (← decodeExpr (← field j "first")) (← decodeExpr (← field j "second")))
  | "call" => pure (.call (← str j "name") (← (← arr j "args").toList.mapM decodeExpr))
  | "puts" => pure (.puts (← (← arr j "args").toList.mapM decodeExpr))
  | t => throw s!"unknown expression tag: {t}"

def decodeTop (j : Json) : Except String TopStmt := do
  match ← str j "t" with
  | "def" =>
    let params ← (← arr j "params").toList.mapM (·.getStr?)
    pure (.defn { name := ← str j "name", params, body := ← decodeExpr (← field j "body") })
  | "expr" => pure (.expr (← decodeExpr (← field j "e")))
  | t => throw s!"unknown top-level tag: {t}"

def decodeProgram (j : Json) : Except String Program := do
  (← j.getArr?).toList.mapM decodeTop

/-! ## AST → JSON（`harness/ast.rb` と同じ形。Prism での再パース結果と突き合わせる） -/

partial def encodeExpr : Expr → Json
  | .int n => Json.mkObj [("t", "int"), ("v", toString n)]
  | .bool true => Json.mkObj [("t", "true")]
  | .bool false => Json.mkObj [("t", "false")]
  | .nil => Json.mkObj [("t", "nil")]
  | .var x => Json.mkObj [("t", "var"), ("name", x)]
  | .assign x e => Json.mkObj [("t", "assign"), ("name", x), ("value", encodeExpr e)]
  | .neg e => Json.mkObj [("t", "neg"), ("arg", encodeExpr e)]
  | .binop op a b => Json.mkObj [("t", "binop"), ("op", op.name), ("lhs", encodeExpr a), ("rhs", encodeExpr b)]
  | .ite c t e => Json.mkObj [("t", "if"), ("cond", encodeExpr c), ("then", encodeExpr t), ("else", encodeExpr e)]
  | .seq a b => Json.mkObj [("t", "seq"), ("first", encodeExpr a), ("second", encodeExpr b)]
  | .call f args => Json.mkObj [("t", "call"), ("name", f), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .puts args => Json.mkObj [("t", "puts"), ("args", Json.arr (args.map encodeExpr).toArray)]

def encodeTop : TopStmt → Json
  | .defn m => Json.mkObj [("t", "def"), ("name", m.name),
      ("params", Json.arr (m.params.map Json.str).toArray), ("body", encodeExpr m.body)]
  | .expr e => Json.mkObj [("t", "expr"), ("e", encodeExpr e)]

def encodeProgram (p : Program) : Json := Json.arr (p.map encodeTop).toArray

/-! ## AST → Lean のソース（`spinel-sem lean-src`）

Ruby のファイルを `lean/SpinelSem/FromRuby/*.lean` の定義にする（`harness/ruby_to_lean.rb` から呼ぶ）。
差分テストと同じ JSON の読み込み（`decodeProgram`）を通すので、証明の対象の AST と差分テストで動かす AST は同じもの。 -/

def leanStr (s : String) : String := s.quote

def leanInt (n : Int) : String := if n < 0 then s!"({n})" else toString n

def binOpLeanName : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .eq => "eq" | .ne => "ne"

partial def exprToLean : Expr → String
  | .int n => s!"(.int {leanInt n})"
  | .bool b => s!"(.bool {b})"
  | .nil => ".nil"
  | .var x => s!"(.var {leanStr x})"
  | .assign x e => s!"(.assign {leanStr x} {exprToLean e})"
  | .neg e => s!"(.neg {exprToLean e})"
  | .binop op a b => s!"(.binop .{binOpLeanName op} {exprToLean a} {exprToLean b})"
  | .ite c t e => s!"(.ite {exprToLean c} {exprToLean t} {exprToLean e})"
  | .seq a b => s!"(.seq {exprToLean a} {exprToLean b})"
  | .call f args => s!"(.call {leanStr f} [{", ".intercalate (args.map exprToLean)}])"
  | .puts args => s!"(.puts [{", ".intercalate (args.map exprToLean)}])"

/-- Lean の識別子として `«name»` で書けるメソッド名か（Ruby の識別子の形だけ許す）。 -/
def leanSafeName (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c == '_') && s != "program"

def programToLean (modName srcPath : String) (p : Program) : Except String String := do
  let mut defs : Array String := #[]
  let mut stmts : Array String := #[]
  let mut seen : List String := []
  for t in p do
    match t with
    | .defn m =>
      unless leanSafeName m.name do throw s!"method name not supported by lean-src: {m.name}"
      if seen.contains m.name then throw s!"method defined twice: {m.name}"
      seen := m.name :: seen
      defs := defs.push s!"/-- `def {m.name}({", ".intercalate m.params})` -/
def «{m.name}» : MethodDef where
  name := {leanStr m.name}
  params := [{", ".intercalate (m.params.map leanStr)}]
  body := {exprToLean m.body}
"
      stmts := stmts.push s!".defn «{m.name}»"
    | .expr e => stmts := stmts.push s!".expr {exprToLean e}"
  let body := ",\n  ".intercalate stmts.toList
  pure s!"-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: {srcPath}（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Syntax

namespace SpinelSem.FromRuby.{modName}

open SpinelSem

{"\n".intercalate defs.toList}
/-- `{srcPath}` のプログラム全体。 -/
def program : Program := [
  {body}]

end SpinelSem.FromRuby.{modName}
"

/-! ## DSL の例から生成したプログラム（`spinel-sem gen`） -/

/-- 生成コードの差分テストに使う例（RecFn と GenFn の両方）。 -/
structure GenCase where
  file : String
  wf : Bool
  program : Program
  /-- モデルの値（GenFn は部分関数なので、深さの上限内に値がなければ none） -/
  model : Option Int
  inRange : Bool
  /-- 境界の定理（`CodegenExact` / `GenCodegenExact`）の前提を満たし、範囲外なので Spinel で RangeError になるはずの例 -/
  rangeError : Bool := false

open SpinelSem.DSL in
def recCase (file : String) (f : RecFn) (n : Nat) (xs : List Int) : GenCase :=
  let inRange := inInt64 n && xs.all inInt64 && (f.denoteL .spinel n xs).isSome
  -- モデルの値は遅延版で計算する（`RecFn.denoteL_cruby` で `denote` と同じ。正格版は使われない再帰の引数まで計算する）
  { file, wf := decide f.WF, program := f.program n xs, model := f.denoteL .cruby n xs, inRange,
    rangeError := decide f.LitsInRange && inInt64 n && xs.all inInt64 && !inRange }

/-- GenFn のモデルを評価するときの深さの上限。 -/
def genDepth : Nat := 10000

open SpinelSem.DSL in
def genFnCase (file : String) (f : GenFn) (xs : List Int) : GenCase :=
  let inRange := xs.all inInt64 && (f.denoteChecked genDepth xs).isSome
  { file, wf := decide f.WF, program := f.program xs, model := f.denote genDepth xs, inRange,
    rangeError := decide f.LitsInRange && xs.all inInt64 && (f.denote genDepth xs).isSome && !inRange }

open SpinelSem.DSL SpinelSem.DSL.Examples in
def genCases : List GenCase :=
  [ recCase "fact_10" fact 10 [], recCase "fact_20" fact 20 [], recCase "fact_25" fact 25 [],
    recCase "fib_acc_50" fibAcc 50 [0, 1], recCase "fib_acc_92" fibAcc 92 [0, 1],
    recCase "fib_acc_neg" fibAcc 30 [-3, 7],
    recCase "alt_squares_10" altSquares 10 [1], recCase "alt_squares_200" altSquares 200 [-1],
    recCase "lazy_rec_1" lazyRec 1 [1099511627776], recCase "lazy_rec_101" lazyRec 101 [1099511627776],
    genFnCase "fib_0" fib [0], genFnCase "fib_1" fib [1], genFnCase "fib_10" fib [10],
    genFnCase "fib_25" fib [25], genFnCase "fib_neg" fib [-5],
    genFnCase "ack_2_3" ack [2, 3], genFnCase "ack_3_3" ack [3, 3],
    genFnCase "pow2_62" pow2 [62], genFnCase "pow2_63" pow2 [63], genFnCase "pow2_100" pow2 [100],
    genFnCase "gcd_48_18" gcd [48, 18], genFnCase "gcd_1071_462" gcd [1071, 462],
    genFnCase "gcd_0_5" gcd [0, 5], genFnCase "gcd_5_0" gcd [5, 0],
    genFnCase "gcd_fib_92_91" gcd [7540113804746346429, 4660046610375530309],
    genFnCase "gcd_int64max" gcd [9223372036854775807, 9223372036854775806],
    genFnCase "gcd_neg" gcd [-48, 18], genFnCase "gcd_neg2" gcd [48, -18],
    genFnCase "digits_0" digits [0], genFnCase "digits_12345" digits [12345],
    genFnCase "digits_int64max" digits [9223372036854775807], genFnCase "digits_neg" digits [-7] ]

/-- 各例について、生成した AST・Ruby ソース・モデルの値・int64 の範囲に収まるかを JSON で出す。 -/
def genJson : Json :=
  Json.arr <| genCases.toArray.map fun c =>
    Json.mkObj [
      ("file", c.file),
      ("wf", Json.bool c.wf),
      ("source", Program.toRuby c.program),
      ("ast", encodeProgram c.program),
      ("model_stdout", match c.model with | some v => toString v ++ "\n" | none => Json.null),
      ("in_range", Json.bool c.inRange),
      ("range_error", Json.bool c.rangeError)]

end SpinelRun

def main (args : List String) : IO UInt32 := do
  if args == ["gen"] then
    IO.println SpinelRun.genJson.compress
    return 0
  if let ["lean-src", modName, srcPath] := args then
    let input ← (← IO.getStdin).readToEnd
    match Json.parse input >>= SpinelRun.decodeProgram >>= SpinelRun.programToLean modName srcPath with
    | .ok src => IO.print src; return 0
    | .error e => IO.eprintln s!"spinel-sem: cannot convert program: {e}"; return 4
  let (mode, fuel) ← match args with
    | [m] => pure (m, 1000000)
    | [m, f] => pure (m, f.toNat!)
    | _ => IO.eprintln "usage: spinel-sem <cruby|spinel> [fuel] < program.json"; return 4
  let mode ← match mode with
    | "cruby" => pure IntMode.cruby
    | "spinel" => pure IntMode.spinel
    | m => IO.eprintln s!"unknown mode: {m}"; return 4
  let input ← (← IO.getStdin).readToEnd
  let prog ← match Json.parse input >>= SpinelRun.decodeProgram with
    | .ok p => pure p
    | .error e => IO.eprintln s!"spinel-sem: cannot read program: {e}"; return 4
  let r := runProgram mode fuel prog
  IO.print r.stdout
  match r.error with
  | none => return 0
  | some (.exc cls msg) => IO.eprintln s!"spinel-sem: {msg} ({cls})"; return 1
  | some .outOfFuel => IO.eprintln "spinel-sem: out of fuel (LeanOutOfFuel)"; return 3
  | some (.outOfModel why) => IO.eprintln s!"spinel-sem: {why} (LeanOutOfModel)"; return 3
