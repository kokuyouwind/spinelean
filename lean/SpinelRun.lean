import Lean.Data.Json
import SpinelSem
import SpinelSem.Print

/-!
# spinel-sem: 意味論の評価器を CLI として動かす

`harness/` から呼ぶ。stdin に `harness/ast.rb` が出力した JSON の AST を受け取り、
評価器 `SpinelSem.runProgram` で実行する。

    spinel-sem <cruby|spinel> [fuel] < program.json
    spinel-sem gen     # DSL の例から生成したプログラムを JSON で出す

出力の約束（CRuby の振る舞いに合わせ、ハーネスが同じ方法で比較できるようにする）:
- プログラムの stdout をそのまま stdout に出す
- Ruby の例外で止まったら stderr に `spinel-sem: <メッセージ> (<例外クラス>)` を出し、終了ステータス 1
- fuel 切れは `(LeanOutOfFuel)`、モデル外は `(LeanOutOfModel)` を出し、終了ステータス 3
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

/-! ## DSL の例から生成したプログラム（`spinel-sem gen`） -/

open SpinelSem.DSL in
/-- 生成コードの差分テストに使う例: (ファイル名, 関数, n, xs) -/
def genCases : List (String × RecFn × Nat × List Int) :=
  open SpinelSem.DSL.Examples in
  [ ("fact_10", fact, 10, []), ("fact_20", fact, 20, []), ("fact_25", fact, 25, []),
    ("fib_acc_50", fibAcc, 50, [0, 1]), ("fib_acc_92", fibAcc, 92, [0, 1]),
    ("fib_acc_neg", fibAcc, 30, [-3, 7]),
    ("alt_squares_10", altSquares, 10, [1]), ("alt_squares_200", altSquares, 200, [-1]) ]

open SpinelSem.DSL in
/-- 各例について、生成した AST・Ruby ソース・モデルの値・int64 の範囲に収まるかを JSON で出す。 -/
def genJson : Json :=
  Json.arr <| genCases.toArray.map fun (file, f, n, xs) =>
    let p := f.program n xs
    Json.mkObj [
      ("file", file),
      ("wf", Json.bool (decide f.WF)),
      ("source", Program.toRuby p),
      ("ast", encodeProgram p),
      ("model_stdout", toString (f.denote n xs) ++ "\n"),
      ("in_range", Json.bool (inInt64 n && xs.all inInt64 && (f.denoteChecked n xs).isSome))]

end SpinelRun

def main (args : List String) : IO UInt32 := do
  if args == ["gen"] then
    IO.println SpinelRun.genJson.compress
    return 0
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
