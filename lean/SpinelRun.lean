import Lean.Data.Json
import SpinelSem

/-!
# spinel-sem: 意味論の評価器を CLI として動かす

`harness/` から呼ぶ。stdin に `harness/ast.rb` が出力した JSON の AST を受け取り、
評価器 `SpinelSem.runProgram` で実行する。

    spinel-sem <cruby|spinel> [fuel] < program.json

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

end SpinelRun

def main (args : List String) : IO UInt32 := do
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
