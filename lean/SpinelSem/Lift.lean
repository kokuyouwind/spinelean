import SpinelSem.GenCodegen

namespace SpinelSem.DSL

/-!
# Ruby の AST → `GenFn` の持ち上げ

spinelean の Ruby の本命の流れ（docs/decisions/2026-11-30-ruby-lift.md）:

```
Ruby ソース ─(Prism / harness/ast.rb / spinel-sem lean-src)→ 意味論の AST（lean/SpinelSem/FromRuby/*.lean）
            ─(liftMethod / liftProgram、この定義)→ GenFn
            ─(gen_codegen_correct)→ 「この Ruby を評価するとモデルどおり」
```

持ち上げは `GenFn.codegen` の逆向きの部分関数で、`GenFn` の形をしていない AST には `none` を返す。
正しさ（`LiftProof.lean`）は「持ち上げた結果を生成し直すと元の AST とちょうど一致する」
（`liftMethod_sound`: `liftMethod d = some f → f.WF ∧ f.codegen = d`）。
具体的な Ruby ファイルについては、持ち上げをカーネルで計算する（`rfl` / `decide`）。

推測で近い形に直すことはしない。たとえば `a > b` を `b < a` に読み替えると評価順が変わるので、
`GCond` にない比較（`> >= !=`）は持ち上げない（`none`）。
-/

/-- 2つのリストの要素ごとの関係（core に `List.Forall₂` が無いので定義する）。 -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

mutual
/-- `fn` は自己再帰の呼び出しとみなすメソッド名。`GExpr.toExpr fn` の逆。 -/
def liftExpr (fn : String) : Expr → Option GExpr
  | .int n => some (.lit n)
  | .var x => some (.var x)
  | .binop .add a b => do pure (.add (← liftExpr fn a) (← liftExpr fn b))
  | .binop .sub a b => do pure (.sub (← liftExpr fn a) (← liftExpr fn b))
  | .binop .mul a b => do pure (.mul (← liftExpr fn a) (← liftExpr fn b))
  | .binop .div a b => do pure (.div (← liftExpr fn a) (← liftExpr fn b))
  | .binop .mod a b => do pure (.mod (← liftExpr fn a) (← liftExpr fn b))
  | .ite c t e => do pure (.ite (← liftCond fn c) (← liftExpr fn t) (← liftExpr fn e))
  | .call g as => if g = fn then do pure (.call (← liftArgs fn as)) else none
  | _ => none

/-- `GCond.toExpr fn` の逆。 -/
def liftCond (fn : String) : Expr → Option GCond
  | .binop .lt a b => do pure (.lt (← liftExpr fn a) (← liftExpr fn b))
  | .binop .le a b => do pure (.le (← liftExpr fn a) (← liftExpr fn b))
  | .binop .eq a b => do pure (.eq (← liftExpr fn a) (← liftExpr fn b))
  | _ => none

/-- `GArgs.toExprs fn` の逆。 -/
def liftArgs (fn : String) : List Expr → Option GArgs
  | [] => some .nil
  | a :: as => do pure (.cons (← liftExpr fn a) (← liftArgs fn as))
end

/-- メソッド定義を `GenFn` に持ち上げる。整形式（`GenFn.WF`）でなければ `none`。 -/
def liftMethod (d : MethodDef) : Option GenFn :=
  -- `&blk` を受け取るメソッドと既定引数のあるメソッド、Struct の newは中間表現にない
  if d.blockParam.isSome || !d.defaults.isEmpty || d.arityMsg.isSome || d.rest.isSome then none else do
  let body ← liftExpr d.name d.body
  let f : GenFn := { name := d.name, params := d.params, body }
  if f.WF then some f else none

/-- 整数リテラルの列。 -/
def liftInts : List Expr → Option (List Int)
  | [] => some []
  | .int n :: es => do pure (n :: (← liftInts es))
  | _ => none

/-- トップレベルの `puts f(n1, ..., nk)`（引数は整数リテラル、数は params と同じ）の引数を取り出す。 -/
def liftCall (f : GenFn) : TopStmt → Option (List Int)
  | .expr (.puts [.call g args]) => do
    if g = f.name then
      let xs ← liftInts args
      if xs.length = f.params.length then some xs else none
    else none
  | _ => none

def liftCalls (f : GenFn) : List TopStmt → Option (List (List Int))
  | [] => some []
  | s :: ss => do pure ((← liftCall f s) :: (← liftCalls f ss))

/-- `def f ...` に続けて `puts f(...)` を並べた Ruby のプログラム。 -/
def GenFn.programMany (f : GenFn) (calls : List (List Int)) : Program :=
  .defn f.codegen :: calls.map fun xs => .expr (.puts [.call f.name (xs.map Expr.int)])

/-- プログラム全体を持ち上げる: 最初の文がメソッド定義、残りがその呼び出しの `puts`。
返すのは持ち上げた関数と、呼び出しごとの引数。 -/
def liftProgram : Program → Option (GenFn × List (List Int))
  | .defn d :: rest => do
    let f ← liftMethod d
    let calls ← liftCalls f rest
    pure (f, calls)
  | _ => none

/-- 呼び出しの結果を順に1行ずつ出力して正常終了。 -/
def expectedMany (vs : List Int) : RunResult :=
  { stdout := String.join (vs.map fun v => toString v ++ "\n"), error := none }

end SpinelSem.DSL
