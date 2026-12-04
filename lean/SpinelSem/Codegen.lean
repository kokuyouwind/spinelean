import SpinelSem.DSL

namespace SpinelSem.DSL

/-!
# DSL → Ruby AST

`RecFn` から、`SpinelSem.Syntax` の `MethodDef` を作る。生成するのは

```ruby
def f(n, x1, ..., xk)
  if n == 0
    <base>
  else
    <step>      # recur の位置に f(n - 1, <a1>, ..., <ak>)
  end
end
```

AST → Ruby ソースの文字列化は証明の外（`Print.lean`）。
-/

mutual
/-- `r` は `recur` の位置に置く式（再帰呼び出し）。 -/
def IExpr.toExpr (r : Expr) : IExpr → Expr
  | .lit n => .int n
  | .var x => .var x
  | .add a b => .binop .add (a.toExpr r) (b.toExpr r)
  | .sub a b => .binop .sub (a.toExpr r) (b.toExpr r)
  | .mul a b => .binop .mul (a.toExpr r) (b.toExpr r)
  | .ite c t e => .ite (c.toExpr r) (t.toExpr r) (e.toExpr r)
  | .recur => r

def BExpr.toExpr (r : Expr) : BExpr → Expr
  | .lt a b => .binop .lt (a.toExpr r) (b.toExpr r)
  | .le a b => .binop .le (a.toExpr r) (b.toExpr r)
  | .eq a b => .binop .eq (a.toExpr r) (b.toExpr r)
end

/-- 再帰呼び出し `f(n - 1, a1, ..., ak)`。 -/
def RecFn.recCall (f : RecFn) : Expr :=
  .call f.name (.binop .sub (.var f.counter) (.int 1) :: f.recArgs.map (·.toExpr .nil))

def RecFn.codegen (f : RecFn) : MethodDef where
  name := f.name
  params := f.counter :: f.params
  body := .ite (.binop .eq (.var f.counter) (.int 0)) (f.base.toExpr .nil) (f.step.toExpr f.recCall)

/-- 生成した関数を1回呼んで結果を出力するプログラム: `def f ...; puts f(n, x1, ..., xk)`。 -/
def RecFn.program (f : RecFn) (n : Nat) (xs : List Int) : Program :=
  [.defn f.codegen, .expr (.puts [.call f.name ((n : Int) :: xs |>.map Expr.int)])]

/-- 整形式の関数から生成した `def` の名前は、トップレベルに定義できる（`runTop` が受け付ける）。 -/
theorem RecFn.codegen_topDefOk {f : RecFn} (hwf : f.WF) : SpinelSem.topDefOk f.codegen = true := hwf.2.1

end SpinelSem.DSL
