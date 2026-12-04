import SpinelSem.GenDSL
import SpinelSem.Codegen

namespace SpinelSem.DSL

/-!
# `GenFn` → Ruby AST

```ruby
def f(x1, ..., xk)
  <body>        # call の位置に f(<a1>, ..., <ak>)
end
```

AST → Ruby ソースの文字列化は証明の外（`Print.lean`）。
-/

mutual
/-- `fn` は呼び出すメソッドの名前（生成する関数自身）。 -/
def GExpr.toExpr (fn : String) : GExpr → Expr
  | .lit n => .int n
  | .var x => .var x
  | .add a b => .binop .add (a.toExpr fn) (b.toExpr fn)
  | .sub a b => .binop .sub (a.toExpr fn) (b.toExpr fn)
  | .mul a b => .binop .mul (a.toExpr fn) (b.toExpr fn)
  | .div a b => .binop .div (a.toExpr fn) (b.toExpr fn)
  | .mod a b => .binop .mod (a.toExpr fn) (b.toExpr fn)
  | .ite c t e => .ite (c.toExpr fn) (t.toExpr fn) (e.toExpr fn)
  | .call as => .call fn (as.toExprs fn)

def GCond.toExpr (fn : String) : GCond → Expr
  | .lt a b => .binop .lt (a.toExpr fn) (b.toExpr fn)
  | .le a b => .binop .le (a.toExpr fn) (b.toExpr fn)
  | .eq a b => .binop .eq (a.toExpr fn) (b.toExpr fn)

def GArgs.toExprs (fn : String) : GArgs → List Expr
  | .nil => []
  | .cons a as => a.toExpr fn :: as.toExprs fn
end

def GenFn.codegen (f : GenFn) : MethodDef where
  name := f.name
  params := f.params
  body := f.body.toExpr f.name

/-- 生成した関数を1回呼んで結果を出力するプログラム: `def f ...; puts f(x1, ..., xk)`。 -/
def GenFn.program (f : GenFn) (xs : List Int) : Program :=
  [.defn f.codegen, .expr (.puts [.call f.name (xs.map Expr.int)])]

/-- 整形式の関数から生成した `def` の名前は、トップレベルに定義できる（`runTop` が受け付ける）。 -/
theorem GenFn.codegen_topDefOk {f : GenFn} (hwf : f.WF) : SpinelSem.topDefOk f.codegen = true := hwf.2.1

end SpinelSem.DSL
