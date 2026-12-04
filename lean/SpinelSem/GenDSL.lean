import SpinelSem.DSL

namespace SpinelSem.DSL

open SpinelSem (IntMode)

/-!
# 一般の再帰関数の DSL（`GenFn`）

`RecFn`（原始再帰）を広げて、本体の中で自分自身を **何回でも、どんな引数でも** 呼べるようにする
（docs/decisions/2026-11-29-general-recursion-dsl.md）。

```ruby
def f(x1, ..., xk)
  <body>        # 式。f(e1, ..., ek) を何回でも書ける（引数の中に書いてもよい）
end
```

例: 2回の再帰の `fib(n) = fib(n - 1) + fib(n - 2)`、ユークリッドの互除法 `gcd(a, b) = gcd(b, a % b)`。

一般の再帰は止まるとは限らないので、モデルの意味は **再帰の深さの上限（fuel）つき** の
部分関数 `GenFn.denoteM m k xs : Option Int` にする。`k` は呼び出しの入れ子の深さの上限。
「モデルが値 v を持つ」は `∃ k, f.denote k xs = some v`（`GenFn.Denotes`）。
具体的な関数では、これが素朴な Lean の関数（例: `fibSpec`）と一致することを別に証明する。

`RecFn` の主要定理（凍結済み）はそのまま残し、`GenFn` には新しい定理を足す。
-/

mutual
/-- Integer の式。`call` は自分自身の呼び出し。 -/
inductive GExpr where
  | lit : Int → GExpr
  | var : String → GExpr
  | add : GExpr → GExpr → GExpr
  | sub : GExpr → GExpr → GExpr
  | mul : GExpr → GExpr → GExpr
  /-- `a / b`（床除算）。b = 0 なら Ruby では ZeroDivisionError で、モデルは値を持たない -/
  | div : GExpr → GExpr → GExpr
  /-- `a % b`（床剰余）。b = 0 の扱いは div と同じ -/
  | mod : GExpr → GExpr → GExpr
  | ite : GCond → GExpr → GExpr → GExpr
  | call : GArgs → GExpr

/-- 条件式。 -/
inductive GCond where
  | lt : GExpr → GExpr → GCond
  | le : GExpr → GExpr → GCond
  | eq : GExpr → GExpr → GCond

/-- 呼び出しの引数の列（`List GExpr` の代わり。入れ子の帰納型を避けて証明を素直にする）。 -/
inductive GArgs where
  | nil : GArgs
  | cons : GExpr → GArgs → GArgs
end

deriving instance Repr for GExpr
deriving instance Repr for GCond
deriving instance Repr for GArgs

/-- 一般の再帰関数。 -/
structure GenFn where
  name : String
  params : List String
  body : GExpr
  deriving Repr

/-! ## モデルの意味

式の意味は、自分自身の呼び出しの意味 `call : List Int → Option Int` を受け取って決める。
関数の意味 `GenFn.denoteM` は、深さの上限 `k` についての構造的再帰で、
本体の中の呼び出しを深さ `k - 1` の自分自身で解釈する。

モード `m` は Integer の範囲の検査（`chkM`）だけを切り替える:
`.cruby` は検査なし（多倍長）、`.spinel` はリテラルと `+ - * / %` の結果が int64 に収まらなければ `none`。
`/ %` は Ruby と同じ床除算（`Int.fdiv` / `Int.fmod`）で、0 で割ると `none`。 -/

mutual
def GExpr.den (m : IntMode) (call : List Int → Option Int) (ρ : Env) : GExpr → Option Int
  | .lit n => chkM m n
  | .var x => some (ρ.get x)
  | .add a b => do chkM m ((← a.den m call ρ) + (← b.den m call ρ))
  | .sub a b => do chkM m ((← a.den m call ρ) - (← b.den m call ρ))
  | .mul a b => do chkM m ((← a.den m call ρ) * (← b.den m call ρ))
  | .div a b => do
    let x ← a.den m call ρ
    let y ← b.den m call ρ
    if y = 0 then none else chkM m (x.fdiv y)
  | .mod a b => do
    let x ← a.den m call ρ
    let y ← b.den m call ρ
    if y = 0 then none else chkM m (x.fmod y)
  | .ite c t e => do if (← c.den m call ρ) then t.den m call ρ else e.den m call ρ
  | .call as => do call (← as.den m call ρ)

def GCond.den (m : IntMode) (call : List Int → Option Int) (ρ : Env) : GCond → Option Bool
  | .lt a b => do pure (decide ((← a.den m call ρ) < (← b.den m call ρ)))
  | .le a b => do pure (decide ((← a.den m call ρ) ≤ (← b.den m call ρ)))
  | .eq a b => do pure (decide ((← a.den m call ρ) = (← b.den m call ρ)))

/-- 引数を左から順に評価する。 -/
def GArgs.den (m : IntMode) (call : List Int → Option Int) (ρ : Env) : GArgs → Option (List Int)
  | .nil => some []
  | .cons a as => do
    let v ← a.den m call ρ
    let vs ← as.den m call ρ
    pure (v :: vs)
end

/-- 深さの上限 `k` つきの関数の意味。`k = 0` では呼び出せない（`none`）。 -/
def GenFn.denoteM (f : GenFn) (m : IntMode) : Nat → List Int → Option Int
  | 0, _ => none
  | k + 1, xs => f.body.den m (f.denoteM m k) (f.params.zip xs)

/-- CRuby モードのモデル（多倍長）。 -/
abbrev GenFn.denote (f : GenFn) : Nat → List Int → Option Int := f.denoteM .cruby

/-- int64 の範囲を検査するモデル（Spinel モードの前提条件に使う）。 -/
abbrev GenFn.denoteChecked (f : GenFn) : Nat → List Int → Option Int := f.denoteM .spinel

/-- モデルが値 `v` を持つ: 十分な深さで評価すると `v` になる。 -/
def GenFn.Denotes (f : GenFn) (xs : List Int) (v : Int) : Prop := ∃ k, f.denote k xs = some v

/-- Spinel モードの前提: 入力が int64 に収まり、ある深さで、途中の値がすべて int64 に収まったまま評価が終わる。 -/
def GenFn.InRange (f : GenFn) (xs : List Int) : Prop :=
  (∀ x ∈ xs, inInt64 x = true) ∧ ∃ k, (f.denoteChecked k xs).isSome = true

/-- モードごとの範囲条件。CRuby モード（多倍長）には範囲の制限がないので常に成り立つ。
Spinel モードでは `InRange`（入力と途中の値がすべて int64 に収まる）。 -/
def GenFn.InRangeIn (f : GenFn) : IntMode → List Int → Prop
  | .cruby, _ => True
  | .spinel, xs => f.InRange xs

/-! ## 整形式の条件

名前が Ruby の識別子として正しく重ならない、使う変数がすべて引数にある、
すべての呼び出しの引数の数が params と同じ。決定可能なので、具体的な関数では `decide` で確かめる。 -/

mutual
def GExpr.vars : GExpr → List String
  | .lit _ => []
  | .var x => [x]
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.vars ++ b.vars
  | .ite c t e => c.vars ++ t.vars ++ e.vars
  | .call as => as.vars

def GCond.vars : GCond → List String
  | .lt a b | .le a b | .eq a b => a.vars ++ b.vars

def GArgs.vars : GArgs → List String
  | .nil => []
  | .cons a as => a.vars ++ as.vars
end

def GArgs.len : GArgs → Nat
  | .nil => 0
  | .cons _ as => as.len + 1

mutual
/-- 式の中のすべての呼び出しの、引数の数。 -/
def GExpr.arities : GExpr → List Nat
  | .lit _ | .var _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.arities ++ b.arities
  | .ite c t e => c.arities ++ t.arities ++ e.arities
  | .call as => as.len :: as.arities

def GCond.arities : GCond → List Nat
  | .lt a b | .le a b | .eq a b => a.arities ++ b.arities

def GArgs.arities : GArgs → List Nat
  | .nil => []
  | .cons a as => a.arities ++ as.arities
end

mutual
/-- 式の中の整数リテラル。 -/
def GExpr.lits : GExpr → List Int
  | .lit n => [n]
  | .var _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.lits ++ b.lits
  | .ite c t e => c.lits ++ t.lits ++ e.lits
  | .call as => as.lits

def GCond.lits : GCond → List Int
  | .lt a b | .le a b | .eq a b => a.lits ++ b.lits

def GArgs.lits : GArgs → List Int
  | .nil => []
  | .cons a as => a.lits ++ as.lits
end

/-- 本体の整数リテラルがすべて int64 に収まる（Spinel はそれ以外を Bignum にするので、意味論の対象外になる）。 -/
def GenFn.LitsInRange (f : GenFn) : Prop := ∀ n ∈ f.body.lits, inInt64 n = true

instance (f : GenFn) : Decidable f.LitsInRange := by unfold GenFn.LitsInRange; infer_instance

def GenFn.WF (f : GenFn) : Prop :=
  validIdent f.name = true ∧ topNameOk f.name = true ∧ f.params.all validIdent = true ∧ f.params.Nodup ∧ f.name ∉ f.params ∧
  (∀ x ∈ f.body.vars, x ∈ f.params) ∧ (∀ k ∈ f.body.arities, k = f.params.length)

instance (f : GenFn) : Decidable f.WF := by unfold GenFn.WF; infer_instance

end SpinelSem.DSL
