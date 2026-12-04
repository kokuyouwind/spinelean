import SpinelSem.Eval

namespace SpinelSem.DSL

/-!
# モデル記述用の小さな DSL

Integer の関数をモデルとして書き、Lean の関数として意味（`denote`）を持たせる。
`Codegen.lean` がこれを Ruby の AST に変換し、`Correct.lean` で
「生成したコードを意味論で評価すると `denote` と一致する」ことを示す。

最初の形は **原始再帰の Integer 関数** だけを扱う:

```ruby
def f(n, x1, ..., xk)
  if n == 0
    base            # n, x1..xk を参照できる
  else
    step            # n, x1..xk と、再帰呼び出しの値 `recur` を参照できる
  end               # recur = f(n - 1, a1, ..., ak)   （a1..ak は recArgs）
end
```

`n` は Nat として扱い（モデルの引数は Nat）、Ruby 側には非負の Integer として渡す。
例: 階乗（base = 1, step = n * rec）、累積引数のフィボナッチ（base = a, step = recur, recArgs = [b, a + b]）。
-/

mutual
/-- Integer の式。`recur` は再帰呼び出しの値（step の中でだけ使える）。 -/
inductive IExpr where
  | lit : Int → IExpr
  | var : String → IExpr
  | add : IExpr → IExpr → IExpr
  | sub : IExpr → IExpr → IExpr
  | mul : IExpr → IExpr → IExpr
  | ite : BExpr → IExpr → IExpr → IExpr
  | recur : IExpr

/-- 条件式。 -/
inductive BExpr where
  | lt : IExpr → IExpr → BExpr
  | le : IExpr → IExpr → BExpr
  | eq : IExpr → IExpr → BExpr
end

deriving instance Repr for IExpr
deriving instance Repr for BExpr

/-- 原始再帰の Integer 関数。 -/
structure RecFn where
  name : String
  /-- 再帰で減らす引数（Nat） -/
  counter : String
  /-- そのほかの引数 -/
  params : List String
  base : IExpr
  step : IExpr
  /-- 再帰呼び出しに渡す、counter 以外の引数 -/
  recArgs : List IExpr
  deriving Repr

/-- モデル側の環境。 -/
abbrev Env := List (String × Int)

def Env.get (ρ : Env) (x : String) : Int := (List.lookup x ρ).getD 0

mutual
/-- モデルの意味。`r` は `recur` の値。 -/
def IExpr.denote (ρ : Env) (r : Int) : IExpr → Int
  | .lit n => n
  | .var x => ρ.get x
  | .add a b => a.denote ρ r + b.denote ρ r
  | .sub a b => a.denote ρ r - b.denote ρ r
  | .mul a b => a.denote ρ r * b.denote ρ r
  | .ite c t e => if c.denote ρ r then t.denote ρ r else e.denote ρ r
  | .recur => r

def BExpr.denote (ρ : Env) (r : Int) : BExpr → Bool
  | .lt a b => decide (a.denote ρ r < b.denote ρ r)
  | .le a b => decide (a.denote ρ r ≤ b.denote ρ r)
  | .eq a b => decide (a.denote ρ r = b.denote ρ r)
end

def RecFn.env (f : RecFn) (n : Nat) (xs : List Int) : Env := (f.counter, (n : Int)) :: f.params.zip xs

/-- 関数全体のモデルの意味。n についての構造的再帰。 -/
def RecFn.denote (f : RecFn) : Nat → List Int → Int
  | 0, xs => f.base.denote (f.env 0 xs) 0
  | k + 1, xs =>
    let ρ := f.env (k + 1) xs
    f.step.denote ρ (f.denote k (f.recArgs.map (·.denote ρ 0)))

/-! ## int64 に収まるかの検査（Spinel モードの前提条件）

`denote` と同じ順で評価し、リテラルと `+ - *` の結果がひとつでも int64 の外に出たら `none`。
`if` は選ばれた分岐だけを見る（Ruby と同じ）。 -/

def chk (n : Int) : Option Int := if inInt64 n then some n else none

/-- モードごとの値の検査: CRuby は検査なし、Spinel は int64。 -/
def chkM : SpinelSem.IntMode → Int → Option Int
  | .cruby, n => some n
  | .spinel, n => chk n

mutual
def IExpr.denoteChecked (ρ : Env) (r : Int) : IExpr → Option Int
  | .lit n => chk n
  | .var x => some (ρ.get x)
  | .add a b => do chk ((← a.denoteChecked ρ r) + (← b.denoteChecked ρ r))
  | .sub a b => do chk ((← a.denoteChecked ρ r) - (← b.denoteChecked ρ r))
  | .mul a b => do chk ((← a.denoteChecked ρ r) * (← b.denoteChecked ρ r))
  | .ite c t e => do if (← c.denoteChecked ρ r) then t.denoteChecked ρ r else e.denoteChecked ρ r
  | .recur => some r

def BExpr.denoteChecked (ρ : Env) (r : Int) : BExpr → Option Bool
  | .lt a b => do pure (decide ((← a.denoteChecked ρ r) < (← b.denoteChecked ρ r)))
  | .le a b => do pure (decide ((← a.denoteChecked ρ r) ≤ (← b.denoteChecked ρ r)))
  | .eq a b => do pure (decide ((← a.denoteChecked ρ r) = (← b.denoteChecked ρ r)))
end

def RecFn.denoteChecked (f : RecFn) : Nat → List Int → Option Int
  | 0, xs => f.base.denoteChecked (f.env 0 xs) 0
  | k + 1, xs => do
    let ρ := f.env (k + 1) xs
    let as ← f.recArgs.mapM (·.denoteChecked ρ 0)
    let r ← f.denoteChecked k as
    f.step.denoteChecked ρ r

/-- Spinel モードの前提: 入力と、評価の途中に現れるすべての値が int64 に収まる。 -/
def RecFn.InRange (f : RecFn) (n : Nat) (xs : List Int) : Prop :=
  inInt64 n = true ∧ (∀ x ∈ xs, inInt64 x = true) ∧ (f.denoteChecked n xs).isSome = true

/-! ## 整形式の条件

名前が重ならない、使う変数がすべて引数にある、`recur` は step にだけ現れる、
recArgs の数が params と同じ、Ruby で予約されていない名前を使う、など。
決定可能なので、具体的な関数では `decide` で確かめられる。 -/

mutual
def IExpr.vars : IExpr → List String
  | .lit _ => []
  | .var x => [x]
  | .add a b | .sub a b | .mul a b => a.vars ++ b.vars
  | .ite c t e => c.vars ++ t.vars ++ e.vars
  | .recur => []

def BExpr.vars : BExpr → List String
  | .lt a b | .le a b | .eq a b => a.vars ++ b.vars
end

mutual
def IExpr.hasRec : IExpr → Bool
  | .lit _ | .var _ => false
  | .add a b | .sub a b | .mul a b => a.hasRec || b.hasRec
  | .ite c t e => c.hasRec || t.hasRec || e.hasRec
  | .recur => true

def BExpr.hasRec : BExpr → Bool
  | .lt a b | .le a b | .eq a b => a.hasRec || b.hasRec
end

/-- Ruby のローカル変数・メソッド名として使ってよい名前（小文字か _ で始まる英数字、予約語でない）。 -/
def rubyReserved : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "defined?", "do", "else", "elsif",
   "end", "ensure", "false", "for", "if", "in", "module", "next", "nil", "not", "or", "redo",
   "rescue", "retry", "return", "self", "super", "then", "true", "undef", "unless", "until",
   "when", "while", "yield", "puts", "__FILE__", "__LINE__", "__method__"]

def validIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isLower || c == '_') && cs.all (fun c => c.isAlphanum || c == '_') &&
      !rubyReserved.contains s

def RecFn.WF (f : RecFn) : Prop :=
  let all := f.counter :: f.params
  validIdent f.name = true ∧ topNameOk f.name = true ∧ all.all validIdent = true ∧ all.Nodup ∧ f.name ∉ all ∧
  f.recArgs.length = f.params.length ∧
  f.base.hasRec = false ∧ f.recArgs.all (·.hasRec == false) = true ∧
  (∀ x ∈ f.base.vars ++ f.step.vars ++ (f.recArgs.flatMap IExpr.vars), x ∈ all)

instance (f : RecFn) : Decidable f.WF := by unfold RecFn.WF; infer_instance

/-! ## Ruby と同じ順で評価する検査つきのモデル（遅延の再帰）

`denoteChecked` は step の前に再帰呼び出しを先に（正格に）計算するので、`recur` が選ばれない分岐にあると、
Ruby が実行しない再帰の途中で int64 を超えただけで `none` になる。`denoteL` は Ruby と同じく、
`recur` を評価する位置でだけ再帰の値を計算する（`r` は遅延した値。`r () = none` は「再帰呼び出しを評価すると止まる」）。
遅延にしてあるので、`#eval` でも Ruby が実行しない再帰は計算しない。
（docs/decisions/2026-11-30-recfn-lazy-range.md） -/

/-- 再帰呼び出しのない場所（base と再帰の引数）に渡す、再帰の値。 -/
def noRec : Unit → Option Int := fun _ => none

mutual
def IExpr.denoteL (m : SpinelSem.IntMode) (ρ : Env) (r : Unit → Option Int) : IExpr → Option Int
  | .lit n => chkM m n
  | .var x => some (ρ.get x)
  | .add a b => do chkM m ((← a.denoteL m ρ r) + (← b.denoteL m ρ r))
  | .sub a b => do chkM m ((← a.denoteL m ρ r) - (← b.denoteL m ρ r))
  | .mul a b => do chkM m ((← a.denoteL m ρ r) * (← b.denoteL m ρ r))
  | .ite c t e => do if (← c.denoteL m ρ r) then t.denoteL m ρ r else e.denoteL m ρ r
  | .recur => r ()

def BExpr.denoteL (m : SpinelSem.IntMode) (ρ : Env) (r : Unit → Option Int) : BExpr → Option Bool
  | .lt a b => do pure (decide ((← a.denoteL m ρ r) < (← b.denoteL m ρ r)))
  | .le a b => do pure (decide ((← a.denoteL m ρ r) ≤ (← b.denoteL m ρ r)))
  | .eq a b => do pure (decide ((← a.denoteL m ρ r) = (← b.denoteL m ρ r)))
end

/-- 遅延の再帰つきの関数のモデル。再帰呼び出し（引数の評価を含む）は step が `recur` を評価したときだけ効く。 -/
def RecFn.denoteL (f : RecFn) (m : SpinelSem.IntMode) : Nat → List Int → Option Int
  | 0, xs => f.base.denoteL m (f.env 0 xs) noRec
  | k + 1, xs =>
    let ρ := f.env (k + 1) xs
    f.step.denoteL m ρ (fun _ => do let as ← f.recArgs.mapM (·.denoteL m ρ noRec); f.denoteL m k as)

/-- Spinel モードの範囲の前提（遅延版）: 入力が int64 に収まり、Ruby と同じ順で評価したときに
途中の値がすべて int64 に収まる。`InRange` より弱い（`RecFn.inRangeLazy_of_inRange`）。 -/
def RecFn.InRangeLazy (f : RecFn) (n : Nat) (xs : List Int) : Prop :=
  inInt64 n = true ∧ (∀ x ∈ xs, inInt64 x = true) ∧ (f.denoteL .spinel n xs).isSome = true

/-- モードごとの範囲条件。CRuby モード（多倍長）には範囲の制限がないので常に成り立つ。
Spinel モードでは `InRangeLazy`。 -/
def RecFn.InRangeIn (f : RecFn) : SpinelSem.IntMode → Nat → List Int → Prop
  | .cruby, _, _ => True
  | .spinel, n, xs => f.InRangeLazy n xs

mutual
def IExpr.lits : IExpr → List Int
  | .lit n => [n]
  | .var _ | .recur => []
  | .add a b | .sub a b | .mul a b => a.lits ++ b.lits
  | .ite c t e => c.lits ++ t.lits ++ e.lits

def BExpr.lits : BExpr → List Int
  | .lt a b | .le a b | .eq a b => a.lits ++ b.lits
end

/-- 本体のリテラルがすべて int64 に収まる（収まらないリテラルは Spinel が Bignum にするので意味論の対象外）。 -/
def RecFn.LitsInRange (f : RecFn) : Prop :=
  ∀ n ∈ f.base.lits ++ f.step.lits ++ f.recArgs.flatMap IExpr.lits, inInt64 n = true

instance (f : RecFn) : Decidable f.LitsInRange := by unfold RecFn.LitsInRange; infer_instance

end SpinelSem.DSL
