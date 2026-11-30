-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fraction.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Frac

open SpinelSem

/-- `def gcd(a, b)` -/
def «gcd» : MethodDef where
  name := "gcd"
  params := ["a", "b"]
  body := (.ite (.binop .eq (.var "b") (.int 0)) (.var "a") (.call "gcd" [(.var "b"), (.binop .mod (.var "a") (.var "b"))]))

/-- `def abs(x)` -/
def «abs» : MethodDef where
  name := "abs"
  params := ["x"]
  body := (.ite (.binop .lt (.var "x") (.int 0)) (.neg (.var "x")) (.var "x"))

/-- `class Fraction` の `def initialize(n, d)` -/
def Fraction.«initialize» : MethodDef where
  name := "initialize"
  params := ["n", "d"]
  body := (.seq (.ite (.binop .lt (.var "d") (.int 0)) (.seq (.assign "n" (.neg (.var "n"))) (.assign "d" (.neg (.var "d")))) .nil) (.seq (.assign "g" (.call "gcd" [(.call "abs" [(.var "n")]), (.var "d")])) (.seq (.ivarSet "@num" (.binop .div (.var "n") (.var "g"))) (.ivarSet "@den" (.binop .div (.var "d") (.var "g"))))))

/-- `class Fraction` の `def add(other)` -/
def Fraction.«add» : MethodDef where
  name := "add"
  params := ["other"]
  body := (.new "Fraction" [(.binop .add (.binop .mul (.send .self "num" []) (.send (.var "other") "den" [])) (.binop .mul (.send (.var "other") "num" []) (.send .self "den" []))), (.binop .mul (.send .self "den" []) (.send (.var "other") "den" []))])

/-- `class Fraction` の `def mul(other)` -/
def Fraction.«mul» : MethodDef where
  name := "mul"
  params := ["other"]
  body := (.new "Fraction" [(.binop .mul (.send .self "num" []) (.send (.var "other") "num" [])), (.binop .mul (.send .self "den" []) (.send (.var "other") "den" []))])

/-- `class Fraction` の `def show()` -/
def Fraction.«show» : MethodDef where
  name := "show"
  params := []
  body := (.interp [(.send .self "num" []), (.str "/"), (.send .self "den" [])])

/-- `class Fraction` -/
def «Fraction» : ClassDef where
  name := "Fraction"
  members := [.reader "num", .reader "den", .defn Fraction.«initialize», .defn Fraction.«add», .defn Fraction.«mul», .defn Fraction.«show»]

/-- `def harmonic(n)` -/
def «harmonic» : MethodDef where
  name := "harmonic"
  params := ["n"]
  body := (.seq (.assign "s" (.new "Fraction" [(.int 0), (.int 1)])) (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .le (.var "i") (.var "n")) (.seq (.assign "s" (.send (.var "s") "add" [(.new "Fraction" [(.int 1), (.var "i")])])) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "s"))))

/-- `tests/programs/fraction.rb` のプログラム全体。 -/
def program : Program := [
  .defn «gcd»,
  .defn «abs»,
  .classDef «Fraction»,
  .defn «harmonic»,
  .expr (.puts [(.send (.new "Fraction" [(.int 6), (.int (-4))]) "show" [])]),
  .expr (.puts [(.send (.send (.new "Fraction" [(.int 1), (.int 2)]) "add" [(.new "Fraction" [(.int 1), (.int 3)])]) "show" [])]),
  .expr (.puts [(.send (.send (.new "Fraction" [(.int 2), (.int 3)]) "mul" [(.new "Fraction" [(.int 9), (.int 4)])]) "show" [])]),
  .expr (.puts [(.send (.new "Fraction" [(.int 0), (.int (-5))]) "show" [])]),
  .expr (.puts [(.send (.call "harmonic" [(.int 10)]) "show" [])])]

end SpinelSem.FromRuby.Frac

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Frac.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def gcd(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «gcd» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "b") (← lit 0)).truthy then
    var "a"
  else
    call "gcd" [← var "b", ← binop .mod (← var "a") (← var "b")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gcd_eq» (call : Callee) : denote call Frac.«gcd».body = «gcd» call := by
  simp only [Frac.«gcd», «gcd», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def abs(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «abs» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "x") (← lit 0)).truthy then
    neg (← var "x")
  else
    var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «abs_eq» (call : Callee) : denote call Frac.«abs».body = «abs» call := by
  simp only [Frac.«abs», «abs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Fraction` の `def initialize(n, d)` を翻訳した Lean のコード。 -/
def Fraction.«initialize» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "d") (← lit 0)).truthy then (do
      let _ ← assign "n" (← neg (← var "n"))
      assign "d" (← neg (← var "d"))
    ) else (do
      pure .nil
    )
  let _ ← assign "g" (← call "gcd" [← call "abs" [← var "n"], ← var "d"])
  let _ ← ivarSet "@num" (← binop .div (← var "n") (← var "g"))
  ivarSet "@den" (← binop .div (← var "d") (← var "g"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fraction.«initialize_eq» (call : Callee) : denote call Frac.Fraction.«initialize».body = Fraction.«initialize» call := by
  simp only [Frac.Fraction.«initialize», Fraction.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Fraction` の `def add(other)` を翻訳した Lean のコード。 -/
def Fraction.«add» (call : Callee) : RubyM Value := do
  newObj call "Fraction" [← binop .add (← binop .mul (← dispatch call (← selfVal) "num" []) (← dispatch call (← var "other") "den" [])) (← binop .mul (← dispatch call (← var "other") "num" []) (← dispatch call (← selfVal) "den" [])), ← binop .mul (← dispatch call (← selfVal) "den" []) (← dispatch call (← var "other") "den" [])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fraction.«add_eq» (call : Callee) : denote call Frac.Fraction.«add».body = Fraction.«add» call := by
  simp only [Frac.Fraction.«add», Fraction.«add», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Fraction` の `def mul(other)` を翻訳した Lean のコード。 -/
def Fraction.«mul» (call : Callee) : RubyM Value := do
  newObj call "Fraction" [← binop .mul (← dispatch call (← selfVal) "num" []) (← dispatch call (← var "other") "num" []), ← binop .mul (← dispatch call (← selfVal) "den" []) (← dispatch call (← var "other") "den" [])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fraction.«mul_eq» (call : Callee) : denote call Frac.Fraction.«mul».body = Fraction.«mul» call := by
  simp only [Frac.Fraction.«mul», Fraction.«mul», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Fraction` の `def show()` を翻訳した Lean のコード。 -/
def Fraction.«show» (call : Callee) : RubyM Value := do
  interp [← dispatch call (← selfVal) "num" [], ← strLit "/", ← dispatch call (← selfVal) "den" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fraction.«show_eq» (call : Callee) : denote call Frac.Fraction.«show».body = Fraction.«show» call := by
  simp only [Frac.Fraction.«show», Fraction.«show», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def harmonic(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «harmonic» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← newObj call "Fraction" [← lit 0, ← lit 1])
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do binop .le (← var "i") (← var "n")) (do
    let _ ← assign "s" (← dispatch call (← var "s") "add" [← newObj call "Fraction" [← lit 1, ← var "i"]])
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «harmonic_eq» (call : Callee) : denote call Frac.«harmonic».body = «harmonic» call := by
  simp only [Frac.«harmonic», «harmonic», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Frac.Code
