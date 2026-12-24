-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fee_total.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FeeTotal

open SpinelSem

/-- `def __sr_num_own?(a)` -/
def «__sr_num_own?» : MethodDef where
  name := "__sr_num_own?"
  params := ["a"]
  body := (.andOp (.notOp (.orOp (.orOp (.orOp (.isA (.var "a") "Integer") (.isA (.var "a") "Float")) (.isA (.var "a") "Rational")) (.isA (.var "a") "Complex"))) (.send (.var "a") "respond_to?" [(.sym "__sr_coerce")]))

/-- `def __sr_num_pair(a, r)` -/
def «__sr_num_pair» : MethodDef where
  name := "__sr_num_pair"
  params := ["a", "r"]
  body := (.seq (.assign "p" (.send (.var "a") "__sr_coerce" [(.var "r")])) (.ite (.andOp (.isA (.var "p") "Array") (.opCall .eq (.send (.var "p") "size" []) (.int 2))) (.var "p") (.raiseC "TypeError" (.str "coerce must return [x, y]"))))

/-- `def __sr_num_plus(r, a)` -/
def «__sr_num_plus» : MethodDef where
  name := "__sr_num_plus"
  params := ["r", "a"]
  body := (.seq (.ite (.andOp (.orOp (.orOp (.orOp (.isA (.var "r") "Integer") (.isA (.var "r") "Float")) (.isA (.var "r") "Rational")) (.isA (.var "r") "Complex")) (.call "__sr_num_own?" [(.var "a")])) .nil (.ret (.call "__sr_plus" [(.var "r"), (.var "a")]))) (.seq (.assign "p" (.call "__sr_num_pair" [(.var "a"), (.var "r")])) (.call "__sr_num_plus" [(.send (.var "p") "[]" [(.int 0)]), (.send (.var "p") "[]" [(.int 1)])])))

/-- `class Sen` の `def initialize(count)` -/
def Sen.«initialize» : MethodDef where
  name := "initialize"
  params := ["count"]
  body := (.ivarSet "@count" (.var "count"))

/-- `class Sen` の `def __sr_coerce(yen)` -/
def Sen.«__sr_coerce» : MethodDef where
  name := "__sr_coerce"
  params := ["yen"]
  body := (.arr [(.new "Sen" [(.opCall .mul (.var "yen") (.int 100))]), .self])

/-- `class Sen` の `def __sr_op_plus(other)` -/
def Sen.«__sr_op_plus» : MethodDef where
  name := "__sr_op_plus"
  params := ["other"]
  body := (.new "Sen" [(.call "__sr_plus" [(.ivar "@count"), (.send (.var "other") "count" [])])])

/-- `class Sen` -/
def «Sen» : ClassDef where
  name := "Sen"
  members := [.reader "count", .defn Sen.«initialize», .defn Sen.«__sr_coerce», .defn Sen.«__sr_op_plus»]

/-- `def __sr_plus(r, a)` -/
def «__sr_plus» : MethodDef where
  name := "__sr_plus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Sen") (.send (.var "r") "__sr_op_plus" [(.var "a")]) (.opCall .add (.var "r") (.var "a")))

/-- `def total(price, fee)` -/
def «total» : MethodDef where
  name := "total"
  params := ["price", "fee"]
  body := (.call "__sr_num_plus" [(.var "price"), (.var "fee")])

/-- `tests/programs/fee_total.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_num_own?»,
  .defn «__sr_num_pair»,
  .defn «__sr_num_plus»,
  .classDef «Sen»,
  .defn «__sr_plus»,
  .defn «total»,
  .expr (.pOut [(.send (.call "total" [(.int 3), (.new "Sen" [(.int 50)])]) "count" [])]),
  .expr (.pOut [(.send (.call "total" [(.new "Sen" [(.int 20)]), (.new "Sen" [(.int 50)])]) "count" [])]),
  .expr (.pOut [(.call "total" [(.int 3), (.int 4)])])]

end SpinelSem.FromRuby.FeeTotal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FeeTotal.Code

open SpinelSem

/-- `def __sr_num_own?(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «__sr_num_own?» (call : Callee) : RubyM Value := do
  andM (do notM (← orM (do orM (do orM (do isAM "Integer" (← var "a")) (do isAM "Float" (← var "a"))) (do isAM "Rational" (← var "a"))) (do isAM "Complex" (← var "a")))) (do dispatch call (← var "a") "respond_to?" [← symLit "__sr_coerce"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_num_own?_eq» (call : Callee) : denote call FeeTotal.«__sr_num_own?».body = «__sr_num_own?» call := by
  simp only [FeeTotal.«__sr_num_own?», «__sr_num_own?», denote_unfold] <;> rfl

/-- `def __sr_num_pair(a, r)` を翻訳した Lean のコード（引数はローカル変数 `a`, `r`）。 -/
def «__sr_num_pair» (call : Callee) : RubyM Value := do
  let _ ← assign "p" (← dispatch call (← var "a") "__sr_coerce" [← var "r"])
  if (← andM (do isAM "Array" (← var "p")) (do binopM call .eq (← dispatch call (← var "p") "size" []) (← lit 2))).truthy then
    var "p"
  else
    raiseCM "TypeError" (← strLit "coerce must return [x, y]")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_num_pair_eq» (call : Callee) : denote call FeeTotal.«__sr_num_pair».body = «__sr_num_pair» call := by
  simp only [FeeTotal.«__sr_num_pair», «__sr_num_pair», denote_unfold] <;> rfl

/-- `def __sr_num_plus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_num_plus» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do orM (do orM (do orM (do isAM "Integer" (← var "r")) (do isAM "Float" (← var "r"))) (do isAM "Rational" (← var "r"))) (do isAM "Complex" (← var "r"))) (do call "__sr_num_own?" [← var "a"])).truthy then (do
      pure .nil
    ) else (do
      returnM (← call "__sr_plus" [← var "r", ← var "a"])
    )
  let _ ← assign "p" (← call "__sr_num_pair" [← var "a", ← var "r"])
  call "__sr_num_plus" [← dispatch call (← var "p") "[]" [← lit 0], ← dispatch call (← var "p") "[]" [← lit 1]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_num_plus_eq» (call : Callee) : denote call FeeTotal.«__sr_num_plus».body = «__sr_num_plus» call := by
  simp only [FeeTotal.«__sr_num_plus», «__sr_num_plus», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Sen` の `def initialize(count)` を翻訳した Lean のコード。 -/
def Sen.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@count" (← var "count")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Sen.«initialize_eq» (call : Callee) : denote call FeeTotal.Sen.«initialize».body = Sen.«initialize» call := by
  simp only [FeeTotal.Sen.«initialize», Sen.«initialize», denote_unfold] <;> rfl

/-- `class Sen` の `def __sr_coerce(yen)` を翻訳した Lean のコード。 -/
def Sen.«__sr_coerce» (call : Callee) : RubyM Value := do
  arrLit [← newObj call "Sen" [← binopM call .mul (← var "yen") (← lit 100)], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Sen.«__sr_coerce_eq» (call : Callee) : denote call FeeTotal.Sen.«__sr_coerce».body = Sen.«__sr_coerce» call := by
  simp only [FeeTotal.Sen.«__sr_coerce», Sen.«__sr_coerce», denote_unfold] <;> rfl

/-- `class Sen` の `def __sr_op_plus(other)` を翻訳した Lean のコード。 -/
def Sen.«__sr_op_plus» (call : Callee) : RubyM Value := do
  newObj call "Sen" [← call "__sr_plus" [← ivar "@count", ← dispatch call (← var "other") "count" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Sen.«__sr_op_plus_eq» (call : Callee) : denote call FeeTotal.Sen.«__sr_op_plus».body = Sen.«__sr_op_plus» call := by
  simp only [FeeTotal.Sen.«__sr_op_plus», Sen.«__sr_op_plus», denote_unfold] <;> rfl

/-- `def __sr_plus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_plus» (call : Callee) : RubyM Value := do
  if (← isAM "Sen" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_plus" [← var "a"]
  else
    binopM call .add (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_plus_eq» (call : Callee) : denote call FeeTotal.«__sr_plus».body = «__sr_plus» call := by
  simp only [FeeTotal.«__sr_plus», «__sr_plus», denote_unfold] <;> rfl

/-- `def total(price, fee)` を翻訳した Lean のコード（引数はローカル変数 `price`, `fee`）。 -/
def «total» (call : Callee) : RubyM Value := do
  call "__sr_num_plus" [← var "price", ← var "fee"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call FeeTotal.«total».body = «total» call := by
  simp only [FeeTotal.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FeeTotal.Code
