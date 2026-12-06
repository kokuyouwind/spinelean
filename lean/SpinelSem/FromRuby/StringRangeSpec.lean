-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_range_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringRangeSpec

open SpinelSem

/-- `def letters(a, b)` -/
def «letters» : MethodDef where
  name := "letters"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.str "")) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["ch"] ["ch"] (.assign "s" (.binop .add (.var "s") (.var "ch")))) (.var "s")))

/-- `def count_nums(a, b)` -/
def «count_nums» : MethodDef where
  name := "count_nums"
  params := ["a", "b"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["t"] ["t"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `tests/programs/string_range_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «letters»,
  .defn «count_nums»,
  .expr (.pOut [(.call "letters" [(.str "a"), (.str "e")])]),
  .expr (.pOut [(.call "letters" [(.str "e"), (.str "a")])]),
  .expr (.pOut [(.call "letters" [(.str "A"), (.str "F")])]),
  .expr (.pOut [(.call "letters" [(.str "x"), (.str "x")])]),
  .expr (.pOut [(.call "count_nums" [(.str "1"), (.str "100")])]),
  .expr (.pOut [(.call "count_nums" [(.str "08"), (.str "11")])]),
  .expr (.pOut [(.call "count_nums" [(.str "10"), (.str "9")])]),
  .expr (.pOut [(.call "count_nums" [(.str "007"), (.str "7")])])]

end SpinelSem.FromRuby.StringRangeSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringRangeSpec.Code

open SpinelSem

/-- `def letters(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «letters» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← strLit "")
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["ch"] ["ch"] (do
    assign "s" (← binop .add (← var "s") (← var "ch"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «letters_eq» (call : Callee) : denote call StringRangeSpec.«letters».body = «letters» call := by
  simp only [StringRangeSpec.«letters», «letters», denote_unfold] <;> rfl

/-- `def count_nums(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «count_nums» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["t"] ["t"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_nums_eq» (call : Callee) : denote call StringRangeSpec.«count_nums».body = «count_nums» call := by
  simp only [StringRangeSpec.«count_nums», «count_nums», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringRangeSpec.Code
