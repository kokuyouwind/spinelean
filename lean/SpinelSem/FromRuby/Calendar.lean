-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/calendar.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Calendar

open SpinelSem

/-- `def leap?(y)` -/
def «leap?» : MethodDef where
  name := "leap?"
  params := ["y"]
  body := (.orOp (.andOp (.binop .eq (.binop .mod (.var "y") (.int 4)) (.int 0)) (.binop .ne (.binop .mod (.var "y") (.int 100)) (.int 0))) (.binop .eq (.binop .mod (.var "y") (.int 400)) (.int 0)))

/-- `def common_year?(y)` -/
def «common_year?» : MethodDef where
  name := "common_year?"
  params := ["y"]
  body := (.notOp (.call "leap?" [(.var "y")]))

/-- `def days_in_month(y, m)` -/
def «days_in_month» : MethodDef where
  name := "days_in_month"
  params := ["y", "m"]
  body := (.caseWhen (.var "m") [[(.int 1), (.int 3), (.int 5), (.int 7), (.int 8), (.int 10), (.int 12)], [(.int 4), (.int 6), (.int 9), (.int 11)], [(.int 2)]] [(.int 31), (.int 30), (.ite (.call "leap?" [(.var "y")]) (.int 29) (.int 28)), (.int 0)])

/-- `def day_of_year(y, m, d)` -/
def «day_of_year» : MethodDef where
  name := "day_of_year"
  params := ["y", "m", "d"]
  body := (.seq (.assign "n" (.var "d")) (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "m")) (.seq (.assign "n" (.binop .add (.var "n") (.call "days_in_month" [(.var "y"), (.var "i")]))) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "n"))))

/-- `def count_vowels(s)` -/
def «count_vowels» : MethodDef where
  name := "count_vowels"
  params := ["s"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "s") "length" [])) (.seq (.caseWhen (.send (.var "s") "[]" [(.var "i")]) [[(.str "a"), (.str "e"), (.str "i"), (.str "o"), (.str "u")]] [(.assign "n" (.binop .add (.var "n") (.int 1))), .nil]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "n"))))

/-- `tests/programs/calendar.rb` のプログラム全体。 -/
def program : Program := [
  .defn «leap?»,
  .defn «common_year?»,
  .defn «days_in_month»,
  .defn «day_of_year»,
  .defn «count_vowels»,
  .expr (.puts [(.call "leap?" [(.int 2024)])]),
  .expr (.puts [(.call "leap?" [(.int 1900)])]),
  .expr (.puts [(.call "leap?" [(.int 2000)])]),
  .expr (.puts [(.call "common_year?" [(.int 2027)])]),
  .expr (.puts [(.call "days_in_month" [(.int 2027), (.int 4)])]),
  .expr (.puts [(.call "days_in_month" [(.int 2028), (.int 2)])]),
  .expr (.puts [(.call "days_in_month" [(.int 2027), (.int 13)])]),
  .expr (.puts [(.call "day_of_year" [(.int 2027), (.int 4), (.int 14)])]),
  .expr (.puts [(.call "day_of_year" [(.int 2028), (.int 12), (.int 31)])]),
  .expr (.puts [(.call "count_vowels" [(.str "balasruby")])]),
  .expr (.puts [(.call "count_vowels" [(.str "rhythm")])])]

end SpinelSem.FromRuby.Calendar

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Calendar.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def leap?(y)` を翻訳した Lean のコード（引数はローカル変数 `y`）。 -/
def «leap?» (call : Callee) : RubyM Value := do
  orM (do andM (do binop .eq (← binop .mod (← var "y") (← lit 4)) (← lit 0)) (do binop .ne (← binop .mod (← var "y") (← lit 100)) (← lit 0))) (do binop .eq (← binop .mod (← var "y") (← lit 400)) (← lit 0))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «leap?_eq» (call : Callee) : denote call Calendar.«leap?».body = «leap?» call := by
  simp only [Calendar.«leap?», «leap?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def common_year?(y)` を翻訳した Lean のコード（引数はローカル変数 `y`）。 -/
def «common_year?» (call : Callee) : RubyM Value := do
  notM (← call "leap?" [← var "y"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «common_year?_eq» (call : Callee) : denote call Calendar.«common_year?».body = «common_year?» call := by
  simp only [Calendar.«common_year?», «common_year?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def days_in_month(y, m)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`）。 -/
def «days_in_month» (call : Callee) : RubyM Value := do
  caseM (← var "m") [[(.int 1), (.int 3), (.int 5), (.int 7), (.int 8), (.int 10), (.int 12)], [(.int 4), (.int 6), (.int 9), (.int 11)], [(.int 2)]] [
    (do
      lit 31
    ),
    (do
      lit 30
    ),
    (do
      if (← call "leap?" [← var "y"]).truthy then
        lit 29
      else
        lit 28
    ),
    (do
      lit 0
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «days_in_month_eq» (call : Callee) : denote call Calendar.«days_in_month».body = «days_in_month» call := by
  simp only [Calendar.«days_in_month», «days_in_month», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def day_of_year(y, m, d)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`, `d`）。 -/
def «day_of_year» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← var "d")
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do binop .lt (← var "i") (← var "m")) (do
    let _ ← assign "n" (← binop .add (← var "n") (← call "days_in_month" [← var "y", ← var "i"]))
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «day_of_year_eq» (call : Callee) : denote call Calendar.«day_of_year».body = «day_of_year» call := by
  simp only [Calendar.«day_of_year», «day_of_year», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_vowels(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «count_vowels» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "s") "length" [])) (do
    let _ ← caseM (← dispatch call (← var "s") "[]" [← var "i"]) [[(.str "a"), (.str "e"), (.str "i"), (.str "o"), (.str "u")]] [
      (do
        assign "n" (← binop .add (← var "n") (← lit 1))
      ),
      (do
        pure .nil
      )]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_vowels_eq» (call : Callee) : denote call Calendar.«count_vowels».body = «count_vowels» call := by
  simp only [Calendar.«count_vowels», «count_vowels», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Calendar.Code
