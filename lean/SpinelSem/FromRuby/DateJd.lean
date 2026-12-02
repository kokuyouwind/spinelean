-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/date_jd.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DateJd

open SpinelSem

/-- `def gregorian_leap?(y)` -/
def «gregorian_leap?» : MethodDef where
  name := "gregorian_leap?"
  params := ["y"]
  body := (.orOp (.andOp (.binop .eq (.binop .mod (.var "y") (.int 4)) (.int 0)) (.binop .ne (.binop .mod (.var "y") (.int 100)) (.int 0))) (.binop .eq (.binop .mod (.var "y") (.int 400)) (.int 0)))

/-- `def days_in_month(y, m)` -/
def «days_in_month» : MethodDef where
  name := "days_in_month"
  params := ["y", "m"]
  body := (.ite (.andOp (.binop .eq (.var "m") (.int 2)) (.call "gregorian_leap?" [(.var "y")])) (.int 29) (.caseWhen (.var "m") [[(.int 2)], [(.int 4), (.int 6), (.int 9), (.int 11)]] [(.int 28), (.int 30), (.int 31)]))

/-- `def valid_civil?(y, m, d)` -/
def «valid_civil?» : MethodDef where
  name := "valid_civil?"
  params := ["y", "m", "d"]
  body := (.andOp (.andOp (.andOp (.binop .ge (.var "m") (.int 1)) (.binop .le (.var "m") (.int 12))) (.binop .ge (.var "d") (.int 1))) (.binop .le (.var "d") (.call "days_in_month" [(.var "y"), (.var "m")])))

/-- `def gregorian_to_jd(y, m, d)` -/
def «gregorian_to_jd» : MethodDef where
  name := "gregorian_to_jd"
  params := ["y", "m", "d"]
  body := (.seq (.ite (.binop .le (.var "m") (.int 2)) (.seq (.assign "y" (.binop .sub (.var "y") (.int 1))) (.assign "m" (.binop .add (.var "m") (.int 12)))) .nil) (.seq (.assign "a" (.binop .div (.var "y") (.int 100))) (.seq (.assign "b" (.binop .add (.binop .sub (.int 2) (.var "a")) (.binop .div (.var "a") (.int 4)))) (.binop .sub (.binop .add (.binop .add (.binop .add (.binop .div (.binop .mul (.int 1461) (.binop .add (.var "y") (.int 4716))) (.int 4)) (.binop .div (.binop .mul (.int 306001) (.binop .add (.var "m") (.int 1))) (.int 10000))) (.var "d")) (.var "b")) (.int 1524)))))

/-- `def jd_to_gregorian(jd)` -/
def «jd_to_gregorian» : MethodDef where
  name := "jd_to_gregorian"
  params := ["jd"]
  body := (.seq (.assign "a" (.binop .add (.var "jd") (.int 32044))) (.seq (.assign "b" (.binop .div (.binop .add (.binop .mul (.int 4) (.var "a")) (.int 3)) (.int 146097))) (.seq (.assign "c" (.binop .sub (.var "a") (.binop .div (.binop .mul (.int 146097) (.var "b")) (.int 4)))) (.seq (.assign "d" (.binop .div (.binop .add (.binop .mul (.int 4) (.var "c")) (.int 3)) (.int 1461))) (.seq (.assign "e" (.binop .sub (.var "c") (.binop .div (.binop .mul (.int 1461) (.var "d")) (.int 4)))) (.seq (.assign "m" (.binop .div (.binop .add (.binop .mul (.int 5) (.var "e")) (.int 2)) (.int 153))) (.seq (.assign "day" (.binop .add (.binop .sub (.var "e") (.binop .div (.binop .add (.binop .mul (.int 153) (.var "m")) (.int 2)) (.int 5))) (.int 1))) (.seq (.assign "mon" (.binop .sub (.binop .add (.var "m") (.int 3)) (.binop .mul (.int 12) (.binop .div (.var "m") (.int 10))))) (.seq (.assign "year" (.binop .add (.binop .sub (.binop .add (.binop .mul (.int 100) (.var "b")) (.var "d")) (.int 4800)) (.binop .div (.var "m") (.int 10)))) (.arr [(.var "year"), (.var "mon"), (.var "day")]))))))))))

/-- `def jd_roundtrip(jd)` -/
def «jd_roundtrip» : MethodDef where
  name := "jd_roundtrip"
  params := ["jd"]
  body := (.seq (.assign "ymd" (.call "jd_to_gregorian" [(.var "jd")])) (.call "gregorian_to_jd" [(.send (.var "ymd") "[]" [(.int 0)]), (.send (.var "ymd") "[]" [(.int 1)]), (.send (.var "ymd") "[]" [(.int 2)])]))

/-- `def civil_roundtrip(y, m, d)` -/
def «civil_roundtrip» : MethodDef where
  name := "civil_roundtrip"
  params := ["y", "m", "d"]
  body := (.call "jd_to_gregorian" [(.call "gregorian_to_jd" [(.var "y"), (.var "m"), (.var "d")])])

/-- `tests/programs/date_jd.rb` のプログラム全体。 -/
def program : Program := [
  .defn «gregorian_leap?»,
  .defn «days_in_month»,
  .defn «valid_civil?»,
  .defn «gregorian_to_jd»,
  .defn «jd_to_gregorian»,
  .defn «jd_roundtrip»,
  .defn «civil_roundtrip»,
  .expr (.puts [(.call "gregorian_to_jd" [(.int 2027), (.int 4), (.int 14)])]),
  .expr (.pOut [(.call "jd_to_gregorian" [(.int 2461510)])]),
  .expr (.pOut [(.call "jd_to_gregorian" [(.int 2299161)])]),
  .expr (.pOut [(.call "jd_to_gregorian" [(.int 0)])]),
  .expr (.pOut [(.call "jd_to_gregorian" [(.int (-1000000))])]),
  .expr (.puts [(.call "valid_civil?" [(.int 2000), (.int 2), (.int 29)])]),
  .expr (.puts [(.call "valid_civil?" [(.int 1900), (.int 2), (.int 29)])]),
  .expr (.puts [(.call "valid_civil?" [(.int 2027), (.int 4), (.int 31)])]),
  .expr (.puts [(.call "jd_roundtrip" [(.int (-123456789))])]),
  .expr (.pOut [(.call "civil_roundtrip" [(.int (-4713)), (.int 11), (.int 24)])]),
  .expr (.pOut [(.call "civil_roundtrip" [(.int 2024), (.int 2), (.int 29)])])]

end SpinelSem.FromRuby.DateJd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DateJd.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def gregorian_leap?(y)` を翻訳した Lean のコード（引数はローカル変数 `y`）。 -/
def «gregorian_leap?» (call : Callee) : RubyM Value := do
  orM (do andM (do binop .eq (← binop .mod (← var "y") (← lit 4)) (← lit 0)) (do binop .ne (← binop .mod (← var "y") (← lit 100)) (← lit 0))) (do binop .eq (← binop .mod (← var "y") (← lit 400)) (← lit 0))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gregorian_leap?_eq» (call : Callee) : denote call DateJd.«gregorian_leap?».body = «gregorian_leap?» call := by
  simp only [DateJd.«gregorian_leap?», «gregorian_leap?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def days_in_month(y, m)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`）。 -/
def «days_in_month» (call : Callee) : RubyM Value := do
  if (← andM (do binop .eq (← var "m") (← lit 2)) (do call "gregorian_leap?" [← var "y"])).truthy then
    lit 29
  else
    caseM (← var "m") [[(.int 2)], [(.int 4), (.int 6), (.int 9), (.int 11)]] [
      (do
        lit 28
      ),
      (do
        lit 30
      ),
      (do
        lit 31
      )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «days_in_month_eq» (call : Callee) : denote call DateJd.«days_in_month».body = «days_in_month» call := by
  simp only [DateJd.«days_in_month», «days_in_month», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def valid_civil?(y, m, d)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`, `d`）。 -/
def «valid_civil?» (call : Callee) : RubyM Value := do
  andM (do andM (do andM (do binop .ge (← var "m") (← lit 1)) (do binop .le (← var "m") (← lit 12))) (do binop .ge (← var "d") (← lit 1))) (do binop .le (← var "d") (← call "days_in_month" [← var "y", ← var "m"]))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «valid_civil?_eq» (call : Callee) : denote call DateJd.«valid_civil?».body = «valid_civil?» call := by
  simp only [DateJd.«valid_civil?», «valid_civil?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def gregorian_to_jd(y, m, d)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`, `d`）。 -/
def «gregorian_to_jd» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .le (← var "m") (← lit 2)).truthy then (do
      let _ ← assign "y" (← binop .sub (← var "y") (← lit 1))
      assign "m" (← binop .add (← var "m") (← lit 12))
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← binop .div (← var "y") (← lit 100))
  let _ ← assign "b" (← binop .add (← binop .sub (← lit 2) (← var "a")) (← binop .div (← var "a") (← lit 4)))
  binop .sub (← binop .add (← binop .add (← binop .add (← binop .div (← binop .mul (← lit 1461) (← binop .add (← var "y") (← lit 4716))) (← lit 4)) (← binop .div (← binop .mul (← lit 306001) (← binop .add (← var "m") (← lit 1))) (← lit 10000))) (← var "d")) (← var "b")) (← lit 1524)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gregorian_to_jd_eq» (call : Callee) : denote call DateJd.«gregorian_to_jd».body = «gregorian_to_jd» call := by
  simp only [DateJd.«gregorian_to_jd», «gregorian_to_jd», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def jd_to_gregorian(jd)` を翻訳した Lean のコード（引数はローカル変数 `jd`）。 -/
def «jd_to_gregorian» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← binop .add (← var "jd") (← lit 32044))
  let _ ← assign "b" (← binop .div (← binop .add (← binop .mul (← lit 4) (← var "a")) (← lit 3)) (← lit 146097))
  let _ ← assign "c" (← binop .sub (← var "a") (← binop .div (← binop .mul (← lit 146097) (← var "b")) (← lit 4)))
  let _ ← assign "d" (← binop .div (← binop .add (← binop .mul (← lit 4) (← var "c")) (← lit 3)) (← lit 1461))
  let _ ← assign "e" (← binop .sub (← var "c") (← binop .div (← binop .mul (← lit 1461) (← var "d")) (← lit 4)))
  let _ ← assign "m" (← binop .div (← binop .add (← binop .mul (← lit 5) (← var "e")) (← lit 2)) (← lit 153))
  let _ ← assign "day" (← binop .add (← binop .sub (← var "e") (← binop .div (← binop .add (← binop .mul (← lit 153) (← var "m")) (← lit 2)) (← lit 5))) (← lit 1))
  let _ ← assign "mon" (← binop .sub (← binop .add (← var "m") (← lit 3)) (← binop .mul (← lit 12) (← binop .div (← var "m") (← lit 10))))
  let _ ← assign "year" (← binop .add (← binop .sub (← binop .add (← binop .mul (← lit 100) (← var "b")) (← var "d")) (← lit 4800)) (← binop .div (← var "m") (← lit 10)))
  arrLit [← var "year", ← var "mon", ← var "day"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «jd_to_gregorian_eq» (call : Callee) : denote call DateJd.«jd_to_gregorian».body = «jd_to_gregorian» call := by
  simp only [DateJd.«jd_to_gregorian», «jd_to_gregorian», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def jd_roundtrip(jd)` を翻訳した Lean のコード（引数はローカル変数 `jd`）。 -/
def «jd_roundtrip» (call : Callee) : RubyM Value := do
  let _ ← assign "ymd" (← call "jd_to_gregorian" [← var "jd"])
  call "gregorian_to_jd" [← dispatch call (← var "ymd") "[]" [← lit 0], ← dispatch call (← var "ymd") "[]" [← lit 1], ← dispatch call (← var "ymd") "[]" [← lit 2]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «jd_roundtrip_eq» (call : Callee) : denote call DateJd.«jd_roundtrip».body = «jd_roundtrip» call := by
  simp only [DateJd.«jd_roundtrip», «jd_roundtrip», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def civil_roundtrip(y, m, d)` を翻訳した Lean のコード（引数はローカル変数 `y`, `m`, `d`）。 -/
def «civil_roundtrip» (call : Callee) : RubyM Value := do
  call "jd_to_gregorian" [← call "gregorian_to_jd" [← var "y", ← var "m", ← var "d"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «civil_roundtrip_eq» (call : Callee) : denote call DateJd.«civil_roundtrip».body = «civil_roundtrip» call := by
  simp only [DateJd.«civil_roundtrip», «civil_roundtrip», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.DateJd.Code
