-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_base.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntBase

open SpinelSem

/-- `def digit_char(d)` -/
def «digit_char» : MethodDef where
  name := "digit_char"
  params := ["d"]
  body := (.send (.str "0123456789abcdefghijklmnopqrstuvwxyz") "[]" [(.var "d")])

/-- `def digit_value(c)` -/
def «digit_value» : MethodDef where
  name := "digit_value"
  params := ["c"]
  body := (.seq (.assign "o" (.send (.var "c") "ord" [])) (.ite (.andOp (.binop .ge (.var "o") (.int 48)) (.binop .le (.var "o") (.int 57))) (.binop .sub (.var "o") (.int 48)) (.ite (.andOp (.binop .ge (.var "o") (.int 97)) (.binop .le (.var "o") (.int 122))) (.binop .sub (.var "o") (.int 87)) (.ite (.andOp (.binop .ge (.var "o") (.int 65)) (.binop .le (.var "o") (.int 90))) (.binop .sub (.var "o") (.int 55)) (.int 36)))))

/-- `def nat_to_s(n, base)` -/
def «nat_to_s» : MethodDef where
  name := "nat_to_s"
  params := ["n", "base"]
  body := (.ite (.binop .lt (.var "n") (.var "base")) (.call "digit_char" [(.var "n")]) (.binop .add (.call "nat_to_s" [(.binop .div (.var "n") (.var "base")), (.var "base")]) (.call "digit_char" [(.binop .mod (.var "n") (.var "base"))])))

/-- `def int_to_s(n, base)` -/
def «int_to_s» : MethodDef where
  name := "int_to_s"
  params := ["n", "base"]
  body := (.ite (.binop .lt (.var "n") (.int 0)) (.binop .add (.str "-") (.call "nat_to_s" [(.neg (.var "n")), (.var "base")])) (.call "nat_to_s" [(.var "n"), (.var "base")]))

/-- `def space?(c)` -/
def «space?» : MethodDef where
  name := "space?"
  params := ["c"]
  body := (.orOp (.orOp (.orOp (.orOp (.orOp (.binop .eq (.var "c") (.str " ")) (.binop .eq (.var "c") (.str "\t"))) (.binop .eq (.var "c") (.str "\n"))) (.binop .eq (.var "c") (.str "\x0b"))) (.binop .eq (.var "c") (.str "\x0c"))) (.binop .eq (.var "c") (.str "\x0d")))

/-- `def skip_spaces(s, i)` -/
def «skip_spaces» : MethodDef where
  name := "skip_spaces"
  params := ["s", "i"]
  body := (.seq (.whileLoop (.andOp (.binop .lt (.var "i") (.send (.var "s") "length" [])) (.call "space?" [(.send (.var "s") "[]" [(.var "i")])])) (.assign "i" (.binop .add (.var "i") (.int 1)))) (.var "i"))

/-- `def read_digits(s, i, base)` -/
def «read_digits» : MethodDef where
  name := "read_digits"
  params := ["s", "i", "base"]
  body := (.seq (.assign "v" (.int 0)) (.seq (.ite (.andOp (.binop .lt (.var "i") (.send (.var "s") "length" [])) (.binop .lt (.call "digit_value" [(.send (.var "s") "[]" [(.var "i")])]) (.var "base"))) (.whileLoop (.binop .lt (.var "i") (.send (.var "s") "length" [])) (.seq (.assign "d" (.call "digit_value" [(.send (.var "s") "[]" [(.var "i")])])) (.ite (.binop .lt (.var "d") (.var "base")) (.seq (.assign "v" (.binop .add (.binop .mul (.var "v") (.var "base")) (.var "d"))) (.assign "i" (.binop .add (.var "i") (.int 1)))) (.ite (.andOp (.andOp (.binop .eq (.send (.var "s") "[]" [(.var "i")]) (.str "_")) (.binop .lt (.binop .add (.var "i") (.int 1)) (.send (.var "s") "length" []))) (.binop .lt (.call "digit_value" [(.send (.var "s") "[]" [(.binop .add (.var "i") (.int 1))])]) (.var "base"))) (.assign "i" (.binop .add (.var "i") (.int 1))) (.brk .nil))))) .nil) (.var "v")))

/-- `def str_to_i(s, base)` -/
def «str_to_i» : MethodDef where
  name := "str_to_i"
  params := ["s", "base"]
  body := (.seq (.assign "i" (.call "skip_spaces" [(.var "s"), (.int 0)])) (.seq (.assign "neg" (.bool false)) (.seq (.ite (.andOp (.binop .lt (.var "i") (.send (.var "s") "length" [])) (.orOp (.binop .eq (.send (.var "s") "[]" [(.var "i")]) (.str "-")) (.binop .eq (.send (.var "s") "[]" [(.var "i")]) (.str "+")))) (.seq (.assign "neg" (.binop .eq (.send (.var "s") "[]" [(.var "i")]) (.str "-"))) (.assign "i" (.binop .add (.var "i") (.int 1)))) .nil) (.seq (.assign "v" (.call "read_digits" [(.var "s"), (.var "i"), (.var "base")])) (.ite (.var "neg") (.neg (.var "v")) (.var "v"))))))

/-- `def roundtrip(n, base)` -/
def «roundtrip» : MethodDef where
  name := "roundtrip"
  params := ["n", "base"]
  body := (.call "str_to_i" [(.call "int_to_s" [(.var "n"), (.var "base")]), (.var "base")])

/-- `tests/programs/int_base.rb` のプログラム全体。 -/
def program : Program := [
  .defn «digit_char»,
  .defn «digit_value»,
  .defn «nat_to_s»,
  .defn «int_to_s»,
  .defn «space?»,
  .defn «skip_spaces»,
  .defn «read_digits»,
  .defn «str_to_i»,
  .defn «roundtrip»,
  .expr (.puts [(.call "int_to_s" [(.int 255), (.int 16)])]),
  .expr (.puts [(.call "int_to_s" [(.int (-10)), (.int 2)])]),
  .expr (.puts [(.call "int_to_s" [(.int 0), (.int 7)])]),
  .expr (.puts [(.call "int_to_s" [(.int 9223372036854775807), (.int 36)])]),
  .expr (.puts [(.call "str_to_i" [(.str "ff"), (.int 16)])]),
  .expr (.puts [(.call "str_to_i" [(.str "  -1_010z"), (.int 2)])]),
  .expr (.puts [(.call "str_to_i" [(.str "Zz"), (.int 36)])]),
  .expr (.puts [(.call "str_to_i" [(.str "1__2"), (.int 10)])]),
  .expr (.puts [(.call "str_to_i" [(.str "+_1"), (.int 10)])]),
  .expr (.puts [(.call "roundtrip" [(.int (-9223372036854775807)), (.int 2)])]),
  .expr (.puts [(.call "roundtrip" [(.int 123456789), (.int 36)])])]

end SpinelSem.FromRuby.IntBase

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntBase.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def digit_char(d)` を翻訳した Lean のコード（引数はローカル変数 `d`）。 -/
def «digit_char» (call : Callee) : RubyM Value := do
  dispatch call (← strLit "0123456789abcdefghijklmnopqrstuvwxyz") "[]" [← var "d"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «digit_char_eq» (call : Callee) : denote call IntBase.«digit_char».body = «digit_char» call := by
  simp only [IntBase.«digit_char», «digit_char», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def digit_value(c)` を翻訳した Lean のコード（引数はローカル変数 `c`）。 -/
def «digit_value» (call : Callee) : RubyM Value := do
  let _ ← assign "o" (← dispatch call (← var "c") "ord" [])
  if (← andM (do binop .ge (← var "o") (← lit 48)) (do binop .le (← var "o") (← lit 57))).truthy then
    binop .sub (← var "o") (← lit 48)
  else
    if (← andM (do binop .ge (← var "o") (← lit 97)) (do binop .le (← var "o") (← lit 122))).truthy then
      binop .sub (← var "o") (← lit 87)
    else
      if (← andM (do binop .ge (← var "o") (← lit 65)) (do binop .le (← var "o") (← lit 90))).truthy then
        binop .sub (← var "o") (← lit 55)
      else
        lit 36

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «digit_value_eq» (call : Callee) : denote call IntBase.«digit_value».body = «digit_value» call := by
  simp only [IntBase.«digit_value», «digit_value», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def nat_to_s(n, base)` を翻訳した Lean のコード（引数はローカル変数 `n`, `base`）。 -/
def «nat_to_s» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← var "base")).truthy then
    call "digit_char" [← var "n"]
  else
    binop .add (← call "nat_to_s" [← binop .div (← var "n") (← var "base"), ← var "base"]) (← call "digit_char" [← binop .mod (← var "n") (← var "base")])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «nat_to_s_eq» (call : Callee) : denote call IntBase.«nat_to_s».body = «nat_to_s» call := by
  simp only [IntBase.«nat_to_s», «nat_to_s», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def int_to_s(n, base)` を翻訳した Lean のコード（引数はローカル変数 `n`, `base`）。 -/
def «int_to_s» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 0)).truthy then
    binop .add (← strLit "-") (← call "nat_to_s" [← neg (← var "n"), ← var "base"])
  else
    call "nat_to_s" [← var "n", ← var "base"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_to_s_eq» (call : Callee) : denote call IntBase.«int_to_s».body = «int_to_s» call := by
  simp only [IntBase.«int_to_s», «int_to_s», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def space?(c)` を翻訳した Lean のコード（引数はローカル変数 `c`）。 -/
def «space?» (call : Callee) : RubyM Value := do
  orM (do orM (do orM (do orM (do orM (do binop .eq (← var "c") (← strLit " ")) (do binop .eq (← var "c") (← strLit "\t"))) (do binop .eq (← var "c") (← strLit "\n"))) (do binop .eq (← var "c") (← strLit "\x0b"))) (do binop .eq (← var "c") (← strLit "\x0c"))) (do binop .eq (← var "c") (← strLit "\x0d"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «space?_eq» (call : Callee) : denote call IntBase.«space?».body = «space?» call := by
  simp only [IntBase.«space?», «space?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def skip_spaces(s, i)` を翻訳した Lean のコード（引数はローカル変数 `s`, `i`）。 -/
def «skip_spaces» (call : Callee) : RubyM Value := do
  let _ ← whileM (do andM (do binop .lt (← var "i") (← dispatch call (← var "s") "length" [])) (do call "space?" [← dispatch call (← var "s") "[]" [← var "i"]])) (do
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "i"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «skip_spaces_eq» (call : Callee) : denote call IntBase.«skip_spaces».body = «skip_spaces» call := by
  simp only [IntBase.«skip_spaces», «skip_spaces», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def read_digits(s, i, base)` を翻訳した Lean のコード（引数はローカル変数 `s`, `i`, `base`）。 -/
def «read_digits» (call : Callee) : RubyM Value := do
  let _ ← assign "v" (← lit 0)
  let _ ← if (← andM (do binop .lt (← var "i") (← dispatch call (← var "s") "length" [])) (do binop .lt (← call "digit_value" [← dispatch call (← var "s") "[]" [← var "i"]]) (← var "base"))).truthy then (do
      whileM (do binop .lt (← var "i") (← dispatch call (← var "s") "length" [])) (do
        let _ ← assign "d" (← call "digit_value" [← dispatch call (← var "s") "[]" [← var "i"]])
        if (← binop .lt (← var "d") (← var "base")).truthy then
          let _ ← assign "v" (← binop .add (← binop .mul (← var "v") (← var "base")) (← var "d"))
          assign "i" (← binop .add (← var "i") (← lit 1))
        else
          if (← andM (do andM (do binop .eq (← dispatch call (← var "s") "[]" [← var "i"]) (← strLit "_")) (do binop .lt (← binop .add (← var "i") (← lit 1)) (← dispatch call (← var "s") "length" []))) (do binop .lt (← call "digit_value" [← dispatch call (← var "s") "[]" [← binop .add (← var "i") (← lit 1)]]) (← var "base"))).truthy then
            assign "i" (← binop .add (← var "i") (← lit 1))
          else
            breakM .nil
      )
    ) else (do
      pure .nil
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «read_digits_eq» (call : Callee) : denote call IntBase.«read_digits».body = «read_digits» call := by
  simp only [IntBase.«read_digits», «read_digits», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def str_to_i(s, base)` を翻訳した Lean のコード（引数はローカル変数 `s`, `base`）。 -/
def «str_to_i» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← call "skip_spaces" [← var "s", ← lit 0])
  let _ ← assign "neg" (.bool false)
  let _ ← if (← andM (do binop .lt (← var "i") (← dispatch call (← var "s") "length" [])) (do orM (do binop .eq (← dispatch call (← var "s") "[]" [← var "i"]) (← strLit "-")) (do binop .eq (← dispatch call (← var "s") "[]" [← var "i"]) (← strLit "+")))).truthy then (do
      let _ ← assign "neg" (← binop .eq (← dispatch call (← var "s") "[]" [← var "i"]) (← strLit "-"))
      assign "i" (← binop .add (← var "i") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← assign "v" (← call "read_digits" [← var "s", ← var "i", ← var "base"])
  if (← var "neg").truthy then
    neg (← var "v")
  else
    var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «str_to_i_eq» (call : Callee) : denote call IntBase.«str_to_i».body = «str_to_i» call := by
  simp only [IntBase.«str_to_i», «str_to_i», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def roundtrip(n, base)` を翻訳した Lean のコード（引数はローカル変数 `n`, `base`）。 -/
def «roundtrip» (call : Callee) : RubyM Value := do
  call "str_to_i" [← call "int_to_s" [← var "n", ← var "base"], ← var "base"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «roundtrip_eq» (call : Callee) : denote call IntBase.«roundtrip».body = «roundtrip» call := by
  simp only [IntBase.«roundtrip», «roundtrip», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.IntBase.Code
