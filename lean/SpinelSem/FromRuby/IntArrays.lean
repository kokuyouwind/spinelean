-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_arrays.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntArrays

open SpinelSem

/-- `def show_error()` -/
def «show_error» : MethodDef where
  name := "show_error"
  params := []
  body := (.rescue (.yield []) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }, { classes := ["ArgumentError"], var := some (.var "e") }, { classes := ["TypeError"], var := some (.var "e") }, { classes := ["StandardError"], var := some (.var "e") }] [(.puts [(.interp [(.str "ZeroDivisionError: "), (.send (.var "e") "message" [])])]), (.puts [(.interp [(.str "ArgumentError: "), (.send (.var "e") "message" [])])]), (.puts [(.interp [(.str "TypeError: "), (.send (.var "e") "message" [])])]), (.puts [(.interp [(.str "StandardError: "), (.send (.var "e") "message" [])])])])

/-- `def square_digit_sum(n)` -/
def «square_digit_sum» : MethodDef where
  name := "square_digit_sum"
  params := ["n"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.send (.var "n") "digits" []) "each" [] ["d"] ["d"] (.assign "s" (.binop .add (.var "s") (.binop .mul (.var "d") (.var "d"))))) (.var "s")))

/-- `tests/programs/int_arrays.rb` のプログラム全体。 -/
def program : Program := [
  .defn «show_error»,
  .defn «square_digit_sum»,
  .expr (.pOut [(.send (.int 1234) "digits" [])]),
  .expr (.pOut [(.send (.int 255) "digits" [(.int 16)])]),
  .expr (.pOut [(.send (.int 0) "digits" [])]),
  .expr (.pOut [(.send (.int 10) "digits" [(.int 1000)])]),
  .expr (.pOut [(.send (.send (.int 1000000007) "digits" [(.int 2)]) "size" [])]),
  .expr (.callBlock "show_error" [] [] [] (.send (.int (-5)) "digits" [])),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 5) "digits" [(.int 1)])),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 5) "digits" [(.int (-2))])),
  .expr (.puts [(.call "square_digit_sum" [(.int 1234)])]),
  .expr (.pOut [(.send (.int 7) "divmod" [(.int 2)])]),
  .expr (.pOut [(.send (.int (-7)) "divmod" [(.int 2)])]),
  .expr (.pOut [(.send (.int 7) "divmod" [(.int (-2))])]),
  .expr (.pOut [(.send (.int 7) "divmod" [(.float 25 (-1))])]),
  .expr (.pOut [(.send (.int (-7)) "divmod" [(.float 25 (-1))])]),
  .expr (.pOut [(.send (.int 1) "divmod" [(.float 1 (-1))])]),
  .expr (.masgn [(.var "q"), (.var "r")] [(.send (.int 17) "divmod" [(.int 5)])]),
  .expr (.puts [(.binop .add (.binop .mul (.var "q") (.int 5)) (.var "r"))]),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 7) "divmod" [(.int 0)])),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 7) "divmod" [(.float 0 (-1))])),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 7) "divmod" [(.str "a")])),
  .expr (.pOut [(.send (.int 1) "coerce" [(.int 2)])]),
  .expr (.pOut [(.send (.int 1) "coerce" [(.float 25 (-1))])]),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 1) "coerce" [.nil])),
  .expr (.pOut [(.send (.int 12) "gcd" [(.int 18)])]),
  .expr (.pOut [(.send (.int (-12)) "gcd" [(.int 18)])]),
  .expr (.pOut [(.send (.int 0) "gcd" [(.int (-7))])]),
  .expr (.pOut [(.send (.int 4) "lcm" [(.int 6)])]),
  .expr (.pOut [(.send (.int (-4)) "lcm" [(.int 6)])]),
  .expr (.pOut [(.send (.int 0) "lcm" [(.int 5)])]),
  .expr (.pOut [(.send (.int 12) "gcdlcm" [(.int 18)])]),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 12) "gcd" [(.float 15 (-1))])),
  .expr (.callBlock "show_error" [] [] [] (.send (.int 12) "lcm" [.nil]))]

end SpinelSem.FromRuby.IntArrays

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntArrays.Code

open SpinelSem

/-- `def show_error()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «show_error» (call : Callee) : RubyM Value := do
  rescueM (do
    yieldM []
  ) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }, { classes := ["ArgumentError"], var := some (.var "e") }, { classes := ["TypeError"], var := some (.var "e") }, { classes := ["StandardError"], var := some (.var "e") }] [
    (do
      puts [← interp [← strLit "ZeroDivisionError: ", ← dispatch call (← var "e") "message" []]]
    ),
    (do
      puts [← interp [← strLit "ArgumentError: ", ← dispatch call (← var "e") "message" []]]
    ),
    (do
      puts [← interp [← strLit "TypeError: ", ← dispatch call (← var "e") "message" []]]
    ),
    (do
      puts [← interp [← strLit "StandardError: ", ← dispatch call (← var "e") "message" []]]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_error_eq» (call : Callee) : denote call IntArrays.«show_error».body = «show_error» call := by
  simp only [IntArrays.«show_error», «show_error», denote_unfold] <;> rfl

/-- `def square_digit_sum(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «square_digit_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "n") "digits" []) "each" [] (blockM ["d"] ["d"] (do
    assign "s" (← binop .add (← var "s") (← binop .mul (← var "d") (← var "d")))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «square_digit_sum_eq» (call : Callee) : denote call IntArrays.«square_digit_sum».body = «square_digit_sum» call := by
  simp only [IntArrays.«square_digit_sum», «square_digit_sum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntArrays.Code
