-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_arrays.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatArrays

open SpinelSem

/-- `def show_error()` -/
def «show_error» : MethodDef where
  name := "show_error"
  params := []
  body := (.rescue (.yield []) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }, { classes := ["FloatDomainError"], var := some (.var "e") }, { classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.interp [(.str "ZeroDivisionError: "), (.send (.var "e") "message" [])])]), (.puts [(.interp [(.str "FloatDomainError: "), (.send (.var "e") "message" [])])]), (.puts [(.interp [(.str "TypeError: "), (.send (.var "e") "message" [])])])])

/-- `def minutes_seconds(t)` -/
def «minutes_seconds» : MethodDef where
  name := "minutes_seconds"
  params := ["t"]
  body := (.seq (.masgn [(.var "m"), (.var "s")] [(.send (.var "t") "divmod" [(.int 60)])]) (.interp [(.var "m"), (.str ":"), (.var "s")]))

/-- `tests/programs/float_arrays.rb` のプログラム全体。 -/
def program : Program := [
  .defn «show_error»,
  .defn «minutes_seconds»,
  .expr (.pOut [(.send (.float 75 (-1)) "divmod" [(.int 2)])]),
  .expr (.pOut [(.send (.float 75 (-1)) "divmod" [(.neg (.float 20 (-1)))])]),
  .expr (.pOut [(.send (.neg (.float 75 (-1))) "divmod" [(.int 2)])]),
  .expr (.pOut [(.send (.float 10 (-1)) "divmod" [(.float 1 (-1))])]),
  .expr (.pOut [(.send (.float 50 (-1)) "divmod" [(.binop .div (.float 10 (-1)) (.int 0))])]),
  .expr (.pOut [(.send (.neg (.float 50 (-1))) "divmod" [(.binop .div (.float 10 (-1)) (.int 0))])]),
  .expr (.puts [(.call "minutes_seconds" [(.float 13525 (-2))])]),
  .expr (.callBlock "show_error" [] [] [] (.send (.float 10 (-1)) "divmod" [(.int 0)])),
  .expr (.callBlock "show_error" [] [] [] (.send (.float 10 (-1)) "divmod" [(.float 0 (-1))])),
  .expr (.callBlock "show_error" [] [] [] (.send (.binop .div (.float 0 (-1)) (.int 0)) "divmod" [(.int 1)])),
  .expr (.callBlock "show_error" [] [] [] (.send (.binop .div (.float 10 (-1)) (.int 0)) "divmod" [(.int 2)])),
  .expr (.callBlock "show_error" [] [] [] (.send (.float 10 (-1)) "divmod" [(.str "a")])),
  .expr (.pOut [(.send (.float 15 (-1)) "coerce" [(.int 2)])]),
  .expr (.pOut [(.send (.float 15 (-1)) "coerce" [(.float 25 (-1))])]),
  .expr (.callBlock "show_error" [] [] [] (.send (.float 15 (-1)) "coerce" [.nil])),
  .expr (.callBlock "show_error" [] [] [] (.send (.float 15 (-1)) "coerce" [(.bool true)])),
  .expr (.pOut [(.send (.float 15 (-1)) "rect" [])]),
  .expr (.pOut [(.send (.neg (.float 0 (-1))) "rectangular" [])]),
  .expr (.pOut [(.send (.float 15 (-1)) "polar" [])]),
  .expr (.pOut [(.send (.neg (.float 15 (-1))) "polar" [])]),
  .expr (.pOut [(.send (.neg (.float 0 (-1))) "polar" [])]),
  .expr (.pOut [(.send (.binop .div (.neg (.float 10 (-1))) (.int 0)) "polar" [])]),
  .expr (.pOut [(.send (.int 3) "rect" [])]),
  .expr (.pOut [(.send (.int (-3)) "rectangular" [])]),
  .expr (.pOut [(.send (.int 3) "polar" [])]),
  .expr (.pOut [(.send (.int (-3)) "polar" [])]),
  .expr (.pOut [(.send (.int 0) "polar" [])])]

end SpinelSem.FromRuby.FloatArrays

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatArrays.Code

open SpinelSem

/-- `def show_error()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «show_error» (call : Callee) : RubyM Value := do
  rescueM (do
    yieldM []
  ) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }, { classes := ["FloatDomainError"], var := some (.var "e") }, { classes := ["TypeError"], var := some (.var "e") }] [
    (do
      puts [← interp [← strLit "ZeroDivisionError: ", ← dispatch call (← var "e") "message" []]]
    ),
    (do
      puts [← interp [← strLit "FloatDomainError: ", ← dispatch call (← var "e") "message" []]]
    ),
    (do
      puts [← interp [← strLit "TypeError: ", ← dispatch call (← var "e") "message" []]]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_error_eq» (call : Callee) : denote call FloatArrays.«show_error».body = «show_error» call := by
  simp only [FloatArrays.«show_error», «show_error», denote_unfold] <;> rfl

/-- `def minutes_seconds(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «minutes_seconds» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "m"), (.var "s")] [← dispatch call (← var "t") "divmod" [← lit 60]]
  interp [← var "m", ← strLit ":", ← var "s"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «minutes_seconds_eq» (call : Callee) : denote call FloatArrays.«minutes_seconds».body = «minutes_seconds» call := by
  simp only [FloatArrays.«minutes_seconds», «minutes_seconds», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatArrays.Code
