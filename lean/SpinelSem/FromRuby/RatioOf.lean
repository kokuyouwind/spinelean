-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ratio_of.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RatioOf

open SpinelSem

/-- `def __sr_fill_other(x)` -/
def «__sr_fill_other» : MethodDef where
  name := "__sr_fill_other"
  params := ["x"]
  body := (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.isA (.var "x") "Rational")) (.isA (.var "x") "Complex")) (.isA (.var "x") "String")) (.bool false) (.ite (.opCall .eq (.send (.send .nil "%conv" [(.str "%class"), (.var "x")]) "name" []) (.str "Time")) (.send .nil "%oom:Rational() or Complex() of this class" []) (.bool true)))

/-- `def __sr_fill_rational_part(x)` -/
def «__sr_fill_rational_part» : MethodDef where
  name := "__sr_fill_rational_part"
  params := ["x"]
  body := (.ite (.isA (.var "x") "Integer") (.new "Rational" [(.var "x"), (.int 1)]) (.ite (.isA (.var "x") "Rational") (.var "x") (.ite (.isA (.var "x") "Float") (.send (.var "x") "to_r" []) (.ite (.isA (.var "x") "String") (.call "__sr_fill_rational_text" [(.var "x")]) (.send .nil "%oom:Rational() of a value other than a number or a String" [])))))

/-- `def __sr_fill_rational_text(s)` -/
def «__sr_fill_rational_text» : MethodDef where
  name := "__sr_fill_rational_text"
  params := ["s"]
  body := (.seq (.assign "t" (.send (.var "s") "strip" [])) (.ite (.send (.var "s") "include?" [(.str "\x00")]) (.send .nil "%oom:Rational() of a String that contains a null character" []) (.ite (.send (.var "t") "match?" [(.send (.str "\\A[-+]?(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?(?:/(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?)?\\z") "%regexp" [(.int 0)])]) (.send (.var "t") "to_r" []) (.ite (.orOp (.send (.var "t") "match?" [(.send (.str "\\.(?!\\d)|/[.0]") "%regexp" [(.int 0)])]) (.notOp (.send (.var "s") "ascii_only?" []))) (.send .nil "%oom:Rational() of a String that the harness does not decide" []) (.raiseC "ArgumentError" (.interp [(.str "invalid value for convert(): "), (.send (.var "s") "inspect" [])]))))))

/-- `def __sr_fill_rational2(x, y)` -/
def «__sr_fill_rational2» : MethodDef where
  name := "__sr_fill_rational2"
  params := ["x", "y"]
  body := (.seq (.ite (.orOp (.isA (.var "x") "NilClass") (.isA (.var "y") "NilClass")) (.raiseC "TypeError" (.str "can't convert nil into Rational")) .nil) (.ite (.andOp (.isA (.var "x") "Integer") (.isA (.var "y") "Integer")) (.new "Rational" [(.var "x"), (.var "y")]) (.seq (.assign "a" (.ite (.call "__sr_fill_other" [(.var "x")]) .nil (.call "__sr_fill_rational_part" [(.var "x")]))) (.seq (.assign "b" (.ite (.call "__sr_fill_other" [(.var "y")]) .nil (.call "__sr_fill_rational_part" [(.var "y")]))) (.seq (.ite (.orOp (.isA (.var "a") "NilClass") (.isA (.var "b") "NilClass")) (.raiseC "TypeError" (.str "not an integer")) .nil) (.opCall .div (.var "a") (.var "b")))))))

/-- `def ratio_of(n, whole)` -/
def «ratio_of» : MethodDef where
  name := "ratio_of"
  params := ["n", "whole"]
  body := (.call "__sr_fill_rational2" [(.var "n"), (.var "whole")])

/-- `tests/programs/ratio_of.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_fill_other»,
  .defn «__sr_fill_rational_part»,
  .defn «__sr_fill_rational_text»,
  .defn «__sr_fill_rational2»,
  .defn «ratio_of»,
  .expr (.pOut [(.call "ratio_of" [(.int 6), (.int 4)])]),
  .expr (.pOut [(.call "ratio_of" [(.int 3), (.int (-9))])]),
  .expr (.pOut [(.call "ratio_of" [(.int 9000000000), (.int 6000000000)])]),
  .expr (.rescue (.call "ratio_of" [(.int 1), (.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RatioOf

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RatioOf.Code

open SpinelSem

/-- `def __sr_fill_other(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_fill_other» (call : Callee) : RubyM Value := do
  if (← orM (do orM (do orM (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))) (do isAM "Rational" (← var "x"))) (do isAM "Complex" (← var "x"))) (do isAM "String" (← var "x"))).truthy then
    pure (.bool false)
  else
    if (← binopM call .eq (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]) "name" []) (← strLit "Time")).truthy then
      dispatch call .nil "%oom:Rational() or Complex() of this class" []
    else
      pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_other_eq» (call : Callee) : denote call RatioOf.«__sr_fill_other».body = «__sr_fill_other» call := by
  simp only [RatioOf.«__sr_fill_other», «__sr_fill_other», denote_unfold] <;> rfl

/-- `def __sr_fill_rational_part(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_fill_rational_part» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "x")).truthy then
    newObj call "Rational" [← var "x", ← lit 1]
  else
    if (← isAM "Rational" (← var "x")).truthy then
      var "x"
    else
      if (← isAM "Float" (← var "x")).truthy then
        dispatch call (← var "x") "to_r" []
      else
        if (← isAM "String" (← var "x")).truthy then
          call "__sr_fill_rational_text" [← var "x"]
        else
          dispatch call .nil "%oom:Rational() of a value other than a number or a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_part_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational_part».body = «__sr_fill_rational_part» call := by
  simp only [RatioOf.«__sr_fill_rational_part», «__sr_fill_rational_part», denote_unfold] <;> rfl

/-- `def __sr_fill_rational_text(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «__sr_fill_rational_text» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "s") "strip" [])
  if (← dispatch call (← var "s") "include?" [← strLit "\x00"]).truthy then
    dispatch call .nil "%oom:Rational() of a String that contains a null character" []
  else
    if (← dispatch call (← var "t") "match?" [← dispatch call (← strLit "\\A[-+]?(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?(?:/(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?)?\\z") "%regexp" [← lit 0]]).truthy then
      dispatch call (← var "t") "to_r" []
    else
      if (← orM (do dispatch call (← var "t") "match?" [← dispatch call (← strLit "\\.(?!\\d)|/[.0]") "%regexp" [← lit 0]]) (do notM (← dispatch call (← var "s") "ascii_only?" []))).truthy then
        dispatch call .nil "%oom:Rational() of a String that the harness does not decide" []
      else
        raiseCM "ArgumentError" (← interp [← strLit "invalid value for convert(): ", ← dispatch call (← var "s") "inspect" []])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_text_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational_text».body = «__sr_fill_rational_text» call := by
  simp only [RatioOf.«__sr_fill_rational_text», «__sr_fill_rational_text», denote_unfold] <;> rfl

/-- `def __sr_fill_rational2(x, y)` を翻訳した Lean のコード（引数はローカル変数 `x`, `y`）。 -/
def «__sr_fill_rational2» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "NilClass" (← var "x")) (do isAM "NilClass" (← var "y"))).truthy then (do
      raiseCM "TypeError" (← strLit "can't convert nil into Rational")
    ) else (do
      pure .nil
    )
  if (← andM (do isAM "Integer" (← var "x")) (do isAM "Integer" (← var "y"))).truthy then
    newObj call "Rational" [← var "x", ← var "y"]
  else
    let _ ← assign "a" (← (if (← call "__sr_fill_other" [← var "x"]).truthy then (do pure .nil) else (do call "__sr_fill_rational_part" [← var "x"])))
    let _ ← assign "b" (← (if (← call "__sr_fill_other" [← var "y"]).truthy then (do pure .nil) else (do call "__sr_fill_rational_part" [← var "y"])))
    let _ ← if (← orM (do isAM "NilClass" (← var "a")) (do isAM "NilClass" (← var "b"))).truthy then (do
        raiseCM "TypeError" (← strLit "not an integer")
      ) else (do
        pure .nil
      )
    binopM call .div (← var "a") (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational2_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational2».body = «__sr_fill_rational2» call := by
  simp only [RatioOf.«__sr_fill_rational2», «__sr_fill_rational2», denote_unfold] <;> rfl

/-- `def ratio_of(n, whole)` を翻訳した Lean のコード（引数はローカル変数 `n`, `whole`）。 -/
def «ratio_of» (call : Callee) : RubyM Value := do
  call "__sr_fill_rational2" [← var "n", ← var "whole"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ratio_of_eq» (call : Callee) : denote call RatioOf.«ratio_of».body = «ratio_of» call := by
  simp only [RatioOf.«ratio_of», «ratio_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RatioOf.Code
