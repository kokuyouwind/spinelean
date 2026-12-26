-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ratio_of.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RatioOf

open SpinelSem

/-- `def __sr_fill_rational2(a, b, must)` -/
def «__sr_fill_rational2» : MethodDef where
  name := "__sr_fill_rational2"
  params := ["a", "b", "must"]
  body := (.seq (.ite (.andOp (.var "must") (.orOp (.isA (.var "a") "NilClass") (.isA (.var "b") "NilClass"))) (.raiseC "TypeError" (.str "can't convert nil into Rational")) .nil) (.seq (.ite (.orOp (.isA (.var "a") "NilClass") (.isA (.var "b") "NilClass")) (.ret .nil) .nil) (.seq (.assign "x" (.call "__sr_fill_rational_operand" [(.var "a"), (.var "must")])) (.seq (.ite (.isA (.var "x") "NilClass") (.ret .nil) .nil) (.seq (.assign "y" (.call "__sr_fill_rational_operand" [(.var "b"), (.var "must")])) (.seq (.ite (.isA (.var "y") "NilClass") (.ret .nil) .nil) (.seq (.ite (.andOp (.notOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Rational"))) (.bool false)) (.assign "x" (.call "__sr_fill_rational_of" [(.var "x"), (.var "must")])) .nil) (.seq (.ite (.andOp (.notOp (.orOp (.isA (.var "y") "Integer") (.isA (.var "y") "Rational"))) (.bool false)) (.assign "y" (.call "__sr_fill_rational_of" [(.var "y"), (.var "must")])) .nil) (.seq (.ite (.andOp (.notOp (.var "must")) (.orOp (.isA (.var "x") "NilClass") (.isA (.var "y") "NilClass"))) (.ret .nil) .nil) (.seq (.ite (.orOp (.notOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Rational"))) (.notOp (.orOp (.isA (.var "y") "Integer") (.isA (.var "y") "Rational")))) (.seq (.ite (.var "must") (.raiseC "TypeError" (.str "not an integer")) .nil) (.ret .nil)) .nil) (.ite (.andOp (.isA (.var "x") "Integer") (.isA (.var "y") "Integer")) (.new "Rational" [(.var "x"), (.var "y")]) (.opCall .div (.var "x") (.var "y")))))))))))))

/-- `def __sr_fill_rational_operand(x, must)` -/
def «__sr_fill_rational_operand» : MethodDef where
  name := "__sr_fill_rational_operand"
  params := ["x", "must"]
  body := (.ite (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Rational")) (.var "x") (.ite (.isA (.var "x") "Float") (.send (.var "x") "to_r" []) (.ite (.isA (.var "x") "String") (.call "__sr_fill_rational_text" [(.var "x"), (.var "must")]) (.ite (.isA (.var "x") "Complex") (.seq (.ite (.andOp (.isA (.send (.var "x") "imaginary" []) "Integer") (.opCall .eq (.send (.var "x") "imaginary" []) (.int 0))) .nil (.send .nil "%oom:Rational() of a Complex whose imaginary part is not 0" [])) (.ite (.isA (.send (.var "x") "real" []) "Float") (.send (.send (.var "x") "real" []) "to_r" []) (.send (.var "x") "real" []))) (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Array")) (.isA (.var "x") "Hash")) (.var "x") (.ite (.andOp (.notOp (.bool false)) (.bool false)) (.seq (.assign "v" (.send (.var "x") "to_int" [])) (.seq (.ite (.isA (.var "v") "Integer") .nil (.send .nil "%oom:Rational() of an object whose to_int does not return an Integer" [])) (.var "v"))) (.var "x")))))))

/-- `def __sr_fill_rational_of(x, must)` -/
def «__sr_fill_rational_of» : MethodDef where
  name := "__sr_fill_rational_of"
  params := ["x", "must"]
  body := (.seq (.assign "v" (.send (.var "x") "to_r" [])) (.seq (.ite (.isA (.var "v") "Rational") (.ret (.var "v")) .nil) (.seq (.ite (.var "must") (.raiseC "TypeError" (.interp [(.str "can't convert "), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str " to Rational ("), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str "#to_r gives "), (.send .nil "%conv" [(.str "%class"), (.var "v")]), (.str ")")])) .nil) .nil)))

/-- `def __sr_fill_rational_text(s, must)` -/
def «__sr_fill_rational_text» : MethodDef where
  name := "__sr_fill_rational_text"
  params := ["s", "must"]
  body := (.seq (.assign "t" (.send (.var "s") "strip" [])) (.ite (.orOp (.send (.var "s") "include?" [(.str "\x00")]) (.notOp (.send (.var "s") "ascii_only?" []))) (.send .nil "%oom:Rational() of a String with a null or non-ASCII character" []) (.ite (.send (.var "t") "match?" [(.send (.str "\\A[-+]?(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?(?:/(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?)?\\z") "%regexp" [(.int 0)])]) (.seq (.ite (.andOp (.notOp (.var "must")) (.send (.var "t") "match?" [(.send (.str "/[0_.]+(?:[eE].*)?\\z") "%regexp" [(.int 0)])])) (.ret .nil) .nil) (.send (.var "t") "to_r" [])) (.ite (.send (.var "t") "match?" [(.send (.str "\\A[-+]?(?:\\.(?!\\d)|[\\d.].*(?:\\d\\.(?!\\d)|\\d[eE][-+]?(?!\\d)|\\d_(?!\\d)|/[0.])|\\d(?:\\.|[eE][-+]?|_)(?!\\d))") "%regexp" [(.int 0)])]) (.send .nil "%oom:Rational() of a String that the harness does not decide" []) (.call "__sr_fill_invalid" [(.var "s"), (.var "must")])))))

/-- `def __sr_fill_invalid(x, must)` -/
def «__sr_fill_invalid» : MethodDef where
  name := "__sr_fill_invalid"
  params := ["x", "must"]
  body := (.seq (.ite (.var "must") (.raiseC "ArgumentError" (.interp [(.str "invalid value for convert(): "), (.send (.var "x") "inspect" [])])) .nil) .nil)

/-- `def ratio_of(n, whole)` -/
def «ratio_of» : MethodDef where
  name := "ratio_of"
  params := ["n", "whole"]
  body := (.call "__sr_fill_rational2" [(.var "n"), (.var "whole"), (.bool true)])

/-- `tests/programs/ratio_of.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_fill_rational2»,
  .defn «__sr_fill_rational_operand»,
  .defn «__sr_fill_rational_of»,
  .defn «__sr_fill_rational_text»,
  .defn «__sr_fill_invalid»,
  .defn «ratio_of»,
  .expr (.pOut [(.call "ratio_of" [(.int 6), (.int 4)])]),
  .expr (.pOut [(.call "ratio_of" [(.int 3), (.int (-9))])]),
  .expr (.pOut [(.call "ratio_of" [(.int 9000000000), (.int 6000000000)])]),
  .expr (.rescue (.call "ratio_of" [(.int 1), (.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RatioOf

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RatioOf.Code

open SpinelSem

/-- `def __sr_fill_rational2(a, b, must)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `must`）。 -/
def «__sr_fill_rational2» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do var "must") (do orM (do isAM "NilClass" (← var "a")) (do isAM "NilClass" (← var "b")))).truthy then (do
      raiseCM "TypeError" (← strLit "can't convert nil into Rational")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "a")) (do isAM "NilClass" (← var "b"))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "x" (← call "__sr_fill_rational_operand" [← var "a", ← var "must"])
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "y" (← call "__sr_fill_rational_operand" [← var "b", ← var "must"])
  let _ ← if (← isAM "NilClass" (← var "y")).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← orM (do isAM "Integer" (← var "x")) (do isAM "Rational" (← var "x")))) (do pure (.bool false))).truthy then (do
      assign "x" (← call "__sr_fill_rational_of" [← var "x", ← var "must"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← orM (do isAM "Integer" (← var "y")) (do isAM "Rational" (← var "y")))) (do pure (.bool false))).truthy then (do
      assign "y" (← call "__sr_fill_rational_of" [← var "y", ← var "must"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← var "must")) (do orM (do isAM "NilClass" (← var "x")) (do isAM "NilClass" (← var "y")))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do notM (← orM (do isAM "Integer" (← var "x")) (do isAM "Rational" (← var "x")))) (do notM (← orM (do isAM "Integer" (← var "y")) (do isAM "Rational" (← var "y"))))).truthy then (do
      let _ ← if (← var "must").truthy then (do
          raiseCM "TypeError" (← strLit "not an integer")
        ) else (do
          pure .nil
        )
      returnM .nil
    ) else (do
      pure .nil
    )
  if (← andM (do isAM "Integer" (← var "x")) (do isAM "Integer" (← var "y"))).truthy then
    newObj call "Rational" [← var "x", ← var "y"]
  else
    binopM call .div (← var "x") (← var "y")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational2_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational2».body = «__sr_fill_rational2» call := by
  simp only [RatioOf.«__sr_fill_rational2», «__sr_fill_rational2», denote_unfold] <;> rfl

/-- `def __sr_fill_rational_operand(x, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `must`）。 -/
def «__sr_fill_rational_operand» (call : Callee) : RubyM Value := do
  if (← orM (do isAM "Integer" (← var "x")) (do isAM "Rational" (← var "x"))).truthy then
    var "x"
  else
    if (← isAM "Float" (← var "x")).truthy then
      dispatch call (← var "x") "to_r" []
    else
      if (← isAM "String" (← var "x")).truthy then
        call "__sr_fill_rational_text" [← var "x", ← var "must"]
      else
        if (← isAM "Complex" (← var "x")).truthy then
          let _ ← if (← andM (do isAM "Integer" (← dispatch call (← var "x") "imaginary" [])) (do binopM call .eq (← dispatch call (← var "x") "imaginary" []) (← lit 0))).truthy then (do
              pure .nil
            ) else (do
              dispatch call .nil "%oom:Rational() of a Complex whose imaginary part is not 0" []
            )
          if (← isAM "Float" (← dispatch call (← var "x") "real" [])).truthy then
            dispatch call (← dispatch call (← var "x") "real" []) "to_r" []
          else
            dispatch call (← var "x") "real" []
        else
          if (← orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Hash" (← var "x"))).truthy then
            var "x"
          else
            if (← andM (do notM (.bool false)) (do pure (.bool false))).truthy then
              let _ ← assign "v" (← dispatch call (← var "x") "to_int" [])
              let _ ← if (← isAM "Integer" (← var "v")).truthy then (do
                  pure .nil
                ) else (do
                  dispatch call .nil "%oom:Rational() of an object whose to_int does not return an Integer" []
                )
              var "v"
            else
              var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_operand_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational_operand».body = «__sr_fill_rational_operand» call := by
  simp only [RatioOf.«__sr_fill_rational_operand», «__sr_fill_rational_operand», denote_unfold] <;> rfl

/-- `def __sr_fill_rational_of(x, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `must`）。 -/
def «__sr_fill_rational_of» (call : Callee) : RubyM Value := do
  let _ ← assign "v" (← dispatch call (← var "x") "to_r" [])
  let _ ← if (← isAM "Rational" (← var "v")).truthy then (do
      returnM (← var "v")
    ) else (do
      pure .nil
    )
  let _ ← if (← var "must").truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit " to Rational (", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit "#to_r gives ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "v"], ← strLit ")"])
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_of_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational_of».body = «__sr_fill_rational_of» call := by
  simp only [RatioOf.«__sr_fill_rational_of», «__sr_fill_rational_of», denote_unfold] <;> rfl

/-- `def __sr_fill_rational_text(s, must)` を翻訳した Lean のコード（引数はローカル変数 `s`, `must`）。 -/
def «__sr_fill_rational_text» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "s") "strip" [])
  if (← orM (do dispatch call (← var "s") "include?" [← strLit "\x00"]) (do notM (← dispatch call (← var "s") "ascii_only?" []))).truthy then
    dispatch call .nil "%oom:Rational() of a String with a null or non-ASCII character" []
  else
    if (← dispatch call (← var "t") "match?" [← dispatch call (← strLit "\\A[-+]?(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?(?:/(?:\\d+(?:_\\d+)*(?:\\.\\d+(?:_\\d+)*)?|\\.\\d+(?:_\\d+)*)(?:[eE][-+]?\\d+(?:_\\d+)*)?)?\\z") "%regexp" [← lit 0]]).truthy then
      let _ ← if (← andM (do notM (← var "must")) (do dispatch call (← var "t") "match?" [← dispatch call (← strLit "/[0_.]+(?:[eE].*)?\\z") "%regexp" [← lit 0]])).truthy then (do
          returnM .nil
        ) else (do
          pure .nil
        )
      dispatch call (← var "t") "to_r" []
    else
      if (← dispatch call (← var "t") "match?" [← dispatch call (← strLit "\\A[-+]?(?:\\.(?!\\d)|[\\d.].*(?:\\d\\.(?!\\d)|\\d[eE][-+]?(?!\\d)|\\d_(?!\\d)|/[0.])|\\d(?:\\.|[eE][-+]?|_)(?!\\d))") "%regexp" [← lit 0]]).truthy then
        dispatch call .nil "%oom:Rational() of a String that the harness does not decide" []
      else
        call "__sr_fill_invalid" [← var "s", ← var "must"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_text_eq» (call : Callee) : denote call RatioOf.«__sr_fill_rational_text».body = «__sr_fill_rational_text» call := by
  simp only [RatioOf.«__sr_fill_rational_text», «__sr_fill_rational_text», denote_unfold] <;> rfl

/-- `def __sr_fill_invalid(x, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `must`）。 -/
def «__sr_fill_invalid» (call : Callee) : RubyM Value := do
  let _ ← if (← var "must").truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid value for convert(): ", ← dispatch call (← var "x") "inspect" []])
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_invalid_eq» (call : Callee) : denote call RatioOf.«__sr_fill_invalid».body = «__sr_fill_invalid» call := by
  simp only [RatioOf.«__sr_fill_invalid», «__sr_fill_invalid», denote_unfold] <;> rfl

/-- `def ratio_of(n, whole)` を翻訳した Lean のコード（引数はローカル変数 `n`, `whole`）。 -/
def «ratio_of» (call : Callee) : RubyM Value := do
  call "__sr_fill_rational2" [← var "n", ← var "whole", (.bool true)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ratio_of_eq» (call : Callee) : denote call RatioOf.«ratio_of».body = «ratio_of» call := by
  simp only [RatioOf.«ratio_of», «ratio_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RatioOf.Code
