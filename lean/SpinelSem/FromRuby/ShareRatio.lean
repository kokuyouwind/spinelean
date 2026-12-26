-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/share_ratio.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShareRatio

open SpinelSem

/-- `def __sr_fill_rational(x, must)` -/
def «__sr_fill_rational» : MethodDef where
  name := "__sr_fill_rational"
  params := ["x", "must"]
  body := (.seq (.assign "v" (.call "__sr_fill_rational_operand" [(.var "x"), (.var "must")])) (.ite (.isA (.var "v") "Integer") (.new "Rational" [(.var "v"), (.int 1)]) (.ite (.isA (.var "v") "Rational") (.var "v") (.ite (.andOp (.isA (.var "v") "NilClass") (.isA (.var "x") "String")) .nil (.ite (.andOp (.notOp (.isA (.var "v") "NilClass")) (.bool false)) (.call "__sr_fill_rational_of" [(.var "v"), (.var "must")]) (.call "__sr_fill_unconverted" [(.var "x"), (.str "Rational"), (.var "must")]))))))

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

/-- `def __sr_fill_unconverted(x, name, must)` -/
def «__sr_fill_unconverted» : MethodDef where
  name := "__sr_fill_unconverted"
  params := ["x", "name", "must"]
  body := (.seq (.ite (.var "must") (.raiseC "TypeError" (.interp [(.str "can't convert "), (.ite (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.send (.var "x") "inspect" []) (.send .nil "%conv" [(.str "%class"), (.var "x")])), (.str " into "), (.var "name")])) .nil) .nil)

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

/-- `def ratio(input)` -/
def «ratio» : MethodDef where
  name := "ratio"
  params := ["input"]
  body := (.rescue (.call "__sr_fill_rational" [(.var "input"), (.bool true)]) [{ classes := ["ArgumentError", "TypeError"], var := none }] [(.new "Rational" [(.int 0), (.int 1)])])

/-- `tests/programs/share_ratio.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_fill_rational»,
  .defn «__sr_fill_rational_operand»,
  .defn «__sr_fill_rational_of»,
  .defn «__sr_fill_unconverted»,
  .defn «__sr_fill_rational_text»,
  .defn «__sr_fill_invalid»,
  .defn «ratio»,
  .expr (.puts [(.call "ratio" [(.str "3/4")]), (.call "ratio" [(.str "none")]), (.call "ratio" [(.float 5 (-1))]), (.call "ratio" [(.int 3)]), (.call "ratio" [(.sym "half")]), (.call "ratio" [.nil])])]

end SpinelSem.FromRuby.ShareRatio

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShareRatio.Code

open SpinelSem

/-- `def __sr_fill_rational(x, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `must`）。 -/
def «__sr_fill_rational» (call : Callee) : RubyM Value := do
  let _ ← assign "v" (← call "__sr_fill_rational_operand" [← var "x", ← var "must"])
  if (← isAM "Integer" (← var "v")).truthy then
    newObj call "Rational" [← var "v", ← lit 1]
  else
    if (← isAM "Rational" (← var "v")).truthy then
      var "v"
    else
      if (← andM (do isAM "NilClass" (← var "v")) (do isAM "String" (← var "x"))).truthy then
        pure .nil
      else
        if (← andM (do notM (← isAM "NilClass" (← var "v"))) (do pure (.bool false))).truthy then
          call "__sr_fill_rational_of" [← var "v", ← var "must"]
        else
          call "__sr_fill_unconverted" [← var "x", ← strLit "Rational", ← var "must"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_rational_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_rational».body = «__sr_fill_rational» call := by
  simp only [ShareRatio.«__sr_fill_rational», «__sr_fill_rational», denote_unfold] <;> rfl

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
theorem «__sr_fill_rational_operand_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_rational_operand».body = «__sr_fill_rational_operand» call := by
  simp only [ShareRatio.«__sr_fill_rational_operand», «__sr_fill_rational_operand», denote_unfold] <;> rfl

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
theorem «__sr_fill_rational_of_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_rational_of».body = «__sr_fill_rational_of» call := by
  simp only [ShareRatio.«__sr_fill_rational_of», «__sr_fill_rational_of», denote_unfold] <;> rfl

/-- `def __sr_fill_unconverted(x, name, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `name`, `must`）。 -/
def «__sr_fill_unconverted» (call : Callee) : RubyM Value := do
  let _ ← if (← var "must").truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← (if (← orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))).truthy then (do dispatch call (← var "x") "inspect" []) else (do dispatch call .nil "%conv" [← strLit "%class", ← var "x"])), ← strLit " into ", ← var "name"])
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_unconverted_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_unconverted».body = «__sr_fill_unconverted» call := by
  simp only [ShareRatio.«__sr_fill_unconverted», «__sr_fill_unconverted», denote_unfold] <;> rfl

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
theorem «__sr_fill_rational_text_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_rational_text».body = «__sr_fill_rational_text» call := by
  simp only [ShareRatio.«__sr_fill_rational_text», «__sr_fill_rational_text», denote_unfold] <;> rfl

/-- `def __sr_fill_invalid(x, must)` を翻訳した Lean のコード（引数はローカル変数 `x`, `must`）。 -/
def «__sr_fill_invalid» (call : Callee) : RubyM Value := do
  let _ ← if (← var "must").truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid value for convert(): ", ← dispatch call (← var "x") "inspect" []])
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fill_invalid_eq» (call : Callee) : denote call ShareRatio.«__sr_fill_invalid».body = «__sr_fill_invalid» call := by
  simp only [ShareRatio.«__sr_fill_invalid», «__sr_fill_invalid», denote_unfold] <;> rfl

/-- `def ratio(input)` を翻訳した Lean のコード（引数はローカル変数 `input`）。 -/
def «ratio» (call : Callee) : RubyM Value := do
  rescueM (do
    call "__sr_fill_rational" [← var "input", (.bool true)]
  ) [{ classes := ["ArgumentError", "TypeError"], var := none }] [
    (do
      newObj call "Rational" [← lit 0, ← lit 1]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ratio_eq» (call : Callee) : denote call ShareRatio.«ratio».body = «ratio» call := by
  simp only [ShareRatio.«ratio», «ratio», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ShareRatio.Code
