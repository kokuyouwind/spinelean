-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/cons_break_push.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ConsBreakPush

open SpinelSem

/-- `def arr_cons_break_push(a, k)` -/
def «arr_cons_break_push» : MethodDef where
  name := "arr_cons_break_push"
  params := ["a", "k"]
  body := (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.var "a") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["y"] ["y"] (.seq (.ite (.binop .lt (.var "y") (.int 0)) (.brk (.binop .mul (.var "y") (.int 2))) .nil) (.send (.var "r") "<<" [(.var "y")])))) (.ite (.isA (.var "x") "Integer") (.send (.var "r") "<<" [(.var "x")]) .nil))) (.var "r")))

/-- `def range_cons_break_push(lo, hi, k)` -/
def «range_cons_break_push» : MethodDef where
  name := "range_cons_break_push"
  params := ["lo", "hi", "k"]
  body := (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["y"] ["y"] (.seq (.ite (.binop .lt (.var "y") (.int 0)) (.brk (.binop .mul (.var "y") (.int 2))) .nil) (.send (.var "r") "<<" [(.var "y")])))) (.ite (.isA (.var "x") "Integer") (.send (.var "r") "<<" [(.var "x")]) .nil))) (.var "r")))

/-- `tests/programs/cons_break_push.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_break_push»,
  .defn «range_cons_break_push»,
  .expr (.pOut [(.call "arr_cons_break_push" [(.arr [(.int 1), (.int 2), (.int (-3)), (.int 4), (.int 5), (.int (-6)), (.int 7)]), (.int 3)]), (.call "arr_cons_break_push" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 4)])]),
  .expr (.pOut [(.call "arr_cons_break_push" [(.arr []), (.int 2)]), (.call "arr_cons_break_push" [(.arr [(.int (-1)), (.int 10), (.int 20), (.int (-30)), (.int 40)]), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_break_push" [(.int (-3)), (.int 3), (.int 3)]), (.call "range_cons_break_push" [(.int 1), (.int 4), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_break_push" [(.int 3), (.int 2), (.int 2)]), (.call "range_cons_break_push" [(.int (-2)), (.int (-1)), (.int 5)])])]

end SpinelSem.FromRuby.ConsBreakPush

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ConsBreakPush.Code

open SpinelSem

/-- `def arr_cons_break_push(a, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`）。 -/
def «arr_cons_break_push» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← var "a") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["y"] ["y"] (do
      let _ ← if (← binop .lt (← var "y") (← lit 0)).truthy then (do
          breakM (← binop .mul (← var "y") (← lit 2))
        ) else (do
          pure .nil
        )
      dispatch call (← var "r") "<<" [← var "y"]
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      dispatch call (← var "r") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_break_push_eq» (call : Callee) : denote call ConsBreakPush.«arr_cons_break_push».body = «arr_cons_break_push» call := by
  simp only [ConsBreakPush.«arr_cons_break_push», «arr_cons_break_push», denote_unfold] <;> rfl

/-- `def range_cons_break_push(lo, hi, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `k`）。 -/
def «range_cons_break_push» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["y"] ["y"] (do
      let _ ← if (← binop .lt (← var "y") (← lit 0)).truthy then (do
          breakM (← binop .mul (← var "y") (← lit 2))
        ) else (do
          pure .nil
        )
      dispatch call (← var "r") "<<" [← var "y"]
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      dispatch call (← var "r") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_break_push_eq» (call : Callee) : denote call ConsBreakPush.«range_cons_break_push».body = «range_cons_break_push» call := by
  simp only [ConsBreakPush.«range_cons_break_push», «range_cons_break_push», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ConsBreakPush.Code
