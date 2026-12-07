-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_rev_deep.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayRevDeep

open SpinelSem

/-- `def arr_rev2_slice_raise(a, k, m)` -/
def «arr_rev2_slice_raise» : MethodDef where
  name := "arr_rev2_slice_raise"
  params := ["a", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.assign "c" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_slice" [(.var "k")] ["s"] ["s"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.seq (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))) (.assign "c" (.binop .add (.var "c") (.int 1)))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t"))))

/-- `def arr_rev3_cons_raise(a, m)` -/
def «arr_rev3_cons_raise» : MethodDef where
  name := "arr_rev3_cons_raise"
  params := ["a", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.assign "c" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.send (.var "a") "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" []) "each_cons" [(.int 2)] ["w"] ["w"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.seq (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "w") "[]" [(.int 0)]) (.send (.var "w") "[]" [(.int 1)])))) (.assign "c" (.binop .add (.var "c") (.int 1)))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t"))))

/-- `tests/programs/array_rev_deep.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_rev2_slice_raise»,
  .defn «arr_rev3_cons_raise»,
  .expr (.pOut [(.call "arr_rev2_slice_raise" [(.arr [(.int 4), (.int 5), (.int 6), (.int 7), (.int 8)]), (.int 2), (.int 2)]), (.call "arr_rev2_slice_raise" [(.arr [(.int 4), (.int 5), (.int 6)]), (.int 2), (.int 10)]), (.call "arr_rev2_slice_raise" [(.arr []), (.int 2), (.int 1)]), (.call "arr_rev2_slice_raise" [(.arr [(.int 1), (.int 2)]), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "arr_rev3_cons_raise" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 2)]), (.call "arr_rev3_cons_raise" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 10)]), (.call "arr_rev3_cons_raise" [(.arr [(.int 5)]), (.int 1)]), (.call "arr_rev3_cons_raise" [(.arr [(.int 2), (.int 3)]), (.int 0)])])]

end SpinelSem.FromRuby.ArrayRevDeep

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayRevDeep.Code

open SpinelSem

/-- `def arr_rev2_slice_raise(a, k, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`, `m`）。 -/
def «arr_rev2_slice_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← assign "c" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
      let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      let _ ← assign "t" (← binop .add (← var "t") (← dispatch call (← var "s") "length" []))
      assign "c" (← binop .add (← var "c") (← lit 1))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_rev2_slice_raise_eq» (call : Callee) : denote call ArrayRevDeep.«arr_rev2_slice_raise».body = «arr_rev2_slice_raise» call := by
  simp only [ArrayRevDeep.«arr_rev2_slice_raise», «arr_rev2_slice_raise», denote_unfold] <;> rfl

/-- `def arr_rev3_cons_raise(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «arr_rev3_cons_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← assign "c" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "a") "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" []) "each_cons" [← lit 2] (blockM ["w"] ["w"] (do
      let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      let _ ← assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "w") "[]" [← lit 0]) (← dispatch call (← var "w") "[]" [← lit 1])))
      assign "c" (← binop .add (← var "c") (← lit 1))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_rev3_cons_raise_eq» (call : Callee) : denote call ArrayRevDeep.«arr_rev3_cons_raise».body = «arr_rev3_cons_raise» call := by
  simp only [ArrayRevDeep.«arr_rev3_cons_raise», «arr_rev3_cons_raise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayRevDeep.Code
