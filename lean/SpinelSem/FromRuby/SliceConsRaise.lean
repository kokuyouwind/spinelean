-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_cons_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceConsRaise

open SpinelSem

/-- `def slice_wi_raise(n, k, m)` -/
def «slice_wi_raise» : MethodDef where
  name := "slice_wi_raise"
  params := ["n", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "n") "times" []) "each_slice" [(.var "k")]) "with_index" [(.int 1)] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def rev_slice_raise(lo, hi, k, m)` -/
def «rev_slice_raise» : MethodDef where
  name := "rev_slice_raise"
  params := ["lo", "hi", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.assign "c" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "each_slice" [(.var "k")] ["s"] ["s"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" [])))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t"))))

/-- `def rev_cons_raise(n, m)` -/
def «rev_cons_raise» : MethodDef where
  name := "rev_cons_raise"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "n") "times" []) "reverse_each" []) "each_cons" [(.int 2)] ["w"] ["w"] (.seq (.ite (.binop .lt (.send (.var "w") "[]" [(.int 1)]) (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "w") "[]" [(.int 0)]) (.send (.var "w") "[]" [(.int 1)])))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/slice_cons_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_wi_raise»,
  .defn «rev_slice_raise»,
  .defn «rev_cons_raise»,
  .expr (.pOut [(.call "slice_wi_raise" [(.int 7), (.int 2), (.int 2)]), (.call "slice_wi_raise" [(.int 7), (.int 3), (.int 10)]), (.call "slice_wi_raise" [(.int 0), (.int 2), (.int 1)]), (.call "slice_wi_raise" [(.int 5), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "rev_slice_raise" [(.int 1), (.int 7), (.int 3), (.int 2)]), (.call "rev_slice_raise" [(.int 1), (.int 5), (.int 2), (.int 10)]), (.call "rev_slice_raise" [(.int 3), (.int 1), (.int 2), (.int 1)]), (.call "rev_slice_raise" [(.int (-2)), (.int 2), (.int 4), (.int 0)])]),
  .expr (.pOut [(.call "rev_cons_raise" [(.int 6), (.int 2)]), (.call "rev_cons_raise" [(.int 4), (.int 0)]), (.call "rev_cons_raise" [(.int 1), (.int 0)])])]

end SpinelSem.FromRuby.SliceConsRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceConsRaise.Code

open SpinelSem

/-- `def slice_wi_raise(n, k, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`, `m`）。 -/
def «slice_wi_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← var "k"]) "with_index" [← lit 1] (blockM ["s", "i"] ["s", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "s") "length" []))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_wi_raise_eq» (call : Callee) : denote call SliceConsRaise.«slice_wi_raise».body = «slice_wi_raise» call := by
  simp only [SliceConsRaise.«slice_wi_raise», «slice_wi_raise», denote_unfold] <;> rfl

/-- `def rev_slice_raise(lo, hi, k, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `k`, `m`）。 -/
def «rev_slice_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← assign "c" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
      let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "s") "length" []))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_slice_raise_eq» (call : Callee) : denote call SliceConsRaise.«rev_slice_raise».body = «rev_slice_raise» call := by
  simp only [SliceConsRaise.«rev_slice_raise», «rev_slice_raise», denote_unfold] <;> rfl

/-- `def rev_cons_raise(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «rev_cons_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "each_cons" [← lit 2] (blockM ["w"] ["w"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "w") "[]" [← lit 1]) (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "w") "[]" [← lit 0]) (← dispatch call (← var "w") "[]" [← lit 1])))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_cons_raise_eq» (call : Callee) : denote call SliceConsRaise.«rev_cons_raise».body = «rev_cons_raise» call := by
  simp only [SliceConsRaise.«rev_cons_raise», «rev_cons_raise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SliceConsRaise.Code
