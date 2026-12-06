-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/aseq_self.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AseqSelf

open SpinelSem

/-- `def aseq_sq(a, b, s)` -/
def «aseq_sq» : MethodDef where
  name := "aseq_sq"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [(.var "b"), (.var "s")])) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.send (.var "e") "next" []))))

/-- `def aseq_pos_by_next(a, b, s)` -/
def «aseq_pos_by_next» : MethodDef where
  name := "aseq_pos_by_next"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [(.var "b"), (.var "s")])) (.sendBlock (.var "e") "select" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def aseq_nonpos_by_next(a, b, s)` -/
def «aseq_nonpos_by_next» : MethodDef where
  name := "aseq_nonpos_by_next"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [(.var "b"), (.var "s")])) (.sendBlock (.var "e") "reject" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def aseq_twice_pos(a, b, s)` -/
def «aseq_twice_pos» : MethodDef where
  name := "aseq_twice_pos"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [(.var "b"), (.var "s")])) (.sendBlock (.var "e") "filter_map" [] ["x"] ["x", "y"] (.seq (.assign "y" (.send (.var "e") "next" [])) (.ite (.binop .gt (.var "x") (.int 0)) (.binop .add (.var "x") (.var "y")) .nil))))

/-- `def range_step_sq(a, b, s)` -/
def «range_step_sq» : MethodDef where
  name := "range_step_sq"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.range (.var "a") (.var "b") false) "step" [(.var "s")])) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.send (.var "e") "next" []))))

/-- `tests/programs/aseq_self.rb` のプログラム全体。 -/
def program : Program := [
  .defn «aseq_sq»,
  .defn «aseq_pos_by_next»,
  .defn «aseq_nonpos_by_next»,
  .defn «aseq_twice_pos»,
  .defn «range_step_sq»,
  .expr (.pOut [(.call "aseq_sq" [(.int (-3)), (.int 7), (.int 2)])]),
  .expr (.pOut [(.call "aseq_sq" [(.int 5), (.int 1), (.int 1)])]),
  .expr (.pOut [(.call "aseq_sq" [(.int 10), (.int (-2)), (.int (-3))])]),
  .expr (.pOut [(.call "aseq_pos_by_next" [(.int (-4)), (.int 6), (.int 3)])]),
  .expr (.pOut [(.call "aseq_nonpos_by_next" [(.int (-4)), (.int 6), (.int 3)])]),
  .expr (.pOut [(.call "aseq_twice_pos" [(.int (-2)), (.int 9), (.int 2)])]),
  .expr (.pOut [(.call "range_step_sq" [(.int 1), (.int 10), (.int 4)])])]

end SpinelSem.FromRuby.AseqSelf

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AseqSelf.Code

open SpinelSem

/-- `def aseq_sq(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «aseq_sq» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [← var "b", ← var "s"])
  sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← dispatch call (← var "e") "next" [])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_sq_eq» (call : Callee) : denote call AseqSelf.«aseq_sq».body = «aseq_sq» call := by
  simp only [AseqSelf.«aseq_sq», «aseq_sq», denote_unfold] <;> rfl

/-- `def aseq_pos_by_next(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «aseq_pos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [← var "b", ← var "s"])
  sendBlock call (← var "e") "select" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_pos_by_next_eq» (call : Callee) : denote call AseqSelf.«aseq_pos_by_next».body = «aseq_pos_by_next» call := by
  simp only [AseqSelf.«aseq_pos_by_next», «aseq_pos_by_next», denote_unfold] <;> rfl

/-- `def aseq_nonpos_by_next(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «aseq_nonpos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [← var "b", ← var "s"])
  sendBlock call (← var "e") "reject" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_nonpos_by_next_eq» (call : Callee) : denote call AseqSelf.«aseq_nonpos_by_next».body = «aseq_nonpos_by_next» call := by
  simp only [AseqSelf.«aseq_nonpos_by_next», «aseq_nonpos_by_next», denote_unfold] <;> rfl

/-- `def aseq_twice_pos(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «aseq_twice_pos» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [← var "b", ← var "s"])
  sendBlock call (← var "e") "filter_map" [] (blockM ["x"] ["x", "y"] (do
    let _ ← assign "y" (← dispatch call (← var "e") "next" [])
    if (← binop .gt (← var "x") (← lit 0)).truthy then
      binop .add (← var "x") (← var "y")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_twice_pos_eq» (call : Callee) : denote call AseqSelf.«aseq_twice_pos».body = «aseq_twice_pos» call := by
  simp only [AseqSelf.«aseq_twice_pos», «aseq_twice_pos», denote_unfold] <;> rfl

/-- `def range_step_sq(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «range_step_sq» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "a") (← var "b")) "step" [← var "s"])
  sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← dispatch call (← var "e") "next" [])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_step_sq_eq» (call : Callee) : denote call AseqSelf.«range_step_sq».body = «range_step_sq» call := by
  simp only [AseqSelf.«range_step_sq», «range_step_sq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AseqSelf.Code
