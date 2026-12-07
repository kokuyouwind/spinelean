-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_src_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevSrcNextSpec

open SpinelSem

/-- `def rrev3_count(lo, hi)` -/
def «rrev3_count» : MethodDef where
  name := "rrev3_count"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.send (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def rrev3_last(lo, hi)` -/
def «rrev3_last» : MethodDef where
  name := "rrev3_last"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.send (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "x" .nil) (.seq (.callBlock "%loop" [] [] [] (.assign "x" (.send (.var "e") "next" []))) (.var "x"))))

/-- `def arev2_wsum(a)` -/
def «arev2_wsum» : MethodDef where
  name := "arev2_wsum"
  params := ["a"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.send (.var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i"))))) (.var "t")))

/-- `tests/programs/enumerator_rev_src_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rrev3_count»,
  .defn «rrev3_last»,
  .defn «arev2_wsum»,
  .expr (.pOut [(.call "rrev3_count" [(.int 3), (.int 7)]), (.call "rrev3_count" [(.int (-2)), (.int (-2))]), (.call "rrev3_count" [(.int 5), (.int 1)])]),
  .expr (.pOut [(.call "rrev3_last" [(.int 3), (.int 7)]), (.call "rrev3_last" [(.int (-2)), (.int (-2))]), (.call "rrev3_last" [(.int 5), (.int 1)])]),
  .expr (.pOut [(.call "arev2_wsum" [(.arr [(.int 4), (.int 5), (.int 6)])]), (.call "arev2_wsum" [(.arr [])])])]

end SpinelSem.FromRuby.EnumeratorRevSrcNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevSrcNextSpec.Code

open SpinelSem

/-- `def rrev3_count(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «rrev3_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rrev3_count_eq» (call : Callee) : denote call EnumeratorRevSrcNextSpec.«rrev3_count».body = «rrev3_count» call := by
  simp only [EnumeratorRevSrcNextSpec.«rrev3_count», «rrev3_count», denote_unfold] <;> rfl

/-- `def rrev3_last(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «rrev3_last» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "x" .nil
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "x" (← dispatch call (← var "e") "next" [])
  ))
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rrev3_last_eq» (call : Callee) : denote call EnumeratorRevSrcNextSpec.«rrev3_last».body = «rrev3_last» call := by
  simp only [EnumeratorRevSrcNextSpec.«rrev3_last», «rrev3_last», denote_unfold] <;> rfl

/-- `def arev2_wsum(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «arev2_wsum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arev2_wsum_eq» (call : Callee) : denote call EnumeratorRevSrcNextSpec.«arev2_wsum».body = «arev2_wsum» call := by
  simp only [EnumeratorRevSrcNextSpec.«arev2_wsum», «arev2_wsum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevSrcNextSpec.Code
