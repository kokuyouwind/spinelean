-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_size_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorSizeSpec

open SpinelSem

/-- `def grown_size(a, x)` -/
def «grown_size» : MethodDef where
  name := "grown_size"
  params := ["a", "x"]
  body := (.seq (.assign "e" (.send (.var "a") "map" [])) (.seq (.send (.var "a") "push" [(.var "x")]) (.send (.var "e") "size" [])))

/-- `def slices(a, n)` -/
def «slices» : MethodDef where
  name := "slices"
  params := ["a", "n"]
  body := (.send (.send (.var "a") "each_slice" [(.var "n")]) "size" [])

/-- `def windows(a, n)` -/
def «windows» : MethodDef where
  name := "windows"
  params := ["a", "n"]
  body := (.send (.send (.var "a") "each_cons" [(.var "n")]) "size" [])

/-- `tests/programs/enumerator_size_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «grown_size»,
  .defn «slices»,
  .defn «windows»,
  .expr (.pOut [(.call "grown_size" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 4)]), (.call "grown_size" [(.arr []), (.int 1)])]),
  .expr (.pOut [(.call "slices" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2)]), (.call "slices" [(.arr [(.int 1), (.int 2)]), (.int 5)]), (.call "slices" [(.arr []), (.int 3)])]),
  .expr (.pOut [(.call "windows" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2)]), (.call "windows" [(.arr [(.int 1), (.int 2)]), (.int 5)])])]

end SpinelSem.FromRuby.EnumeratorSizeSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorSizeSpec.Code

open SpinelSem

/-- `def grown_size(a, x)` を翻訳した Lean のコード（引数はローカル変数 `a`, `x`）。 -/
def «grown_size» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "map" [])
  let _ ← dispatch call (← var "a") "push" [← var "x"]
  dispatch call (← var "e") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grown_size_eq» (call : Callee) : denote call EnumeratorSizeSpec.«grown_size».body = «grown_size» call := by
  simp only [EnumeratorSizeSpec.«grown_size», «grown_size», denote_unfold] <;> rfl

/-- `def slices(a, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`）。 -/
def «slices» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slices_eq» (call : Callee) : denote call EnumeratorSizeSpec.«slices».body = «slices» call := by
  simp only [EnumeratorSizeSpec.«slices», «slices», denote_unfold] <;> rfl

/-- `def windows(a, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`）。 -/
def «windows» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «windows_eq» (call : Callee) : denote call EnumeratorSizeSpec.«windows».body = «windows» call := by
  simp only [EnumeratorSizeSpec.«windows», «windows», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorSizeSpec.Code
