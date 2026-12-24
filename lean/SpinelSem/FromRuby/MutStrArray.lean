-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/mutable_str_array.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MutStrArray

open SpinelSem

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `tests/programs/mutable_str_array.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_dup_of»,
  .expr (.assign "words" (.send (.str "pear fig apple") "%fresh" [(.str "split"), (.str " ")])),
  .expr (.assign "sorted" (.send (.var "words") "sort" [])),
  .expr (.send (.send (.var "words") "[]" [(.int 1)]) "<<" [(.str "s")]),
  .expr (.pOut [(.var "sorted")]),
  .expr (.pOut [(.send (.var "words") "min" [])]),
  .expr (.pOut [(.send (.var "words") "max" [])]),
  .expr (.assign "names" (.arr [])),
  .expr (.sendBlock (.arr [(.str "bob"), (.str "al"), (.str "cy")]) "each" [] ["n"] ["n"] (.send (.var "names") "<<" [(.call "__sr_dup_of" [(.var "n")])])),
  .expr (.pOut [(.send (.var "names") "include?" [(.str "al")])]),
  .expr (.pOut [(.send (.var "names") "include?" [(.str "dan")])]),
  .expr (.pOut [(.send (.var "names") "count" [(.str "cy")])]),
  .expr (.send (.send (.var "names") "[]" [(.int 0)]) "<<" [(.str "by")]),
  .expr (.pOut [(.send (.var "names") "sort" [])]),
  .expr (.pOut [(.send (.var "names") "max" [])]),
  .expr (.assign "mixed" (.arr [(.str "m"), (.send (.str "k") "%str_new" []), (.str "z")])),
  .expr (.pOut [(.send (.var "mixed") "sort" [])]),
  .expr (.pOut [(.send (.var "mixed") "min" [])]),
  .expr (.pOut [(.send (.var "mixed") "max" [])]),
  .expr (.send (.var "mixed") "delete" [(.str "k")]),
  .expr (.pOut [(.var "mixed")]),
  .expr (.assign "big" (.send (.var "names") "max" [])),
  .expr (.send (.var "big") "<<" [(.str "!")]),
  .expr (.pOut [(.var "names")])]

end SpinelSem.FromRuby.MutStrArray

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MutStrArray.Code

open SpinelSem

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call MutStrArray.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [MutStrArray.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MutStrArray.Code
