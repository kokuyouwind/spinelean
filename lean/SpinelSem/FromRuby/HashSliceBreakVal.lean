-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_break_val.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceBreakVal

open SpinelSem

/-- `def hash_slice_break_key(h, k)` -/
def «hash_slice_break_key» : MethodDef where
  name := "hash_slice_break_key"
  params := ["h", "k"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["s"] ["s", "x"] (.seq (.assign "x" (.sendBlock (.var "s") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 0)]) (.send (.var "kv") "[]" [(.int 1)])) (.brk (.send (.var "kv") "[]" [(.int 0)])) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "kv") "[]" [(.int 1)])))))) (.ite (.isA (.var "x") "Integer") (.assign "t" (.binop .add (.var "t") (.var "x"))) .nil))) (.var "t")))

/-- `tests/programs/hash_slice_break_val.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_break_key»,
  .expr (.pOut [(.call "hash_slice_break_key" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int 4), (.int 3), (.int 6), (.int 7), (.int 8), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_slice_break_key" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_slice_break_key" [(.hash [.nil]), (.int 2)]), (.call "hash_slice_break_key" [(.hash [.nil, (.int 4), (.int 1), (.int 2), (.int 20), (.int 30), (.int 3), (.int 1), (.int 4000)]), (.int 3)])])]

end SpinelSem.FromRuby.HashSliceBreakVal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceBreakVal.Code

open SpinelSem

/-- `def hash_slice_break_key(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_slice_break_key» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "s") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])).truthy then (do
          breakM (← dispatch call (← var "kv") "[]" [← lit 0])
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit 1]))
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      assign "t" (← binop .add (← var "t") (← var "x"))
    else
      pure .nil
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_break_key_eq» (call : Callee) : denote call HashSliceBreakVal.«hash_slice_break_key».body = «hash_slice_break_key» call := by
  simp only [HashSliceBreakVal.«hash_slice_break_key», «hash_slice_break_key», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceBreakVal.Code
