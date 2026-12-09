-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_cons_break_val.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashConsBreakVal

open SpinelSem

/-- `def hash_cons_break_neg(h, k)` -/
def «hash_cons_break_neg» : MethodDef where
  name := "hash_cons_break_neg"
  params := ["h", "k"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk (.send (.var "kv") "[]" [(.int 1)])) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "kv") "[]" [(.int 0)])))))) (.ite (.isA (.var "x") "Integer") (.assign "t" (.binop .add (.var "t") (.var "x"))) .nil))) (.var "t")))

/-- `def hash_cons_break_prod(h, k)` -/
def «hash_cons_break_prod» : MethodDef where
  name := "hash_cons_break_prod"
  params := ["h", "k"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .eq (.send (.var "kv") "[]" [(.int 0)]) (.send (.var "kv") "[]" [(.int 1)])) (.brk (.send (.var "kv") "[]" [(.int 0)])) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "kv") "[]" [(.int 0)]) (.send (.var "kv") "[]" [(.int 1)]))))))) (.ite (.isA (.var "x") "Integer") (.assign "t" (.binop .add (.var "t") (.var "x"))) .nil))) (.var "t")))

/-- `tests/programs/hash_cons_break_val.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_cons_break_neg»,
  .defn «hash_cons_break_prod»,
  .expr (.pOut [(.call "hash_cons_break_neg" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_cons_break_neg" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_break_neg" [(.hash [.nil]), (.int 2)]), (.call "hash_cons_break_neg" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_break_prod" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 3), (.int 4), (.int (-5)), (.int 6), (.int 6)]), (.int 2)]), (.call "hash_cons_break_prod" [(.hash [.nil, (.int 2), (.int 2)]), (.int 2)])]),
  .expr (.pOut [(.call "hash_cons_break_prod" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 3), (.int 5), (.int 7)]), (.int 1)]), (.call "hash_cons_break_prod" [(.hash [.nil, (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 8)]), (.int 3)])])]

end SpinelSem.FromRuby.HashConsBreakVal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashConsBreakVal.Code

open SpinelSem

/-- `def hash_cons_break_neg(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_break_neg» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          breakM (← dispatch call (← var "kv") "[]" [← lit 1])
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit 0]))
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      assign "t" (← binop .add (← var "t") (← var "x"))
    else
      pure .nil
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_break_neg_eq» (call : Callee) : denote call HashConsBreakVal.«hash_cons_break_neg».body = «hash_cons_break_neg» call := by
  simp only [HashConsBreakVal.«hash_cons_break_neg», «hash_cons_break_neg», denote_unfold] <;> rfl

/-- `def hash_cons_break_prod(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_break_prod» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .eq (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])).truthy then (do
          breakM (← dispatch call (← var "kv") "[]" [← lit 0])
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "kv") "[]" [← lit 0]) (← dispatch call (← var "kv") "[]" [← lit 1])))
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      assign "t" (← binop .add (← var "t") (← var "x"))
    else
      pure .nil
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_break_prod_eq» (call : Callee) : denote call HashConsBreakVal.«hash_cons_break_prod».body = «hash_cons_break_prod» call := by
  simp only [HashConsBreakVal.«hash_cons_break_prod», «hash_cons_break_prod», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashConsBreakVal.Code
