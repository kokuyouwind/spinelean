-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewi_pred.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwiPred

open SpinelSem

/-- `def ewi_count(h)` -/
def «ewi_count» : MethodDef where
  name := "ewi_count"
  params := ["h"]
  body := (.sendBlock (.send (.var "h") "each_with_index" []) "count" [] ["kv", "i"] ["kv", "i"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `def ewi_find_index(h)` -/
def «ewi_find_index» : MethodDef where
  name := "ewi_find_index"
  params := ["h"]
  body := (.sendBlock (.send (.var "h") "each_with_index" []) "find_index" [] ["kv", "i"] ["kv", "i"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `def ewi_any_add(h, k)` -/
def «ewi_any_add» : MethodDef where
  name := "ewi_any_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_with_index" []) "any?" [] ["kv", "i"] ["kv", "i"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "k"), (.int 1)]) .nil) (.binop .eq (.send (.var "kv") "[]" [(.int 1)]) (.var "i"))))) [{ classes := ["RuntimeError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `def wi_count(h, o)` -/
def «wi_count» : MethodDef where
  name := "wi_count"
  params := ["h", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each" []) "with_index" [(.var "o")]) "count" [] ["kv", "i"] ["kv", "i"] (.binop .eq (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `def wi_find_index(h, o)` -/
def «wi_find_index» : MethodDef where
  name := "wi_find_index"
  params := ["h", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each" []) "with_index" [(.var "o")]) "find_index" [] ["kv", "i"] ["kv", "i"] (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `def wi_any(h, o)` -/
def «wi_any» : MethodDef where
  name := "wi_any"
  params := ["h", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each" []) "with_index" [(.var "o")]) "any?" [] ["kv", "i"] ["kv", "i"] (.binop .eq (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `tests/programs/hash_ewi_pred.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_count»,
  .defn «ewi_find_index»,
  .defn «ewi_any_add»,
  .defn «wi_count»,
  .defn «wi_find_index»,
  .defn «wi_any»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 0), (.int 3), (.int 5), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "ewi_count" [(.var "h")])]),
  .expr (.pOut [(.call "ewi_find_index" [(.var "h")])]),
  .expr (.pOut [(.call "ewi_find_index" [(.hash [.nil, (.int 5), (.int 0), (.int 6), (.int 1)])])]),
  .expr (.pOut [(.call "ewi_any_add" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int (-1)), (.int 3), (.int 2)]), (.int 7)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int (-1))])),
  .expr (.pOut [(.call "ewi_any_add" [(.var "g"), (.int 7)])]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.call "wi_count" [(.var "h"), (.int 4)])]),
  .expr (.pOut [(.call "wi_count" [(.hash [.nil]), (.int 0)])]),
  .expr (.pOut [(.call "wi_find_index" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "wi_find_index" [(.var "h"), (.int (-1))])]),
  .expr (.pOut [(.call "wi_any" [(.var "h"), (.int 4)])]),
  .expr (.pOut [(.call "wi_any" [(.hash [.nil, (.int 1), (.int 2)]), (.int 3)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwiPred

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwiPred.Code

open SpinelSem

/-- `def ewi_count(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «ewi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_index" []) "count" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_count_eq» (call : Callee) : denote call HashEwiPred.«ewi_count».body = «ewi_count» call := by
  simp only [HashEwiPred.«ewi_count», «ewi_count», denote_unfold] <;> rfl

/-- `def ewi_find_index(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «ewi_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_index" []) "find_index" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_find_index_eq» (call : Callee) : denote call HashEwiPred.«ewi_find_index».body = «ewi_find_index» call := by
  simp only [HashEwiPred.«ewi_find_index», «ewi_find_index», denote_unfold] <;> rfl

/-- `def ewi_any_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «ewi_any_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_index" []) "any?" [] (blockM ["kv", "i"] ["kv", "i"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          dispatch call (← var "h") "[]=" [← var "k", ← lit 1]
        ) else (do
          pure .nil
        )
      binop .eq (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
    )))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_any_add_eq» (call : Callee) : denote call HashEwiPred.«ewi_any_add».body = «ewi_any_add» call := by
  simp only [HashEwiPred.«ewi_any_add», «ewi_any_add», denote_unfold] <;> rfl

/-- `def wi_count(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «wi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← var "o"]) "count" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .eq (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_count_eq» (call : Callee) : denote call HashEwiPred.«wi_count».body = «wi_count» call := by
  simp only [HashEwiPred.«wi_count», «wi_count», denote_unfold] <;> rfl

/-- `def wi_find_index(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «wi_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← var "o"]) "find_index" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_find_index_eq» (call : Callee) : denote call HashEwiPred.«wi_find_index».body = «wi_find_index» call := by
  simp only [HashEwiPred.«wi_find_index», «wi_find_index», denote_unfold] <;> rfl

/-- `def wi_any(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «wi_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← var "o"]) "any?" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .eq (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_any_eq» (call : Callee) : denote call HashEwiPred.«wi_any».body = «wi_any» call := by
  simp only [HashEwiPred.«wi_any», «wi_any», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwiPred.Code
