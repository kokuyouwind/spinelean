-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_select_uniq_restore.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoSelectUniqRestore

open SpinelSem

/-- `def select_break_add(h, k)` -/
def «select_break_add» : MethodDef where
  name := "select_break_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "select" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `def select_raise_add(h, k)` -/
def «select_raise_add» : MethodDef where
  name := "select_raise_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "select" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `def uniq_break_add(h, k)` -/
def «uniq_break_add» : MethodDef where
  name := "uniq_break_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "uniq" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 0)]) (.var "m"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `def uniq_raise_add(h, k)` -/
def «uniq_raise_add» : MethodDef where
  name := "uniq_raise_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "uniq" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 0)]) (.var "m"))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `tests/programs/hash_ewo_select_uniq_restore.rb` のプログラム全体。 -/
def program : Program := [
  .defn «select_break_add»,
  .defn «select_raise_add»,
  .defn «uniq_break_add»,
  .defn «uniq_raise_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "select_break_add" [(.var "h"), (.int 4)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "select_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 4)])]),
  .expr (.pOut [(.call "select_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 4)])]),
  .expr (.pOut [(.call "select_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 4)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 4), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "uniq_break_add" [(.var "g"), (.int 2)])]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.call "uniq_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 2)])]),
  .expr (.pOut [(.call "uniq_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 4), (.int 1), (.int 3), (.int 7)]), (.int 2)])]),
  .expr (.pOut [(.call "uniq_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 2)])]),
  .expr (.pOut [(.call "uniq_raise_add" [(.hash [.nil]), (.int 2)])])]

end SpinelSem.FromRuby.HashEwoSelectUniqRestore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoSelectUniqRestore.Code

open SpinelSem

/-- `def select_break_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «select_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "select" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «select_break_add_eq» (call : Callee) : denote call HashEwoSelectUniqRestore.«select_break_add».body = «select_break_add» call := by
  simp only [HashEwoSelectUniqRestore.«select_break_add», «select_break_add», denote_unfold] <;> rfl

/-- `def select_raise_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «select_raise_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "select" [] (blockM ["kv", "m"] ["kv", "m"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «select_raise_add_eq» (call : Callee) : denote call HashEwoSelectUniqRestore.«select_raise_add».body = «select_raise_add» call := by
  simp only [HashEwoSelectUniqRestore.«select_raise_add», «select_raise_add», denote_unfold] <;> rfl

/-- `def uniq_break_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «uniq_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "uniq" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "m")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_break_add_eq» (call : Callee) : denote call HashEwoSelectUniqRestore.«uniq_break_add».body = «uniq_break_add» call := by
  simp only [HashEwoSelectUniqRestore.«uniq_break_add», «uniq_break_add», denote_unfold] <;> rfl

/-- `def uniq_raise_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «uniq_raise_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "uniq" [] (blockM ["kv", "m"] ["kv", "m"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "m")
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_raise_add_eq» (call : Callee) : denote call HashEwoSelectUniqRestore.«uniq_raise_add».body = «uniq_raise_add» call := by
  simp only [HashEwoSelectUniqRestore.«uniq_raise_add», «uniq_raise_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoSelectUniqRestore.Code
