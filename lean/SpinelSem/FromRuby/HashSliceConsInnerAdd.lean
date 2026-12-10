-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_inner_add.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsInnerAdd

open SpinelSem

/-- `def hash_slice_inner_add(h, k)` -/
def «hash_slice_inner_add» : MethodDef where
  name := "hash_slice_inner_add"
  params := ["h", "k"]
  body := (.seq (.assign "added" (.bool true)) (.seq (.rescue (.sendBlock (.var "h") "each_slice" [(.var "k")] ["w"] ["w"] (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.send (.var "h") "[]=" [(.sym "last"), (.send (.var "kv") "[]" [(.int 0)])])))) [{ classes := ["RuntimeError"], var := none }] [(.assign "added" (.bool false))]) (.seq (.send (.var "h") "[]=" [(.sym "last"), (.int 0)]) (.var "added"))))

/-- `def hash_cons_inner_add(h, k)` -/
def «hash_cons_inner_add» : MethodDef where
  name := "hash_cons_inner_add"
  params := ["h", "k"]
  body := (.seq (.assign "added" (.bool true)) (.seq (.rescue (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w"] (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.send (.var "h") "[]=" [(.sym "last"), (.send (.var "kv") "[]" [(.int 1)])])))) [{ classes := ["RuntimeError"], var := none }] [(.assign "added" (.bool false))]) (.seq (.send (.var "h") "[]=" [(.sym "last"), (.int 0)]) (.var "added"))))

/-- `tests/programs/hash_slice_cons_inner_add.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_inner_add»,
  .defn «hash_cons_inner_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-2)), (.int 3), (.int 4), (.int 5), (.int (-6)), (.int 7), (.int 8)])),
  .expr (.pOut [(.call "hash_slice_inner_add" [(.var "h"), (.int 2)]), (.var "h")]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int (-2)), (.int 3), (.int 4), (.int 5), (.int (-6)), (.int 7), (.int 8)])),
  .expr (.pOut [(.call "hash_slice_inner_add" [(.var "g"), (.int 1)]), (.var "g")]),
  .expr (.pOut [(.call "hash_slice_inner_add" [(.hash [.nil]), (.int 2)]), (.call "hash_slice_inner_add" [(.hash [.nil, (.int 1), (.int 2)]), (.int 3)])]),
  .expr (.assign "r" (.hash [.nil, (.int 1), (.int (-2)), (.int 3), (.int (-4)), (.int 5), (.int 6)])),
  .expr (.pOut [(.call "hash_slice_inner_add" [(.var "r"), (.int 2)]), (.var "r")]),
  .expr (.assign "c" (.hash [.nil, (.int 1), (.int (-2)), (.int 3), (.int (-4)), (.int 5), (.int 6)])),
  .expr (.pOut [(.call "hash_cons_inner_add" [(.var "c"), (.int 2)]), (.var "c")]),
  .expr (.assign "d" (.hash [.nil, (.int 1), (.int (-2)), (.int 3), (.int 4), (.int 5), (.int 6)])),
  .expr (.pOut [(.call "hash_cons_inner_add" [(.var "d"), (.int 2)]), (.var "d")]),
  .expr (.pOut [(.call "hash_cons_inner_add" [(.hash [.nil, (.int 1), (.int 2)]), (.int 2)]), (.call "hash_cons_inner_add" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 2)])])]

end SpinelSem.FromRuby.HashSliceConsInnerAdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsInnerAdd.Code

open SpinelSem

/-- `def hash_slice_inner_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_slice_inner_add» (call : Callee) : RubyM Value := do
  let _ ← assign "added" (.bool true)
  let _ ← rescueM (do
    sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["w"] ["w"] (do
      sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        dispatch call (← var "h") "[]=" [← symLit "last", ← dispatch call (← var "kv") "[]" [← lit 0]]
      ))
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      assign "added" (.bool false)
    )]
  let _ ← dispatch call (← var "h") "[]=" [← symLit "last", ← lit 0]
  var "added"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_inner_add_eq» (call : Callee) : denote call HashSliceConsInnerAdd.«hash_slice_inner_add».body = «hash_slice_inner_add» call := by
  simp only [HashSliceConsInnerAdd.«hash_slice_inner_add», «hash_slice_inner_add», denote_unfold] <;> rfl

/-- `def hash_cons_inner_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_inner_add» (call : Callee) : RubyM Value := do
  let _ ← assign "added" (.bool true)
  let _ ← rescueM (do
    sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
      sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        dispatch call (← var "h") "[]=" [← symLit "last", ← dispatch call (← var "kv") "[]" [← lit 1]]
      ))
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      assign "added" (.bool false)
    )]
  let _ ← dispatch call (← var "h") "[]=" [← symLit "last", ← lit 0]
  var "added"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_inner_add_eq» (call : Callee) : denote call HashSliceConsInnerAdd.«hash_cons_inner_add».body = «hash_cons_inner_add» call := by
  simp only [HashSliceConsInnerAdd.«hash_cons_inner_add», «hash_cons_inner_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsInnerAdd.Code
