-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_cons_carry_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoConsCarryMemo

open SpinelSem

/-- `def hash_ewo_cons_carry_collect(h, k, t)` -/
def «hash_ewo_cons_carry_collect» : MethodDef where
  name := "hash_ewo_cons_carry_collect"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "c" (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")))))) (.seq (.send (.var "m") "<<" [(.var "c")]) (.var "m"))))

/-- `def hash_ewo_cons_carry_acc_index(h, k, t)` -/
def «hash_ewo_cons_carry_acc_index» : MethodDef where
  name := "hash_ewo_cons_carry_acc_index"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [(.int 0)])]) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "t")))))

/-- `def hash_ewo_cons_carry_any_collect(h, k, t)` -/
def «hash_ewo_cons_carry_any_collect» : MethodDef where
  name := "hash_ewo_cons_carry_any_collect"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "r" (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_cons" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))))) (.seq (.send (.var "m") "<<" [(.var "r")]) (.var "m"))))

/-- `tests/programs/hash_ewo_cons_carry_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_cons_carry_collect»,
  .defn «hash_ewo_cons_carry_acc_index»,
  .defn «hash_ewo_cons_carry_any_collect»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 10), (.int 2), (.int 20), (.int (-5)), (.int 30), (.int 9), (.int 40), (.int 1)])),
  .expr (.pOut [(.call "hash_ewo_cons_carry_collect" [(.var "h"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_collect" [(.var "h"), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_acc_index" [(.var "h"), (.int 2), (.int 20)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_acc_index" [(.var "g"), (.int 3), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any_collect" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any_collect" [(.var "h"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any_collect" [(.var "g"), (.int 2), (.int 20)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwoConsCarryMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoConsCarryMemo.Code

open SpinelSem

/-- `def hash_ewo_cons_carry_collect(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "c" (← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "c"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_collect_eq» (call : Callee) : denote call HashEwoConsCarryMemo.«hash_ewo_cons_carry_collect».body = «hash_ewo_cons_carry_collect» call := by
  simp only [HashEwoConsCarryMemo.«hash_ewo_cons_carry_collect», «hash_ewo_cons_carry_collect», denote_unfold] <;> rfl

/-- `def hash_ewo_cons_carry_acc_index(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_acc_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit [← lit 0]]) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_acc_index_eq» (call : Callee) : denote call HashEwoConsCarryMemo.«hash_ewo_cons_carry_acc_index».body = «hash_ewo_cons_carry_acc_index» call := by
  simp only [HashEwoConsCarryMemo.«hash_ewo_cons_carry_acc_index», «hash_ewo_cons_carry_acc_index», denote_unfold] <;> rfl

/-- `def hash_ewo_cons_carry_any_collect(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_any_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "r" (← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_cons" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "r"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_any_collect_eq» (call : Callee) : denote call HashEwoConsCarryMemo.«hash_ewo_cons_carry_any_collect».body = «hash_ewo_cons_carry_any_collect» call := by
  simp only [HashEwoConsCarryMemo.«hash_ewo_cons_carry_any_collect», «hash_ewo_cons_carry_any_collect», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoConsCarryMemo.Code
