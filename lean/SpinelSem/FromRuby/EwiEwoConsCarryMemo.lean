-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_ewo_cons_carry_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiEwoConsCarryMemo

open SpinelSem

/-- `def arr_ewi_ewo_cons_carry_collect(xs, k, t)` -/
def «arr_ewi_ewo_cons_carry_collect» : MethodDef where
  name := "arr_ewi_ewo_cons_carry_collect"
  params := ["xs", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "c" (.sendBlock (.send (.send (.send (.var "xs") "each_with_index" []) "each_with_object" [(.var "m")]) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 0), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t")))))) (.seq (.send (.var "m") "<<" [(.var "c")]) (.var "m"))))

/-- `def range_ewi_ewo_cons_carry_acc_index(lo, up, k, t)` -/
def «range_ewi_ewo_cons_carry_acc_index» : MethodDef where
  name := "range_ewi_ewo_cons_carry_acc_index"
  params := ["lo", "up", "k", "t"]
  body := (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_with_object" [(.arr [(.int 0)])]) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 0), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]))]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "t")))))

/-- `def arr_ewi_ewo_cons_carry_any_collect(xs, k, t)` -/
def «arr_ewi_ewo_cons_carry_any_collect» : MethodDef where
  name := "arr_ewi_ewo_cons_carry_any_collect"
  params := ["xs", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "r" (.sendBlock (.send (.send (.send (.var "xs") "each_with_index" []) "each_with_object" [(.var "m")]) "each_cons" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 0), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]))]) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)])]) (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t"))))))) (.seq (.send (.var "m") "<<" [(.var "r")]) (.var "m"))))

/-- `tests/programs/ewi_ewo_cons_carry_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_ewo_cons_carry_collect»,
  .defn «range_ewi_ewo_cons_carry_acc_index»,
  .defn «arr_ewi_ewo_cons_carry_any_collect»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.assign "ys" (.arr [(.int 2), (.int (-5)), (.int 9), (.int 1)])),
  .expr (.pOut [(.call "arr_ewi_ewo_cons_carry_collect" [(.var "xs"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewi_ewo_cons_carry_collect" [(.var "xs"), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "range_ewi_ewo_cons_carry_acc_index" [(.int 1), (.int 6), (.int 2), (.int 20)])]),
  .expr (.pOut [(.call "range_ewi_ewo_cons_carry_acc_index" [(.int 1), (.int 4), (.int 3), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_ewo_cons_carry_any_collect" [(.var "xs"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "arr_ewi_ewo_cons_carry_any_collect" [(.var "xs"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_ewo_cons_carry_any_collect" [(.var "ys"), (.int 2), (.int 20)])]),
  .expr (.pOut [(.var "xs")])]

end SpinelSem.FromRuby.EwiEwoConsCarryMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiEwoConsCarryMemo.Code

open SpinelSem

/-- `def arr_ewi_ewo_cons_carry_collect(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_ewo_cons_carry_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "c" (← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_with_object" [← var "m"]) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "c"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_ewo_cons_carry_collect_eq» (call : Callee) : denote call EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_collect».body = «arr_ewi_ewo_cons_carry_collect» call := by
  simp only [EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_collect», «arr_ewi_ewo_cons_carry_collect», denote_unfold] <;> rfl

/-- `def range_ewi_ewo_cons_carry_acc_index(lo, up, k, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `t`）。 -/
def «range_ewi_ewo_cons_carry_acc_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_with_object" [← arrLit [← lit 0]]) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0])]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_ewo_cons_carry_acc_index_eq» (call : Callee) : denote call EwiEwoConsCarryMemo.«range_ewi_ewo_cons_carry_acc_index».body = «range_ewi_ewo_cons_carry_acc_index» call := by
  simp only [EwiEwoConsCarryMemo.«range_ewi_ewo_cons_carry_acc_index», «range_ewi_ewo_cons_carry_acc_index», denote_unfold] <;> rfl

/-- `def arr_ewi_ewo_cons_carry_any_collect(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_ewo_cons_carry_any_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "r" (← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_with_object" [← var "m"]) "each_cons" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0])]
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0]]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "r"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_ewo_cons_carry_any_collect_eq» (call : Callee) : denote call EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_any_collect».body = «arr_ewi_ewo_cons_carry_any_collect» call := by
  simp only [EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_any_collect», «arr_ewi_ewo_cons_carry_any_collect», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiEwoConsCarryMemo.Code
