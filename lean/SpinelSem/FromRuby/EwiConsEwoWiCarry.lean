-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_cons_ewo_wi_carry.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiConsEwoWiCarry

open SpinelSem

/-- `def arr_ewi_cons_ewo_wi_carry_collect(xs, k, o)` -/
def «arr_ewi_cons_ewo_wi_carry_collect» : MethodDef where
  name := "arr_ewi_cons_ewo_wi_carry_collect"
  params := ["xs", "k", "o"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "c" (.sendBlock (.send (.send (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "each_with_object" [(.var "m")]) "with_index" [(.var "o")]) "count" [] ["%d0", "j"] ["s", "w", "j", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.seq (.send (.var "w") "<<" [(.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "j"))))))) (.seq (.send (.var "m") "<<" [(.var "c")]) (.var "m"))))

/-- `def range_ewi_cons_ewo_wi_carry_acc_index(lo, up, k, o, t)` -/
def «range_ewi_cons_ewo_wi_carry_acc_index» : MethodDef where
  name := "range_ewi_cons_ewo_wi_carry_acc_index"
  params := ["lo", "up", "k", "o", "t"]
  body := (.sendBlock (.send (.send (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_cons" [(.var "k")]) "each_with_object" [(.arr [(.int 0)])]) "with_index" [(.var "o")]) "find_index" [] ["%d0", "j"] ["s", "w", "j", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.seq (.send (.var "w") "[]=" [(.int 0), (.binop .add (.send (.var "w") "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.binop .add (.var "t") (.var "j")))))))

/-- `def arr_ewi_cons_ewo_wi_carry_any_collect(xs, k, o, t)` -/
def «arr_ewi_cons_ewo_wi_carry_any_collect» : MethodDef where
  name := "arr_ewi_cons_ewo_wi_carry_any_collect"
  params := ["xs", "k", "o", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.assign "r" (.sendBlock (.send (.send (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "each_with_object" [(.var "m")]) "with_index" [(.var "o")]) "any?" [] ["%d0", "j"] ["s", "w", "j", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.seq (.send (.var "w") "<<" [(.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)])]) (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.binop .add (.var "t") (.var "j"))))))))) (.seq (.send (.var "m") "<<" [(.var "r")]) (.var "m"))))

/-- `tests/programs/ewi_cons_ewo_wi_carry.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_cons_ewo_wi_carry_collect»,
  .defn «range_ewi_cons_ewo_wi_carry_acc_index»,
  .defn «arr_ewi_cons_ewo_wi_carry_any_collect»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.assign "ys" (.arr [(.int 2), (.int (-5)), (.int 9), (.int 1)])),
  .expr (.pOut [(.call "arr_ewi_cons_ewo_wi_carry_collect" [(.var "xs"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "arr_ewi_cons_ewo_wi_carry_collect" [(.var "xs"), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "range_ewi_cons_ewo_wi_carry_acc_index" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20)])]),
  .expr (.pOut [(.call "range_ewi_cons_ewo_wi_carry_acc_index" [(.int 1), (.int 4), (.int 3), (.int 0), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_cons_ewo_wi_carry_any_collect" [(.var "xs"), (.int 2), (.int 1), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewi_cons_ewo_wi_carry_any_collect" [(.var "xs"), (.int 2), (.int 1), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_cons_ewo_wi_carry_any_collect" [(.var "ys"), (.int 2), (.int 0), (.int 20)])]),
  .expr (.pOut [(.var "xs")])]

end SpinelSem.FromRuby.EwiConsEwoWiCarry

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiConsEwoWiCarry.Code

open SpinelSem

/-- `def arr_ewi_cons_ewo_wi_carry_collect(xs, k, o)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `o`）。 -/
def «arr_ewi_cons_ewo_wi_carry_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "c" (← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "each_with_object" [← var "m"]) "with_index" [← var "o"]) "count" [] (blockM ["%d0", "j"] ["s", "w", "j", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← var "j")
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "c"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_ewo_wi_carry_collect_eq» (call : Callee) : denote call EwiConsEwoWiCarry.«arr_ewi_cons_ewo_wi_carry_collect».body = «arr_ewi_cons_ewo_wi_carry_collect» call := by
  simp only [EwiConsEwoWiCarry.«arr_ewi_cons_ewo_wi_carry_collect», «arr_ewi_cons_ewo_wi_carry_collect», denote_unfold] <;> rfl

/-- `def range_ewi_cons_ewo_wi_carry_acc_index(lo, up, k, o, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `o`, `t`）。 -/
def «range_ewi_cons_ewo_wi_carry_acc_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_cons" [← var "k"]) "each_with_object" [← arrLit [← lit 0]]) "with_index" [← var "o"]) "find_index" [] (blockM ["%d0", "j"] ["s", "w", "j", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    let _ ← dispatch call (← var "w") "[]=" [← lit 0, ← binop .add (← dispatch call (← var "w") "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← binop .add (← var "t") (← var "j"))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_cons_ewo_wi_carry_acc_index_eq» (call : Callee) : denote call EwiConsEwoWiCarry.«range_ewi_cons_ewo_wi_carry_acc_index».body = «range_ewi_cons_ewo_wi_carry_acc_index» call := by
  simp only [EwiConsEwoWiCarry.«range_ewi_cons_ewo_wi_carry_acc_index», «range_ewi_cons_ewo_wi_carry_acc_index», denote_unfold] <;> rfl

/-- `def arr_ewi_cons_ewo_wi_carry_any_collect(xs, k, o, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `o`, `t`）。 -/
def «arr_ewi_cons_ewo_wi_carry_any_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← assign "r" (← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "each_with_object" [← var "m"]) "with_index" [← var "o"]) "any?" [] (blockM ["%d0", "j"] ["s", "w", "j", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← binop .add (← var "t") (← var "j"))
  )))
  let _ ← dispatch call (← var "m") "<<" [← var "r"]
  var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_ewo_wi_carry_any_collect_eq» (call : Callee) : denote call EwiConsEwoWiCarry.«arr_ewi_cons_ewo_wi_carry_any_collect».body = «arr_ewi_cons_ewo_wi_carry_any_collect» call := by
  simp only [EwiConsEwoWiCarry.«arr_ewi_cons_ewo_wi_carry_any_collect», «arr_ewi_cons_ewo_wi_carry_any_collect», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiConsEwoWiCarry.Code
