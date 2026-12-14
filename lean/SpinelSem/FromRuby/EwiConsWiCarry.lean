-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_cons_wi_carry.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiConsWiCarry

open SpinelSem

/-- `def arr_ewi_cons_wi_carry_count(xs, k, o)` -/
def «arr_ewi_cons_wi_carry_count» : MethodDef where
  name := "arr_ewi_cons_wi_carry_count"
  params := ["xs", "k", "o"]
  body := (.sendBlock (.send (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "with_index" [(.var "o")]) "count" [] ["s", "j"] ["s", "j"] (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "j"))))

/-- `def range_ewi_cons_wi_carry_index(lo, up, k, o, t)` -/
def «range_ewi_cons_wi_carry_index» : MethodDef where
  name := "range_ewi_cons_wi_carry_index"
  params := ["lo", "up", "k", "o", "t"]
  body := (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_cons" [(.var "k")]) "with_index" [(.var "o")]) "find_index" [] ["s", "j"] ["s", "j"] (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.binop .gt (.binop .sub (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "j")) (.var "t"))))

/-- `def arr_ewi_cons_wi_carry_any(xs, k, o, t)` -/
def «arr_ewi_cons_wi_carry_any» : MethodDef where
  name := "arr_ewi_cons_wi_carry_any"
  params := ["xs", "k", "o", "t"]
  body := (.sendBlock (.send (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "with_index" [(.var "o")]) "any?" [] ["s", "j"] ["s", "j"] (.seq (.send (.send (.var "s") "[]" [(.int 1)]) "[]=" [(.int 0), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))]) (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.binop .add (.var "t") (.var "j"))))))

/-- `tests/programs/ewi_cons_wi_carry.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_cons_wi_carry_count»,
  .defn «range_ewi_cons_wi_carry_index»,
  .defn «arr_ewi_cons_wi_carry_any»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.assign "ys" (.arr [(.int 2), (.int (-5)), (.int 9), (.int 1)])),
  .expr (.pOut [(.call "arr_ewi_cons_wi_carry_count" [(.var "xs"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "arr_ewi_cons_wi_carry_count" [(.var "xs"), (.int 3), (.int 5)])]),
  .expr (.pOut [(.call "range_ewi_cons_wi_carry_index" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_cons_wi_carry_index" [(.int 1), (.int 4), (.int 3), (.int 0), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_cons_wi_carry_any" [(.var "xs"), (.int 2), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "arr_ewi_cons_wi_carry_any" [(.var "xs"), (.int 2), (.int 1), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_cons_wi_carry_any" [(.var "ys"), (.int 2), (.int 0), (.int 20)])]),
  .expr (.pOut [(.var "xs")])]

end SpinelSem.FromRuby.EwiConsWiCarry

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiConsWiCarry.Code

open SpinelSem

/-- `def arr_ewi_cons_wi_carry_count(xs, k, o)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `o`）。 -/
def «arr_ewi_cons_wi_carry_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "with_index" [← var "o"]) "count" [] (blockM ["s", "j"] ["s", "j"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← var "j")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_wi_carry_count_eq» (call : Callee) : denote call EwiConsWiCarry.«arr_ewi_cons_wi_carry_count».body = «arr_ewi_cons_wi_carry_count» call := by
  simp only [EwiConsWiCarry.«arr_ewi_cons_wi_carry_count», «arr_ewi_cons_wi_carry_count», denote_unfold] <;> rfl

/-- `def range_ewi_cons_wi_carry_index(lo, up, k, o, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `o`, `t`）。 -/
def «range_ewi_cons_wi_carry_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_cons" [← var "k"]) "with_index" [← var "o"]) "find_index" [] (blockM ["s", "j"] ["s", "j"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    binop .gt (← binop .sub (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← var "j")) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_cons_wi_carry_index_eq» (call : Callee) : denote call EwiConsWiCarry.«range_ewi_cons_wi_carry_index».body = «range_ewi_cons_wi_carry_index» call := by
  simp only [EwiConsWiCarry.«range_ewi_cons_wi_carry_index», «range_ewi_cons_wi_carry_index», denote_unfold] <;> rfl

/-- `def arr_ewi_cons_wi_carry_any(xs, k, o, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `o`, `t`）。 -/
def «arr_ewi_cons_wi_carry_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "with_index" [← var "o"]) "any?" [] (blockM ["s", "j"] ["s", "j"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]=" [← lit 0, ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← binop .add (← var "t") (← var "j"))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_wi_carry_any_eq» (call : Callee) : denote call EwiConsWiCarry.«arr_ewi_cons_wi_carry_any».body = «arr_ewi_cons_wi_carry_any» call := by
  simp only [EwiConsWiCarry.«arr_ewi_cons_wi_carry_any», «arr_ewi_cons_wi_carry_any», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiConsWiCarry.Code
