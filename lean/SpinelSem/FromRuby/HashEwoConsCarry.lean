-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_cons_carry.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoConsCarry

open SpinelSem

/-- `def hash_ewo_cons_carry_count(h, k, t)` -/
def «hash_ewo_cons_carry_count» : MethodDef where
  name := "hash_ewo_cons_carry_count"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [(.var "t")])]) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]))))

/-- `def hash_ewo_cons_carry_index(h, k, t)` -/
def «hash_ewo_cons_carry_index» : MethodDef where
  name := "hash_ewo_cons_carry_index"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))

/-- `def hash_ewo_cons_carry_any(h, k, t)` -/
def «hash_ewo_cons_carry_any» : MethodDef where
  name := "hash_ewo_cons_carry_any"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_cons" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .add (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))]) (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")))))

/-- `tests/programs/hash_ewo_cons_carry.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_cons_carry_count»,
  .defn «hash_ewo_cons_carry_index»,
  .defn «hash_ewo_cons_carry_any»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 10), (.int 2), (.int 20), (.int (-5)), (.int 30), (.int 9), (.int 40), (.int 1)])),
  .expr (.pOut [(.call "hash_ewo_cons_carry_count" [(.var "h"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_count" [(.var "h"), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_index" [(.var "h"), (.int 2), (.int 8)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_index" [(.var "g"), (.int 3), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any" [(.var "h"), (.int 2), (.int 12)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any" [(.var "h"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_cons_carry_any" [(.var "g"), (.int 2), (.int 20)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwoConsCarry

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoConsCarry.Code

open SpinelSem

/-- `def hash_ewo_cons_carry_count(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit [← var "t"]]) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_count_eq» (call : Callee) : denote call HashEwoConsCarry.«hash_ewo_cons_carry_count».body = «hash_ewo_cons_carry_count» call := by
  simp only [HashEwoConsCarry.«hash_ewo_cons_carry_count», «hash_ewo_cons_carry_count», denote_unfold] <;> rfl

/-- `def hash_ewo_cons_carry_index(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_index_eq» (call : Callee) : denote call HashEwoConsCarry.«hash_ewo_cons_carry_index».body = «hash_ewo_cons_carry_index» call := by
  simp only [HashEwoConsCarry.«hash_ewo_cons_carry_index», «hash_ewo_cons_carry_index», denote_unfold] <;> rfl

/-- `def hash_ewo_cons_carry_any(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_cons_carry_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_cons" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .add (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_cons_carry_any_eq» (call : Callee) : denote call HashEwoConsCarry.«hash_ewo_cons_carry_any».body = «hash_ewo_cons_carry_any» call := by
  simp only [HashEwoConsCarry.«hash_ewo_cons_carry_any», «hash_ewo_cons_carry_any», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoConsCarry.Code
