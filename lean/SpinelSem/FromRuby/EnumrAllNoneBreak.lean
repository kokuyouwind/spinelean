-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumr_all_none_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumrAllNoneBreak

open SpinelSem

/-- `def ewi_all_below(xs, t)` -/
def «ewi_all_below» : MethodDef where
  name := "ewi_all_below"
  params := ["xs", "t"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "all?" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "i")) .nil) (.binop .lt (.var "x") (.var "t"))))

/-- `def wi_none_fixed(xs)` -/
def «wi_none_fixed» : MethodDef where
  name := "wi_none_fixed"
  params := ["xs"]
  body := (.sendBlock (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)]) "none?" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.binop .eq (.var "x") (.var "i"))))

/-- `def ewo_none_break_add(h, k)` -/
def «ewo_none_break_add» : MethodDef where
  name := "ewo_none_break_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "none?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `tests/programs/enumr_all_none_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_all_below»,
  .defn «wi_none_fixed»,
  .defn «ewo_none_break_add»,
  .expr (.pOut [(.call "ewi_all_below" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_all_below" [(.arr [(.int 1), (.int 7), (.int (-1))]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_all_below" [(.arr [(.int 1), (.int (-2)), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_all_below" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "wi_none_fixed" [(.arr [(.int 3), (.int 5), (.int 7)])])]),
  .expr (.pOut [(.call "wi_none_fixed" [(.arr [(.int 3), (.int 2), (.int (-1))])])]),
  .expr (.pOut [(.call "wi_none_fixed" [(.arr [(.int 3), (.int (-1)), (.int 3)])])]),
  .expr (.pOut [(.call "wi_none_fixed" [(.arr [])])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "ewo_none_break_add" [(.var "h"), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "ewo_none_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 6)])]),
  .expr (.pOut [(.call "ewo_none_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 6)]), (.int 6)])]),
  .expr (.pOut [(.call "ewo_none_break_add" [(.hash [.nil]), (.int 0)])])]

end SpinelSem.FromRuby.EnumrAllNoneBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumrAllNoneBreak.Code

open SpinelSem

/-- `def ewi_all_below(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «ewi_all_below» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "all?" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .lt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_all_below_eq» (call : Callee) : denote call EnumrAllNoneBreak.«ewi_all_below».body = «ewi_all_below» call := by
  simp only [EnumrAllNoneBreak.«ewi_all_below», «ewi_all_below», denote_unfold] <;> rfl

/-- `def wi_none_fixed(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «wi_none_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1]) "none?" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_none_fixed_eq» (call : Callee) : denote call EnumrAllNoneBreak.«wi_none_fixed».body = «wi_none_fixed» call := by
  simp only [EnumrAllNoneBreak.«wi_none_fixed», «wi_none_fixed», denote_unfold] <;> rfl

/-- `def ewo_none_break_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «ewo_none_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "none?" [] (blockM ["kv", "m"] ["kv", "m"] (do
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
theorem «ewo_none_break_add_eq» (call : Callee) : denote call EnumrAllNoneBreak.«ewo_none_break_add».body = «ewo_none_break_add» call := by
  simp only [EnumrAllNoneBreak.«ewo_none_break_add», «ewo_none_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumrAllNoneBreak.Code
