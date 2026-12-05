-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_with_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessWithIndex

open SpinelSem

/-- `def index_over_from(a, s, lim, off)` -/
def «index_over_from» : MethodDef where
  name := "index_over_from"
  params := ["a", "s", "lim", "off"]
  body := (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "with_index" [(.var "off")] ["v", "i"] ["v", "i"] (.ite (.binop .gt (.var "v") (.var "lim")) (.brk (.var "i")) .nil))

/-- `def index_over_each(a, s, lim, off)` -/
def «index_over_each» : MethodDef where
  name := "index_over_each"
  params := ["a", "s", "lim", "off"]
  body := (.seq (.assign "e" (.send (.send (.var "a") "step" [.nil, (.var "s")]) "with_index" [(.var "off")])) (.sendBlock (.var "e") "each" [] ["v", "i"] ["v", "i"] (.ite (.binop .gt (.var "v") (.var "lim")) (.brk (.var "i")) .nil)))

/-- `def kth_value(a, s, k)` -/
def «kth_value» : MethodDef where
  name := "kth_value"
  params := ["a", "s", "k"]
  body := (.sendBlock (.send (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" []) "each" [] ["v", "i"] ["v", "i"] (.ite (.binop .eq (.var "i") (.var "k")) (.brk (.var "v")) .nil))

/-- `def first_none(a, s)` -/
def «first_none» : MethodDef where
  name := "first_none"
  params := ["a", "s"]
  body := (.send (.send (.var "a") "step" [.nil, (.var "s")]) "first" [(.int 0)])

/-- `def first_pairs(a, s)` -/
def «first_pairs» : MethodDef where
  name := "first_pairs"
  params := ["a", "s"]
  body := (.seq (.assign "e" (.send (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" [])) (.arr [(.send (.var "e") "next" []), (.send (.var "e") "next" []), (.send (.var "e") "peek" []), (.send (.var "e") "first" [(.int 2)])]))

/-- `def float_over(lim)` -/
def «float_over» : MethodDef where
  name := "float_over"
  params := ["lim"]
  body := (.sendBlock (.float 10 (-1)) "step" [.nil, (.float 5 (-1))] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil))

/-- `def float_under(lim)` -/
def «float_under» : MethodDef where
  name := "float_under"
  params := ["lim"]
  body := (.sendBlock (.float 20 (-1)) "step" [.nil, (.neg (.float 25 (-2)))] ["x"] ["x"] (.ite (.binop .lt (.var "x") (.var "lim")) (.brk (.var "x")) .nil))

/-- `def int_float_over(a, lim)` -/
def «int_float_over» : MethodDef where
  name := "int_float_over"
  params := ["a", "lim"]
  body := (.sendBlock (.var "a") "step" [.nil, (.float 5 (-1))] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil))

/-- `tests/programs/endless_with_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «index_over_from»,
  .defn «index_over_each»,
  .defn «kth_value»,
  .defn «first_none»,
  .defn «first_pairs»,
  .defn «float_over»,
  .defn «float_under»,
  .defn «int_float_over»,
  .expr (.pOut [(.call "index_over_from" [(.int 1), (.int 3), (.int 10), (.int 1)])]),
  .expr (.pOut [(.call "index_over_from" [(.int 10), (.int (-2)), (.int (-1)), (.int 100)])]),
  .expr (.pOut [(.call "index_over_from" [(.int 0), (.int 1), (.int 0), (.int (-5))])]),
  .expr (.pOut [(.call "index_over_each" [(.int 1), (.int 3), (.int 10), (.int 1)])]),
  .expr (.pOut [(.call "index_over_each" [(.int (-5)), (.int 2), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "kth_value" [(.int 1), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "kth_value" [(.int 7), (.int (-4)), (.int 3)])]),
  .expr (.pOut [(.call "first_none" [(.int 1), (.int 2)])]),
  .expr (.pOut [(.call "first_pairs" [(.int 5), (.int 5)])]),
  .expr (.pOut [(.call "float_over" [(.float 32 (-1))])]),
  .expr (.pOut [(.call "float_over" [(.float 0 (-1))])]),
  .expr (.pOut [(.call "float_under" [(.float 10 (-1))])]),
  .expr (.pOut [(.call "float_under" [(.neg (.float 1 (-1)))])]),
  .expr (.pOut [(.call "int_float_over" [(.int 1), (.float 32 (-1))])]),
  .expr (.pOut [(.call "int_float_over" [(.int (-3)), (.neg (.float 30 (-1)))])])]

end SpinelSem.FromRuby.EndlessWithIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessWithIndex.Code

open SpinelSem

/-- `def index_over_from(a, s, lim, off)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`, `off`）。 -/
def «index_over_from» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "with_index" [← var "off"] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .gt (← var "v") (← var "lim")).truthy then
      breakM (← var "i")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_over_from_eq» (call : Callee) : denote call EndlessWithIndex.«index_over_from».body = «index_over_from» call := by
  simp only [EndlessWithIndex.«index_over_from», «index_over_from», denote_unfold] <;> rfl

/-- `def index_over_each(a, s, lim, off)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`, `off`）。 -/
def «index_over_each» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "with_index" [← var "off"])
  sendBlock call (← var "e") "each" [] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .gt (← var "v") (← var "lim")).truthy then
      breakM (← var "i")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_over_each_eq» (call : Callee) : denote call EndlessWithIndex.«index_over_each».body = «index_over_each» call := by
  simp only [EndlessWithIndex.«index_over_each», «index_over_each», denote_unfold] <;> rfl

/-- `def kth_value(a, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `k`）。 -/
def «kth_value» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" []) "each" [] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .eq (← var "i") (← var "k")).truthy then
      breakM (← var "v")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kth_value_eq» (call : Callee) : denote call EndlessWithIndex.«kth_value».body = «kth_value» call := by
  simp only [EndlessWithIndex.«kth_value», «kth_value», denote_unfold] <;> rfl

/-- `def first_none(a, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`）。 -/
def «first_none» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "first" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_none_eq» (call : Callee) : denote call EndlessWithIndex.«first_none».body = «first_none» call := by
  simp only [EndlessWithIndex.«first_none», «first_none», denote_unfold] <;> rfl

/-- `def first_pairs(a, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`）。 -/
def «first_pairs» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" [])
  arrLit [← dispatch call (← var "e") "next" [], ← dispatch call (← var "e") "next" [], ← dispatch call (← var "e") "peek" [], ← dispatch call (← var "e") "first" [← lit 2]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_pairs_eq» (call : Callee) : denote call EndlessWithIndex.«first_pairs».body = «first_pairs» call := by
  simp only [EndlessWithIndex.«first_pairs», «first_pairs», denote_unfold] <;> rfl

/-- `def float_over(lim)` を翻訳した Lean のコード（引数はローカル変数 `lim`）。 -/
def «float_over» (call : Callee) : RubyM Value := do
  sendBlock call (← floatLitM 10 (-1)) "step" [.nil, ← floatLitM 5 (-1)] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «float_over_eq» (call : Callee) : denote call EndlessWithIndex.«float_over».body = «float_over» call := by
  simp only [EndlessWithIndex.«float_over», «float_over», denote_unfold] <;> rfl

/-- `def float_under(lim)` を翻訳した Lean のコード（引数はローカル変数 `lim`）。 -/
def «float_under» (call : Callee) : RubyM Value := do
  sendBlock call (← floatLitM 20 (-1)) "step" [.nil, ← neg (← floatLitM 25 (-2))] (blockM ["x"] ["x"] (do
    if (← binop .lt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «float_under_eq» (call : Callee) : denote call EndlessWithIndex.«float_under».body = «float_under» call := by
  simp only [EndlessWithIndex.«float_under», «float_under», denote_unfold] <;> rfl

/-- `def int_float_over(a, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `lim`）。 -/
def «int_float_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "a") "step" [.nil, ← floatLitM 5 (-1)] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_float_over_eq» (call : Callee) : denote call EndlessWithIndex.«int_float_over».body = «int_float_over» call := by
  simp only [EndlessWithIndex.«int_float_over», «int_float_over», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessWithIndex.Code
