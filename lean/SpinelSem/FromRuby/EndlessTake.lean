-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_take.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessTake

open SpinelSem

/-- `def take_k(a, s, k)` -/
def «take_k» : MethodDef where
  name := "take_k"
  params := ["a", "s", "k"]
  body := (.send (.send (.var "a") "step" [.nil, (.var "s")]) "take" [(.var "k")])

/-- `def next_multiple(a, m)` -/
def «next_multiple» : MethodDef where
  name := "next_multiple"
  params := ["a", "m"]
  body := (.sendBlock (.send (.var "a") "step" [.nil, (.int 1)]) "find" [] ["x"] ["x"] (.binop .eq (.binop .mod (.var "x") (.var "m")) (.int 0)))

/-- `def below(a, s, lim)` -/
def «below» : MethodDef where
  name := "below"
  params := ["a", "s", "lim"]
  body := (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "take_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.var "lim")))

/-- `def chunk_sizes(xs)` -/
def «chunk_sizes» : MethodDef where
  name := "chunk_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" [])))]) "map" [] ["_k", "v"] ["_k", "v"] (.send (.var "v") "size" []))

/-- `tests/programs/endless_take.rb` のプログラム全体。 -/
def program : Program := [
  .defn «take_k»,
  .defn «next_multiple»,
  .defn «below»,
  .defn «chunk_sizes»,
  .expr (.pOut [(.call "take_k" [(.int 3), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "take_k" [(.int 5), (.int (-1)), (.int 1)])]),
  .expr (.pOut [(.call "take_k" [(.int 0), (.int 7), (.int 3)])]),
  .expr (.pOut [(.call "next_multiple" [(.int 7), (.int 5)])]),
  .expr (.pOut [(.call "next_multiple" [(.int (-7)), (.int 3)])]),
  .expr (.pOut [(.call "next_multiple" [(.int 10), (.int 10)])]),
  .expr (.pOut [(.call "below" [(.int 1), (.int 3), (.int 20)])]),
  .expr (.pOut [(.call "below" [(.int (-10)), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "below" [(.int 5), (.int 1), (.int 5)])]),
  .expr (.pOut [(.call "chunk_sizes" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 6)])])]),
  .expr (.rescue (.pOut [(.call "chunk_sizes" [(.arr [(.int 2), (.int 4), (.int 1), (.int (-3)), (.int 5)])])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "error: "), (.send (.var "e") "message" [])])])]),
  .expr (.pOut [(.send (.send (.int 1) "step" [.nil, (.int 2)]) "take" [(.int 3)])]),
  .expr (.pOut [(.sendBlock (.send (.int 3) "step" []) "find" [] ["x"] ["x"] (.binop .gt (.binop .mul (.var "x") (.var "x")) (.int 50)))])]

end SpinelSem.FromRuby.EndlessTake

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessTake.Code

open SpinelSem

/-- `def take_k(a, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `k`）。 -/
def «take_k» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "take" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «take_k_eq» (call : Callee) : denote call EndlessTake.«take_k».body = «take_k» call := by
  simp only [EndlessTake.«take_k», «take_k», denote_unfold] <;> rfl

/-- `def next_multiple(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «next_multiple» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "step" [.nil, ← lit 1]) "find" [] (blockM ["x"] ["x"] (do
    binop .eq (← binop .mod (← var "x") (← var "m")) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «next_multiple_eq» (call : Callee) : denote call EndlessTake.«next_multiple».body = «next_multiple» call := by
  simp only [EndlessTake.«next_multiple», «next_multiple», denote_unfold] <;> rfl

/-- `def below(a, s, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`）。 -/
def «below» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "take_while" [] (blockM ["x"] ["x"] (do
    binop .lt (← var "x") (← var "lim")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «below_eq» (call : Callee) : denote call EndlessTake.«below».body = «below» call := by
  simp only [EndlessTake.«below», «below», denote_unfold] <;> rfl

/-- `def chunk_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «chunk_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" []))]) "map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    dispatch call (← var "v") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «chunk_sizes_eq» (call : Callee) : denote call EndlessTake.«chunk_sizes».body = «chunk_sizes» call := by
  simp only [EndlessTake.«chunk_sizes», «chunk_sizes», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessTake.Code
