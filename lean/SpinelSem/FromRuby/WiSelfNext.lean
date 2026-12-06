-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/wi_self_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WiSelfNext

open SpinelSem

/-- `def scaled_next(xs, o)` -/
def «scaled_next» : MethodDef where
  name := "scaled_next"
  params := ["xs", "o"]
  body := (.seq (.assign "e" (.send (.send (.var "xs") "each" []) "with_index" [(.var "o")])) (.sendBlock (.var "e") "map" [] ["x", "i"] ["x", "i"] (.binop .mul (.var "x") (.send (.send (.var "e") "next" []) "[]" [(.int 1)]))))

/-- `def same_index(xs)` -/
def «same_index» : MethodDef where
  name := "same_index"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)])) (.sendBlock (.var "e") "select" [] ["x", "i"] ["x", "i"] (.binop .eq (.send (.send (.var "e") "next" []) "[]" [(.int 1)]) (.var "i"))))

/-- `def next_gaps(xs)` -/
def «next_gaps» : MethodDef where
  name := "next_gaps"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)])) (.seq (.assign "r" (.arr [])) (.seq (.rescue (.seq (.send (.var "e") "next" []) (.sendBlock (.var "e") "each" [] ["x", "i"] ["x", "i"] (.send (.var "r") "<<" [(.binop .mul (.binop .sub (.send (.send (.var "e") "next" []) "[]" [(.int 0)]) (.var "x")) (.var "i"))]))) [{ classes := ["StopIteration"], var := none }] [(.send (.var "r") "<<" [(.int 0)])]) (.var "r"))))

/-- `tests/programs/wi_self_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «scaled_next»,
  .defn «same_index»,
  .defn «next_gaps»,
  .expr (.pOut [(.call "scaled_next" [(.arr [(.int 3), (.int 4), (.int 5)]), (.int 1)])]),
  .expr (.pOut [(.call "scaled_next" [(.arr [(.int 2), (.int 7)]), (.int 10)])]),
  .expr (.pOut [(.call "scaled_next" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "same_index" [(.arr [(.int 5), (.int 6), (.int 7)])])]),
  .expr (.pOut [(.call "next_gaps" [(.arr [(.int 1), (.int 4), (.int 9), (.int 16)])])]),
  .expr (.pOut [(.call "next_gaps" [(.arr [(.int 8)])])]),
  .expr (.pOut [(.call "next_gaps" [(.arr [])])])]

end SpinelSem.FromRuby.WiSelfNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WiSelfNext.Code

open SpinelSem

/-- `def scaled_next(xs, o)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `o`）。 -/
def «scaled_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← var "o"])
  sendBlock call (← var "e") "map" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .mul (← var "x") (← dispatch call (← dispatch call (← var "e") "next" []) "[]" [← lit 1])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «scaled_next_eq» (call : Callee) : denote call WiSelfNext.«scaled_next».body = «scaled_next» call := by
  simp only [WiSelfNext.«scaled_next», «scaled_next», denote_unfold] <;> rfl

/-- `def same_index(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «same_index» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1])
  sendBlock call (← var "e") "select" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← dispatch call (← dispatch call (← var "e") "next" []) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_index_eq» (call : Callee) : denote call WiSelfNext.«same_index».body = «same_index» call := by
  simp only [WiSelfNext.«same_index», «same_index», denote_unfold] <;> rfl

/-- `def next_gaps(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «next_gaps» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1])
  let _ ← assign "r" (← arrLit [])
  let _ ← rescueM (do
    let _ ← dispatch call (← var "e") "next" []
    sendBlock call (← var "e") "each" [] (blockM ["x", "i"] ["x", "i"] (do
      dispatch call (← var "r") "<<" [← binop .mul (← binop .sub (← dispatch call (← dispatch call (← var "e") "next" []) "[]" [← lit 0]) (← var "x")) (← var "i")]
    ))
  ) [{ classes := ["StopIteration"], var := none }] [
    (do
      dispatch call (← var "r") "<<" [← lit 0]
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «next_gaps_eq» (call : Callee) : denote call WiSelfNext.«next_gaps».body = «next_gaps» call := by
  simp only [WiSelfNext.«next_gaps», «next_gaps», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WiSelfNext.Code
