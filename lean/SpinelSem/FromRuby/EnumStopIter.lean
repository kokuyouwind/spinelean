-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_stop_iter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumStopIter

open SpinelSem

/-- `def pair_diffs(xs)` -/
def «pair_diffs» : MethodDef where
  name := "pair_diffs"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.seq (.assign "r" (.arr [])) (.seq (.rescue (.seq (.send (.var "e") "next" []) (.sendBlock (.var "e") "each" [] ["x"] ["x"] (.send (.var "r") "<<" [(.binop .sub (.send (.var "e") "next" []) (.var "x"))]))) [{ classes := ["StopIteration"], var := none }] [.nil]) (.var "r"))))

/-- `def twice_map(xs)` -/
def «twice_map» : MethodDef where
  name := "twice_map"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.binop .add (.var "x") (.send (.var "e") "next" []))))

/-- `tests/programs/enum_stop_iter.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pair_diffs»,
  .defn «twice_map»,
  .expr (.pOut [(.call "pair_diffs" [(.arr [(.int 1), (.int 4), (.int 9), (.int 16), (.int 25)])])]),
  .expr (.pOut [(.call "pair_diffs" [(.arr [(.int 7)])])]),
  .expr (.pOut [(.call "pair_diffs" [(.arr [])])]),
  .expr (.pOut [(.call "twice_map" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "twice_map" [(.arr [])])])]

end SpinelSem.FromRuby.EnumStopIter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumStopIter.Code

open SpinelSem

/-- `def pair_diffs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pair_diffs» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  let _ ← assign "r" (← arrLit [])
  let _ ← rescueM (do
    let _ ← dispatch call (← var "e") "next" []
    sendBlock call (← var "e") "each" [] (blockM ["x"] ["x"] (do
      dispatch call (← var "r") "<<" [← binop .sub (← dispatch call (← var "e") "next" []) (← var "x")]
    ))
  ) [{ classes := ["StopIteration"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_diffs_eq» (call : Callee) : denote call EnumStopIter.«pair_diffs».body = «pair_diffs» call := by
  simp only [EnumStopIter.«pair_diffs», «pair_diffs», denote_unfold] <;> rfl

/-- `def twice_map(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «twice_map» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
    binop .add (← var "x") (← dispatch call (← var "e") "next" [])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_map_eq» (call : Callee) : denote call EnumStopIter.«twice_map».body = «twice_map» call := by
  simp only [EnumStopIter.«twice_map», «twice_map», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumStopIter.Code
