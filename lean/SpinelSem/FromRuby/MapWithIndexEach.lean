-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/map_with_index_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MapWithIndexEach

open SpinelSem

/-- `def weighted(xs)` -/
def «weighted» : MethodDef where
  name := "weighted"
  params := ["xs"]
  body := (.sendBlock (.send (.send (.var "xs") "map" []) "with_index" [(.int 1)]) "each" [] ["x", "i"] ["x", "i"] (.binop .mul (.var "x") (.var "i")))

/-- `def weighted_direct(xs)` -/
def «weighted_direct» : MethodDef where
  name := "weighted_direct"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.binop .mul (.var "x") (.var "i")))

/-- `def weighted_stored(xs)` -/
def «weighted_stored» : MethodDef where
  name := "weighted_stored"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.send (.var "xs") "map" []) "with_index" [(.int 1)])) (.sendBlock (.var "e") "each" [] ["x", "i"] ["x", "i"] (.binop .mul (.var "x") (.var "i"))))

/-- `def shifted(xs)` -/
def «shifted» : MethodDef where
  name := "shifted"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.binop .add (.var "x") (.var "i")))

/-- `def doubled(xs)` -/
def «doubled» : MethodDef where
  name := "doubled"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "each" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 2)))

/-- `def even_slots(xs)` -/
def «even_slots» : MethodDef where
  name := "even_slots"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "select" []) "with_index" [] ["x", "i"] ["x", "i"] (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)))

/-- `def labels(xs)` -/
def «labels» : MethodDef where
  name := "labels"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.assign "r" (.sendBlock (.send (.send (.var "xs") "map" []) "with_index" [(.int 10)]) "each" [] ["x", "i"] ["x", "i"] (.seq (.assign "n" (.binop .add (.var "n") (.var "x"))) (.interp [(.var "i"), (.str ":"), (.var "x")])))) (.arr [(.var "r"), (.var "n")])))

/-- `def pairs(xs)` -/
def «pairs» : MethodDef where
  name := "pairs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "each" [] ["x"] ["x", "a", "b"] (.seq (.masgn [(.var "a"), (.var "b")] [(.var "x"), (.binop .mul (.var "x") (.int 2))]) (.arr [(.var "a"), (.var "b")])))

/-- `def swap_value(a, b)` -/
def «swap_value» : MethodDef where
  name := "swap_value"
  params := ["a", "b"]
  body := (.seq (.masgn [(.var "a"), (.var "b")] [(.var "b"), (.var "a")]) (.arr [(.var "a"), (.var "b")]))

/-- `tests/programs/map_with_index_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «weighted»,
  .defn «weighted_direct»,
  .defn «weighted_stored»,
  .defn «shifted»,
  .defn «doubled»,
  .defn «even_slots»,
  .defn «labels»,
  .defn «pairs»,
  .defn «swap_value»,
  .expr (.pOut [(.call "weighted" [(.arr [(.int 3), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "weighted_direct" [(.arr [(.int 3), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "weighted_stored" [(.arr [(.int 3), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "shifted" [(.arr [(.int 10), (.int 20), (.int 30)])])]),
  .expr (.pOut [(.call "doubled" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "even_slots" [(.arr [(.int 5), (.int 6), (.int 7), (.int 8), (.int 9)])])]),
  .expr (.pOut [(.call "labels" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "weighted" [(.arr [])])]),
  .expr (.pOut [(.call "pairs" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "swap_value" [(.int 1), (.int 2)])])]

end SpinelSem.FromRuby.MapWithIndexEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MapWithIndexEach.Code

open SpinelSem

/-- `def weighted(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "map" []) "with_index" [← lit 1]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .mul (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_eq» (call : Callee) : denote call MapWithIndexEach.«weighted».body = «weighted» call := by
  simp only [MapWithIndexEach.«weighted», «weighted», denote_unfold] <;> rfl

/-- `def weighted_direct(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted_direct» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
    binop .mul (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_direct_eq» (call : Callee) : denote call MapWithIndexEach.«weighted_direct».body = «weighted_direct» call := by
  simp only [MapWithIndexEach.«weighted_direct», «weighted_direct», denote_unfold] <;> rfl

/-- `def weighted_stored(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted_stored» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "xs") "map" []) "with_index" [← lit 1])
  sendBlock call (← var "e") "each" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .mul (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_stored_eq» (call : Callee) : denote call MapWithIndexEach.«weighted_stored».body = «weighted_stored» call := by
  simp only [MapWithIndexEach.«weighted_stored», «weighted_stored», denote_unfold] <;> rfl

/-- `def shifted(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «shifted» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .add (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shifted_eq» (call : Callee) : denote call MapWithIndexEach.«shifted».body = «shifted» call := by
  simp only [MapWithIndexEach.«shifted», «shifted», denote_unfold] <;> rfl

/-- `def doubled(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «doubled» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "each" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «doubled_eq» (call : Callee) : denote call MapWithIndexEach.«doubled».body = «doubled» call := by
  simp only [MapWithIndexEach.«doubled», «doubled», denote_unfold] <;> rfl

/-- `def even_slots(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «even_slots» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "select" []) "with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «even_slots_eq» (call : Callee) : denote call MapWithIndexEach.«even_slots».body = «even_slots» call := by
  simp only [MapWithIndexEach.«even_slots», «even_slots», denote_unfold] <;> rfl

/-- `def labels(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «labels» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← assign "r" (← sendBlock call (← dispatch call (← dispatch call (← var "xs") "map" []) "with_index" [← lit 10]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← assign "n" (← binop .add (← var "n") (← var "x"))
    interp [← var "i", ← strLit ":", ← var "x"]
  )))
  arrLit [← var "r", ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «labels_eq» (call : Callee) : denote call MapWithIndexEach.«labels».body = «labels» call := by
  simp only [MapWithIndexEach.«labels», «labels», denote_unfold] <;> rfl

/-- `def pairs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pairs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "each" [] (blockM ["x"] ["x", "a", "b"] (do
    let _ ← masgnM [(.var "a"), (.var "b")] [← var "x", ← binop .mul (← var "x") (← lit 2)]
    arrLit [← var "a", ← var "b"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pairs_eq» (call : Callee) : denote call MapWithIndexEach.«pairs».body = «pairs» call := by
  simp only [MapWithIndexEach.«pairs», «pairs», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def swap_value(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «swap_value» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "a"), (.var "b")] [← var "b", ← var "a"]
  arrLit [← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «swap_value_eq» (call : Callee) : denote call MapWithIndexEach.«swap_value».body = «swap_value» call := by
  simp only [MapWithIndexEach.«swap_value», «swap_value», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MapWithIndexEach.Code
