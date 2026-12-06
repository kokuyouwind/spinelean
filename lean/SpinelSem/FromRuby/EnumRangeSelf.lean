-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_range_self.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumRangeSelf

open SpinelSem

/-- `def range_sq(lo, hi)` -/
def «range_sq» : MethodDef where
  name := "range_sq"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.send (.var "e") "next" []))))

/-- `def range_pos_by_next(lo, hi)` -/
def «range_pos_by_next» : MethodDef where
  name := "range_pos_by_next"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.sendBlock (.var "e") "select" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def range_nonpos_by_next(lo, hi)` -/
def «range_nonpos_by_next» : MethodDef where
  name := "range_nonpos_by_next"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.sendBlock (.var "e") "reject" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def range_twice_pos(lo, hi)` -/
def «range_twice_pos» : MethodDef where
  name := "range_twice_pos"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.sendBlock (.var "e") "filter_map" [] ["x"] ["x", "y"] (.seq (.assign "y" (.send (.var "e") "next" [])) (.ite (.binop .gt (.var "x") (.int 0)) (.binop .add (.var "x") (.var "y")) .nil))))

/-- `def shifted_pos(xs)` -/
def «shifted_pos» : MethodDef where
  name := "shifted_pos"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.sendBlock (.var "e") "filter_map" [] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.int 0)) (.binop .add (.var "x") (.send (.var "e") "next" [])) .nil)))

/-- `tests/programs/enum_range_self.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_sq»,
  .defn «range_pos_by_next»,
  .defn «range_nonpos_by_next»,
  .defn «range_twice_pos»,
  .defn «shifted_pos»,
  .expr (.pOut [(.call "range_sq" [(.int (-2)), (.int 3)])]),
  .expr (.pOut [(.call "range_sq" [(.int 3), (.int 1)])]),
  .expr (.pOut [(.call "range_pos_by_next" [(.int (-2)), (.int 3)])]),
  .expr (.pOut [(.call "range_nonpos_by_next" [(.int (-2)), (.int 3)])]),
  .expr (.pOut [(.call "range_twice_pos" [(.int (-1)), (.int 4)])]),
  .expr (.pOut [(.call "shifted_pos" [(.arr [(.int 3), (.int (-1)), (.int 4), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "shifted_pos" [(.arr [(.int (-1)), (.int (-2))])])]),
  .expr (.pOut [(.call "shifted_pos" [(.arr [(.int 1), (.int 2), (.int 3)])])])]

end SpinelSem.FromRuby.EnumRangeSelf

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumRangeSelf.Code

open SpinelSem

/-- `def range_sq(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_sq» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← dispatch call (← var "e") "next" [])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_sq_eq» (call : Callee) : denote call EnumRangeSelf.«range_sq».body = «range_sq» call := by
  simp only [EnumRangeSelf.«range_sq», «range_sq», denote_unfold] <;> rfl

/-- `def range_pos_by_next(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_pos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  sendBlock call (← var "e") "select" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_pos_by_next_eq» (call : Callee) : denote call EnumRangeSelf.«range_pos_by_next».body = «range_pos_by_next» call := by
  simp only [EnumRangeSelf.«range_pos_by_next», «range_pos_by_next», denote_unfold] <;> rfl

/-- `def range_nonpos_by_next(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_nonpos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  sendBlock call (← var "e") "reject" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_nonpos_by_next_eq» (call : Callee) : denote call EnumRangeSelf.«range_nonpos_by_next».body = «range_nonpos_by_next» call := by
  simp only [EnumRangeSelf.«range_nonpos_by_next», «range_nonpos_by_next», denote_unfold] <;> rfl

/-- `def range_twice_pos(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_twice_pos» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  sendBlock call (← var "e") "filter_map" [] (blockM ["x"] ["x", "y"] (do
    let _ ← assign "y" (← dispatch call (← var "e") "next" [])
    if (← binop .gt (← var "x") (← lit 0)).truthy then
      binop .add (← var "x") (← var "y")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_twice_pos_eq» (call : Callee) : denote call EnumRangeSelf.«range_twice_pos».body = «range_twice_pos» call := by
  simp only [EnumRangeSelf.«range_twice_pos», «range_twice_pos», denote_unfold] <;> rfl

/-- `def shifted_pos(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «shifted_pos» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  sendBlock call (← var "e") "filter_map" [] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← lit 0)).truthy then
      binop .add (← var "x") (← dispatch call (← var "e") "next" [])
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shifted_pos_eq» (call : Callee) : denote call EnumRangeSelf.«shifted_pos».body = «shifted_pos» call := by
  simp only [EnumRangeSelf.«shifted_pos», «shifted_pos», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumRangeSelf.Code
