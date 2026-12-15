-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumw_helpers.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumwHelpers

open SpinelSem

/-- `def __enumw_map(recv)` -/
def «__enumw_map» : MethodDef where
  name := "__enumw_map"
  params := ["recv"]
  body := (.seq (.assign "acc" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.send (.var "acc") "<<" [(.yield [(.var "x")])])) (.var "acc")))

/-- `def __enumw_select(recv)` -/
def «__enumw_select» : MethodDef where
  name := "__enumw_select"
  params := ["recv"]
  body := (.seq (.assign "acc" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.send (.var "acc") "<<" [(.var "x")]) .nil)) (.var "acc")))

/-- `def __enumw_reject(recv)` -/
def «__enumw_reject» : MethodDef where
  name := "__enumw_reject"
  params := ["recv"]
  body := (.seq (.assign "acc" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) .nil (.send (.var "acc") "<<" [(.var "x")]))) (.var "acc")))

/-- `def __enumw_filter_map(recv)` -/
def «__enumw_filter_map» : MethodDef where
  name := "__enumw_filter_map"
  params := ["recv"]
  body := (.seq (.assign "acc" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "v"] (.seq (.assign "v" (.yield [(.var "x")])) (.ite (.var "v") (.send (.var "acc") "<<" [(.var "v")]) .nil))) (.var "acc")))

/-- `def __enumw_each_with_object(recv, memo)` -/
def «__enumw_each_with_object» : MethodDef where
  name := "__enumw_each_with_object"
  params := ["recv", "memo"]
  body := (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.yield [(.var "x"), (.var "memo")])) (.var "memo"))

/-- `def __enumw_inject0(recv)` -/
def «__enumw_inject0» : MethodDef where
  name := "__enumw_inject0"
  params := ["recv"]
  body := (.seq (.assign "first" (.bool true)) (.seq (.assign "acc" .nil) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.var "first") (.seq (.assign "acc" (.var "x")) (.assign "first" (.bool false))) (.assign "acc" (.yield [(.var "acc"), (.var "x")])))) (.var "acc"))))

/-- `def __enumw_inject1(recv, init)` -/
def «__enumw_inject1» : MethodDef where
  name := "__enumw_inject1"
  params := ["recv", "init"]
  body := (.seq (.assign "acc" (.var "init")) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.assign "acc" (.yield [(.var "acc"), (.var "x")]))) (.var "acc")))

/-- `def __enumw_with_index(recv, off = 0)` -/
def «__enumw_with_index» : MethodDef where
  name := "__enumw_with_index"
  params := ["recv", "off"]
  body := (.seq (.assign "i" (.var "off")) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.yield [(.var "x"), (.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "recv")))
  defaults := [(.int 0)]

/-- `def __enumw_each_entry(recv)` -/
def «__enumw_each_entry» : MethodDef where
  name := "__enumw_each_entry"
  params := ["recv"]
  body := (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.yield [(.var "x")])) (.var "recv"))

/-- `tests/programs/enumw_helpers.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__enumw_map»,
  .defn «__enumw_select»,
  .defn «__enumw_reject»,
  .defn «__enumw_filter_map»,
  .defn «__enumw_each_with_object»,
  .defn «__enumw_inject0»,
  .defn «__enumw_inject1»,
  .defn «__enumw_with_index»,
  .defn «__enumw_each_entry»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.pOut [(.callBlock "__enumw_map" [(.var "xs")] ["x"] ["x"] (.binop .mul (.var "x") (.int 2)))]),
  .expr (.pOut [(.callBlock "__enumw_select" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 2)))]),
  .expr (.pOut [(.callBlock "__enumw_reject" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 2)))]),
  .expr (.pOut [(.callBlock "__enumw_filter_map" [(.var "xs")] ["x"] ["x"] (.ite (.send (.var "x") "odd?" []) (.binop .mul (.var "x") (.int 10)) .nil))]),
  .expr (.pOut [(.callBlock "__enumw_each_with_object" [(.var "xs"), (.arr [])] ["x", "m"] ["x", "m"] (.send (.var "m") "<<" [(.binop .add (.var "x") (.int 1))]))]),
  .expr (.pOut [(.callBlock "__enumw_inject0" [(.var "xs")] ["a", "x"] ["a", "x"] (.binop .add (.var "a") (.var "x")))]),
  .expr (.pOut [(.callBlock "__enumw_inject0" [(.arr [])] ["a", "x"] ["a", "x"] (.binop .add (.var "a") (.var "x")))]),
  .expr (.pOut [(.callBlock "__enumw_inject1" [(.var "xs"), (.int 100)] ["a", "x"] ["a", "x"] (.binop .sub (.var "a") (.var "x")))]),
  .expr (.callBlock "__enumw_with_index" [(.var "xs"), (.int 1)] ["x", "i"] ["x", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.var "x")])])),
  .expr (.callBlock "__enumw_each_entry" [(.var "xs")] ["x"] ["x"] (.printOut [(.var "x")])),
  .expr (.puts []),
  .expr (.pOut [(.callBlock "__enumw_map" [(.var "xs")] ["x"] ["x"] (.seq (.ite (.binop .eq (.var "x") (.int 4)) (.brk (.binop .mul (.var "x") (.int 100))) .nil) (.var "x")))]),
  .expr (.pOut [(.callBlock "__enumw_map" [(.send (.var "xs") "each" [])] ["x"] ["x"] (.binop .add (.var "x") (.int 1)))]),
  .expr (.pOut [(.callBlock "__enumw_with_index" [(.send (.var "xs") "each" []), (.int 0)] ["x", "i"] ["x", "i"] (.ite (.binop .eq (.var "x") (.int 1)) (.brk (.var "i")) .nil))]),
  .expr (.pOut [(.binop .eq (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 2))) (.callBlock "__enumw_map" [(.var "xs")] ["x"] ["x"] (.binop .mul (.var "x") (.int 2))))])]

end SpinelSem.FromRuby.EnumwHelpers

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumwHelpers.Code

open SpinelSem

/-- `def __enumw_map(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_map» (call : Callee) : RubyM Value := do
  let _ ← assign "acc" (← arrLit [])
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "acc") "<<" [← yieldM [← var "x"]]
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_map_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_map».body = «__enumw_map» call := by
  simp only [EnumwHelpers.«__enumw_map», «__enumw_map», denote_unfold] <;> rfl

/-- `def __enumw_select(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_select» (call : Callee) : RubyM Value := do
  let _ ← assign "acc" (← arrLit [])
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    if (← yieldM [← var "x"]).truthy then
      dispatch call (← var "acc") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_select_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_select».body = «__enumw_select» call := by
  simp only [EnumwHelpers.«__enumw_select», «__enumw_select», denote_unfold] <;> rfl

/-- `def __enumw_reject(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_reject» (call : Callee) : RubyM Value := do
  let _ ← assign "acc" (← arrLit [])
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    if (← yieldM [← var "x"]).truthy then
      pure .nil
    else
      dispatch call (← var "acc") "<<" [← var "x"]
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_reject_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_reject».body = «__enumw_reject» call := by
  simp only [EnumwHelpers.«__enumw_reject», «__enumw_reject», denote_unfold] <;> rfl

/-- `def __enumw_filter_map(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_filter_map» (call : Callee) : RubyM Value := do
  let _ ← assign "acc" (← arrLit [])
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "v"] (do
    let _ ← assign "v" (← yieldM [← var "x"])
    if (← var "v").truthy then
      dispatch call (← var "acc") "<<" [← var "v"]
    else
      pure .nil
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_filter_map_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_filter_map».body = «__enumw_filter_map» call := by
  simp only [EnumwHelpers.«__enumw_filter_map», «__enumw_filter_map», denote_unfold] <;> rfl

/-- `def __enumw_each_with_object(recv, memo)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `memo`）。 -/
def «__enumw_each_with_object» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    yieldM [← var "x", ← var "memo"]
  ))
  var "memo"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_each_with_object_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_each_with_object».body = «__enumw_each_with_object» call := by
  simp only [EnumwHelpers.«__enumw_each_with_object», «__enumw_each_with_object», denote_unfold] <;> rfl

/-- `def __enumw_inject0(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_inject0» (call : Callee) : RubyM Value := do
  let _ ← assign "first" (.bool true)
  let _ ← assign "acc" .nil
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    if (← var "first").truthy then
      let _ ← assign "acc" (← var "x")
      assign "first" (.bool false)
    else
      assign "acc" (← yieldM [← var "acc", ← var "x"])
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_inject0_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_inject0».body = «__enumw_inject0» call := by
  simp only [EnumwHelpers.«__enumw_inject0», «__enumw_inject0», denote_unfold] <;> rfl

/-- `def __enumw_inject1(recv, init)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `init`）。 -/
def «__enumw_inject1» (call : Callee) : RubyM Value := do
  let _ ← assign "acc" (← var "init")
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    assign "acc" (← yieldM [← var "acc", ← var "x"])
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_inject1_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_inject1».body = «__enumw_inject1» call := by
  simp only [EnumwHelpers.«__enumw_inject1», «__enumw_inject1», denote_unfold] <;> rfl

/-- `def __enumw_with_index(recv, off = 0)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `off`）。 -/
def «__enumw_with_index» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← var "off")
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    let _ ← yieldM [← var "x", ← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  ))
  var "recv"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_with_index_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_with_index».body = «__enumw_with_index» call := by
  simp only [EnumwHelpers.«__enumw_with_index», «__enumw_with_index», denote_unfold] <;> rfl

/-- `def __enumw_each_entry(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enumw_each_entry» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
    yieldM [← var "x"]
  ))
  var "recv"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enumw_each_entry_eq» (call : Callee) : denote call EnumwHelpers.«__enumw_each_entry».body = «__enumw_each_entry» call := by
  simp only [EnumwHelpers.«__enumw_each_entry», «__enumw_each_entry», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumwHelpers.Code
