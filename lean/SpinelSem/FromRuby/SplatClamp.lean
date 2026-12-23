-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/splat_clamp.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SplatClamp

open SpinelSem

/-- `def clamp(x, lo, hi)` -/
def «clamp» : MethodDef where
  name := "clamp"
  params := ["x", "lo", "hi"]
  body := (.ite (.binop .lt (.var "x") (.var "lo")) (.var "lo") (.ite (.binop .gt (.var "x") (.var "hi")) (.var "hi") (.var "x")))

/-- `def clamp_in(x, limits)` -/
def «clamp_in» : MethodDef where
  name := "clamp_in"
  params := ["x", "limits"]
  body := (.seq (.assign "__sr_1" (.send .nil "%conv" [(.str "Array"), (.var "limits")])) (.ite (.binop .eq (.send (.var "__sr_1") "size" []) (.int 0)) (.call "clamp" [(.var "x")]) (.ite (.binop .eq (.send (.var "__sr_1") "size" []) (.int 1)) (.call "clamp" [(.var "x"), (.send (.var "__sr_1") "[]" [(.int 0)])]) (.ite (.binop .eq (.send (.var "__sr_1") "size" []) (.int 2)) (.call "clamp" [(.var "x"), (.send (.var "__sr_1") "[]" [(.int 0)]), (.send (.var "__sr_1") "[]" [(.int 1)])]) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.binop .add (.send (.var "__sr_1") "size" []) (.int 1)), (.str ", expected 3)")]))))))

/-- `tests/programs/splat_clamp.rb` のプログラム全体。 -/
def program : Program := [
  .defn «clamp»,
  .defn «clamp_in»,
  .expr (.pOut [(.call "clamp_in" [(.int 15), (.arr [(.int 0), (.int 10)])])]),
  .expr (.pOut [(.call "clamp_in" [(.int (-3)), (.arr [(.int 0), (.int 10)])])]),
  .expr (.pOut [(.call "clamp_in" [(.int 7), (.arr [(.int 0), (.int 10)])])])]

end SpinelSem.FromRuby.SplatClamp

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SplatClamp.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def clamp(x, lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `x`, `lo`, `hi`）。 -/
def «clamp» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "x") (← var "lo")).truthy then
    var "lo"
  else
    if (← binop .gt (← var "x") (← var "hi")).truthy then
      var "hi"
    else
      var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clamp_eq» (call : Callee) : denote call SplatClamp.«clamp».body = «clamp» call := by
  simp only [SplatClamp.«clamp», «clamp», denote_unfold] <;> rfl

/-- `def clamp_in(x, limits)` を翻訳した Lean のコード（引数はローカル変数 `x`, `limits`）。 -/
def «clamp_in» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← dispatch call .nil "%conv" [← strLit "Array", ← var "limits"])
  if (← binop .eq (← dispatch call (← var "__sr_1") "size" []) (← lit 0)).truthy then
    call "clamp" [← var "x"]
  else
    if (← binop .eq (← dispatch call (← var "__sr_1") "size" []) (← lit 1)).truthy then
      call "clamp" [← var "x", ← dispatch call (← var "__sr_1") "[]" [← lit 0]]
    else
      if (← binop .eq (← dispatch call (← var "__sr_1") "size" []) (← lit 2)).truthy then
        call "clamp" [← var "x", ← dispatch call (← var "__sr_1") "[]" [← lit 0], ← dispatch call (← var "__sr_1") "[]" [← lit 1]]
      else
        raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← binop .add (← dispatch call (← var "__sr_1") "size" []) (← lit 1), ← strLit ", expected 3)"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clamp_in_eq» (call : Callee) : denote call SplatClamp.«clamp_in».body = «clamp_in» call := by
  simp only [SplatClamp.«clamp_in», «clamp_in», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SplatClamp.Code
