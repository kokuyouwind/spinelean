-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/volume_ceiling.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.VolumeCeiling

open SpinelSem

/-- `class Integer` -/
def «Integer» : ClassDef where
  name := "Integer"
  members := []

/-- `def __sr_Integer_c_capped(n)` -/
def «__sr_Integer_c_capped» : MethodDef where
  name := "__sr_Integer_c_capped"
  params := ["n"]
  body := (.ite (.binop .gt (.var "n") (.const "Integer__sr_k_CEILING")) (.const "Integer__sr_k_CEILING") (.var "n"))

/-- `def volume(n)` -/
def «volume» : MethodDef where
  name := "volume"
  params := ["n"]
  body := (.call "__sr_Integer_c_capped" [(.var "n")])

/-- `tests/programs/volume_ceiling.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Integer»,
  .expr (.constSet "Integer__sr_k_CEILING" (.int 100)),
  .defn «__sr_Integer_c_capped»,
  .defn «volume»,
  .expr (.puts [(.call "volume" [(.int 250)])]),
  .expr (.puts [(.call "volume" [(.int 7)])])]

end SpinelSem.FromRuby.VolumeCeiling

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.VolumeCeiling.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_Integer_c_capped(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «__sr_Integer_c_capped» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "n") (← constM "Integer__sr_k_CEILING")).truthy then
    constM "Integer__sr_k_CEILING"
  else
    var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Integer_c_capped_eq» (call : Callee) : denote call VolumeCeiling.«__sr_Integer_c_capped».body = «__sr_Integer_c_capped» call := by
  simp only [VolumeCeiling.«__sr_Integer_c_capped», «__sr_Integer_c_capped», denote_unfold] <;> rfl

/-- `def volume(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «volume» (call : Callee) : RubyM Value := do
  call "__sr_Integer_c_capped" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «volume_eq» (call : Callee) : denote call VolumeCeiling.«volume».body = «volume» call := by
  simp only [VolumeCeiling.«volume», «volume», denote_unfold] <;> rfl

end SpinelSem.FromRuby.VolumeCeiling.Code
