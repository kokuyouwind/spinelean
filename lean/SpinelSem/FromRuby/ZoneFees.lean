-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/zone_fees.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ZoneFees

open SpinelSem

/-- `class Zone` -/
def «Zone» : ClassDef where
  name := "Zone"
  members := []

/-- `class Island < Zone` -/
def «Island» : ClassDef where
  name := "Island"
  members := []
  parent := some "Zone"

/-- `class Abroad` -/
def «Abroad» : ClassDef where
  name := "Abroad"
  members := []

/-- `def base(zone)` -/
def «base» : MethodDef where
  name := "base"
  params := ["zone"]
  body := (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Zone")]) (.var "zone")) (.const "Zone::BASE") (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Island")]) (.var "zone")) (.const "Island::BASE") (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Abroad")]) (.var "zone")) (.const "Abroad::BASE") (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "zone") "NilClass") (.isA (.var "zone") "Integer")) (.isA (.var "zone") "Float")) (.isA (.var "zone") "String")) (.isA (.var "zone") "Symbol")) (.raiseC "TypeError" (.interp [(.send (.var "zone") "inspect" []), (.str " is not a class/module")])) (.send .nil "%oom:a constant of a value that is not a class in this file" [])))))

/-- `def per_kilo(zone)` -/
def «per_kilo» : MethodDef where
  name := "per_kilo"
  params := ["zone"]
  body := (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Zone")]) (.var "zone")) (.const "Zone::PER_KG") (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Island")]) (.var "zone")) (.const "Zone::PER_KG") (.ite (.binop .eq (.send .nil "%conv" [(.str "%class_const"), (.str "Abroad")]) (.var "zone")) (.raiseC "NameError" (.str "uninitialized constant Abroad::PER_KG")) (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "zone") "NilClass") (.isA (.var "zone") "Integer")) (.isA (.var "zone") "Float")) (.isA (.var "zone") "String")) (.isA (.var "zone") "Symbol")) (.raiseC "TypeError" (.interp [(.send (.var "zone") "inspect" []), (.str " is not a class/module")])) (.send .nil "%oom:a constant of a value that is not a class in this file" [])))))

/-- `tests/programs/zone_fees.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Zone»,
  .expr (.seq (.constSet "$__sr_4___sr_3" (.arr [.nil])) (.seq (.constSet "$__sr_1" (.arr [.nil])) (.seq (.constSet "$__sr_2" (.arr [.nil])) (.send (.const "$__sr_4___sr_3") "[]=" [(.int 0), (.arr [(.int 500), (.int 120)])])))),
  .expr (.send (.const "$__sr_1") "[]=" [(.int 0), (.send (.send (.const "$__sr_4___sr_3") "[]" [(.int 0)]) "[]" [(.int 0)])]),
  .expr (.send (.const "$__sr_2") "[]=" [(.int 0), (.send (.send (.const "$__sr_4___sr_3") "[]" [(.int 0)]) "[]" [(.int 1)])]),
  .expr (.constSet "Zone::BASE" (.send (.const "$__sr_1") "[]" [(.int 0)])),
  .expr (.constSet "Zone::PER_KG" (.send (.const "$__sr_2") "[]" [(.int 0)])),
  .classDef «Island»,
  .expr (.constSet "Island::BASE" (.int 900)),
  .classDef «Abroad»,
  .expr (.constSet "Abroad::BASE" (.int 2000)),
  .defn «base»,
  .defn «per_kilo»,
  .expr (.pOut [(.binop .add (.call "base" [(.send .nil "%conv" [(.str "%class_const"), (.str "Zone")])]) (.binop .mul (.call "per_kilo" [(.send .nil "%conv" [(.str "%class_const"), (.str "Zone")])]) (.int 3)))]),
  .expr (.pOut [(.binop .add (.call "base" [(.send .nil "%conv" [(.str "%class_const"), (.str "Island")])]) (.binop .mul (.call "per_kilo" [(.send .nil "%conv" [(.str "%class_const"), (.str "Island")])]) (.int 3)))]),
  .expr (.rescue (.pOut [(.call "per_kilo" [(.send .nil "%conv" [(.str "%class_const"), (.str "Abroad")])])]) [{ classes := ["NameError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.pOut [(.raiseC "NameError" (.str "uninitialized constant Express"))]) [{ classes := ["NameError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ZoneFees

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ZoneFees.Code

open SpinelSem

/-- `def base(zone)` を翻訳した Lean のコード（引数はローカル変数 `zone`）。 -/
def «base» (call : Callee) : RubyM Value := do
  if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Zone"]) (← var "zone")).truthy then
    constM "Zone::BASE"
  else
    if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Island"]) (← var "zone")).truthy then
      constM "Island::BASE"
    else
      if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Abroad"]) (← var "zone")).truthy then
        constM "Abroad::BASE"
      else
        if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "zone")) (do isAM "Integer" (← var "zone"))) (do isAM "Float" (← var "zone"))) (do isAM "String" (← var "zone"))) (do isAM "Symbol" (← var "zone"))).truthy then
          raiseCM "TypeError" (← interp [← dispatch call (← var "zone") "inspect" [], ← strLit " is not a class/module"])
        else
          dispatch call .nil "%oom:a constant of a value that is not a class in this file" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «base_eq» (call : Callee) : denote call ZoneFees.«base».body = «base» call := by
  simp only [ZoneFees.«base», «base», denote_unfold] <;> rfl

/-- `def per_kilo(zone)` を翻訳した Lean のコード（引数はローカル変数 `zone`）。 -/
def «per_kilo» (call : Callee) : RubyM Value := do
  if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Zone"]) (← var "zone")).truthy then
    constM "Zone::PER_KG"
  else
    if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Island"]) (← var "zone")).truthy then
      constM "Zone::PER_KG"
    else
      if (← binop .eq (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Abroad"]) (← var "zone")).truthy then
        raiseCM "NameError" (← strLit "uninitialized constant Abroad::PER_KG")
      else
        if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "zone")) (do isAM "Integer" (← var "zone"))) (do isAM "Float" (← var "zone"))) (do isAM "String" (← var "zone"))) (do isAM "Symbol" (← var "zone"))).truthy then
          raiseCM "TypeError" (← interp [← dispatch call (← var "zone") "inspect" [], ← strLit " is not a class/module"])
        else
          dispatch call .nil "%oom:a constant of a value that is not a class in this file" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «per_kilo_eq» (call : Callee) : denote call ZoneFees.«per_kilo».body = «per_kilo» call := by
  simp only [ZoneFees.«per_kilo», «per_kilo», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ZoneFees.Code
