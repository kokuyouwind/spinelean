-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rate_card.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RateCard

open SpinelSem

/-- `def __sr_lookup_1(n)` -/
def «__sr_lookup_1» : MethodDef where
  name := "__sr_lookup_1"
  params := ["n"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "n") "NilClass") (.isA (.var "n") "Integer")) (.isA (.var "n") "Float")) (.isA (.var "n") "TrueClass")) (.isA (.var "n") "FalseClass")) (.isA (.var "n") "Array")) (.isA (.var "n") "Hash")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.ite (.isA (.var "n") "NilClass") (.str "nil") (.ite (.isA (.var "n") "TrueClass") (.str "true") (.ite (.isA (.var "n") "FalseClass") (.str "false") (.send .nil "%conv" [(.str "%class"), (.var "n")])))), (.str " into String")])) .nil) (.seq (.ite (.orOp (.isA (.var "n") "Symbol") (.isA (.var "n") "String")) .nil (.send .nil "%oom:a constant name with a value other than a Symbol or a String" [])) (.seq (.assign "s" (.send (.var "n") "to_s" [])) (.caseWhen (.send (.var "s") "to_sym" []) [[(.sym "BASE")], [(.sym "GIFT")], [(.sym "Rates::BASE")], [(.sym "Rates::GIFT")]] [(.const "Rates::BASE"), (.const "Rates::GIFT"), (.const "Rates::BASE"), (.const "Rates::GIFT"), (.seq (.assign "k" (.send (.var "s") "delete_prefix" [(.str "Rates::")])) (.seq (.ite (.andOp (.send (.var "s") "match?" [(.send (.str "\\ARates::[A-Z][A-Za-z0-9_]*\\z") "%regexp" [(.int 0)])]) (.notOp (.send (.str " ROTINOM_NOITAVITCA_SMEGYBUR nixiMrotinoM rotinoM gifnoCbR ATAD ") "include?" [(.interp [(.str " "), (.send (.var "k") "reverse" []), (.str " ")])]))) (.raiseC "NameError" (.interp [(.str "uninitialized constant Rates::"), (.var "k")])) .nil) (.seq (.ite (.orOp (.orOp (.send (.var "s") "include?" [(.str ":")]) (.notOp (.send (.var "s") "ascii_only?" []))) (.send (.send (.var "s") "downcase" []) "include?" [(.str "__sr_")])) (.send .nil "%oom:looking up a constant by a path that is not in this file" []) .nil) (.seq (.ite (.send (.var "s") "match?" [(.send (.str "\\A[A-Z][A-Za-z0-9_]*\\z") "%regexp" [(.int 0)])]) .nil (.raiseC "NameError" (.interp [(.str "wrong constant name "), (.var "s")]))) (.seq (.assign "k" (.var "s")) (.seq (.ite (.orOp (.orOp (.send (.var "k") "start_with?" [(.str "RUBY")]) (.binop .eq (.var "k") (.str "CROSS_COMPILING"))) (.send (.str " GNIDNIB_LEVELPOT TUODTS NIDTS RREDTS VNE VGRA FGRA OIgnirtS meG tsegguSxatnyS naeMuoYdiD thgilhgiHrorrE gninraW ezilamroNedocinU dohteMdnuobnU ssalCeurT tnioPecarT emiT puorGdaerhT daerhT lobmyS tcurtS gnirtS eueuQdeziS langiS teS MVybuR ybuR pxegeR tnemenifeR lanoitaR egnaR modnaR rotcaR eueuQ ssecorP corP emanhtaP ecapStcejbO tcejbO ciremuN ssalCliN xetuM eludoM dohteM htaM ataDhctaM lahsraM lenreK regetnI OI hsaH CG taolF tseTeliF eliF rebiF ssalCeslaF onrrE rotaremunE elbaremunE gnidocnE riD ataD elbairaVnoitidnoC xelpmoC elbarapmoC ssalC gnidniB tcejbOcisaB yarrA rorrEnoisiviDoreZ rorrEworhTthguacnU rorrEepyT rorrEdaerhT rorrEkcatSmetsyS tixEmetsyS rorrEllaCmetsyS rorrExatnyS noitaretIpotS rorrEdradnatS noitpecxElangiS rorrEytiruceS rorrEtpircS rorrEemitnuR rorrEpxegeR rorrEegnaR rorrEdetnemelpmItoN rorrEdohteMoN rorrEyromeMoN rorrEyeKnrettaPgnihctaMoN rorrEnrettaPgnihctaMoN rorrEemaN rorrEpmuJlacoL rorrEdaoL rorrEyeK tpurretnI rorrExednI rorrEOI rorrEnezorF rorrEniamoDtaolF rorrErebiF noitpecxE rorrEgnidocnE rorrEFOE rorrEeueuQdesolC rorrEtnemugrA setaR ROTINOM_NOITAVITCA_SMEGYBUR nixiMrotinoM rotinoM gifnoCbR ATAD ") "include?" [(.interp [(.str " "), (.send (.var "k") "reverse" []), (.str " ")])])) (.send .nil "%oom:looking up a constant that may not be set yet" []) .nil) (.raiseC "NameError" (.interp [(.str "uninitialized constant Rates::"), (.var "k")]))))))))]))))

/-- `module Rates` -/
def «Rates» : ClassDef where
  name := "Rates"
  members := []
  isModule := true

/-- `def rate(name)` -/
def «rate» : MethodDef where
  name := "rate"
  params := ["name"]
  body := (.call "__sr_lookup_1" [(.var "name")])

/-- `def quote(name, count)` -/
def «quote» : MethodDef where
  name := "quote"
  params := ["name", "count"]
  body := (.arr [(.call "rate" [(.var "name")]), (.var "count")])

/-- `tests/programs/rate_card.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_lookup_1»,
  .classDef «Rates»,
  .expr (.constSet "Rates::BASE" (.int 100)),
  .expr (.constSet "Rates::GIFT" (.int 250)),
  .defn «rate»,
  .defn «quote»,
  .expr (.pOut [(.call "quote" [(.str "GIFT"), (.int 2)])]),
  .expr (.pOut [(.call "quote" [(.sym "BASE"), (.int 3)])])]

end SpinelSem.FromRuby.RateCard

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RateCard.Code

open SpinelSem

/-- `def __sr_lookup_1(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «__sr_lookup_1» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "n")) (do isAM "Integer" (← var "n"))) (do isAM "Float" (← var "n"))) (do isAM "TrueClass" (← var "n"))) (do isAM "FalseClass" (← var "n"))) (do isAM "Array" (← var "n"))) (do isAM "Hash" (← var "n"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← (if (← isAM "NilClass" (← var "n")).truthy then (do strLit "nil") else (do (if (← isAM "TrueClass" (← var "n")).truthy then (do strLit "true") else (do (if (← isAM "FalseClass" (← var "n")).truthy then (do strLit "false") else (do dispatch call .nil "%conv" [← strLit "%class", ← var "n"])))))), ← strLit " into String"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "Symbol" (← var "n")) (do isAM "String" (← var "n"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a constant name with a value other than a Symbol or a String" []
    )
  let _ ← assign "s" (← dispatch call (← var "n") "to_s" [])
  caseM (← dispatch call (← var "s") "to_sym" []) [[(.sym "BASE")], [(.sym "GIFT")], [(.sym "Rates::BASE")], [(.sym "Rates::GIFT")]] [
    (do
      constM "Rates::BASE"
    ),
    (do
      constM "Rates::GIFT"
    ),
    (do
      constM "Rates::BASE"
    ),
    (do
      constM "Rates::GIFT"
    ),
    (do
      let _ ← assign "k" (← dispatch call (← var "s") "delete_prefix" [← strLit "Rates::"])
      let _ ← if (← andM (do dispatch call (← var "s") "match?" [← dispatch call (← strLit "\\ARates::[A-Z][A-Za-z0-9_]*\\z") "%regexp" [← lit 0]]) (do notM (← dispatch call (← strLit " ROTINOM_NOITAVITCA_SMEGYBUR nixiMrotinoM rotinoM gifnoCbR ATAD ") "include?" [← interp [← strLit " ", ← dispatch call (← var "k") "reverse" [], ← strLit " "]]))).truthy then (do
          raiseCM "NameError" (← interp [← strLit "uninitialized constant Rates::", ← var "k"])
        ) else (do
          pure .nil
        )
      let _ ← if (← orM (do orM (do dispatch call (← var "s") "include?" [← strLit ":"]) (do notM (← dispatch call (← var "s") "ascii_only?" []))) (do dispatch call (← dispatch call (← var "s") "downcase" []) "include?" [← strLit "__sr_"])).truthy then (do
          dispatch call .nil "%oom:looking up a constant by a path that is not in this file" []
        ) else (do
          pure .nil
        )
      let _ ← if (← dispatch call (← var "s") "match?" [← dispatch call (← strLit "\\A[A-Z][A-Za-z0-9_]*\\z") "%regexp" [← lit 0]]).truthy then (do
          pure .nil
        ) else (do
          raiseCM "NameError" (← interp [← strLit "wrong constant name ", ← var "s"])
        )
      let _ ← assign "k" (← var "s")
      let _ ← if (← orM (do orM (do dispatch call (← var "k") "start_with?" [← strLit "RUBY"]) (do binop .eq (← var "k") (← strLit "CROSS_COMPILING"))) (do dispatch call (← strLit " GNIDNIB_LEVELPOT TUODTS NIDTS RREDTS VNE VGRA FGRA OIgnirtS meG tsegguSxatnyS naeMuoYdiD thgilhgiHrorrE gninraW ezilamroNedocinU dohteMdnuobnU ssalCeurT tnioPecarT emiT puorGdaerhT daerhT lobmyS tcurtS gnirtS eueuQdeziS langiS teS MVybuR ybuR pxegeR tnemenifeR lanoitaR egnaR modnaR rotcaR eueuQ ssecorP corP emanhtaP ecapStcejbO tcejbO ciremuN ssalCliN xetuM eludoM dohteM htaM ataDhctaM lahsraM lenreK regetnI OI hsaH CG taolF tseTeliF eliF rebiF ssalCeslaF onrrE rotaremunE elbaremunE gnidocnE riD ataD elbairaVnoitidnoC xelpmoC elbarapmoC ssalC gnidniB tcejbOcisaB yarrA rorrEnoisiviDoreZ rorrEworhTthguacnU rorrEepyT rorrEdaerhT rorrEkcatSmetsyS tixEmetsyS rorrEllaCmetsyS rorrExatnyS noitaretIpotS rorrEdradnatS noitpecxElangiS rorrEytiruceS rorrEtpircS rorrEemitnuR rorrEpxegeR rorrEegnaR rorrEdetnemelpmItoN rorrEdohteMoN rorrEyromeMoN rorrEyeKnrettaPgnihctaMoN rorrEnrettaPgnihctaMoN rorrEemaN rorrEpmuJlacoL rorrEdaoL rorrEyeK tpurretnI rorrExednI rorrEOI rorrEnezorF rorrEniamoDtaolF rorrErebiF noitpecxE rorrEgnidocnE rorrEFOE rorrEeueuQdesolC rorrEtnemugrA setaR ROTINOM_NOITAVITCA_SMEGYBUR nixiMrotinoM rotinoM gifnoCbR ATAD ") "include?" [← interp [← strLit " ", ← dispatch call (← var "k") "reverse" [], ← strLit " "]])).truthy then (do
          dispatch call .nil "%oom:looking up a constant that may not be set yet" []
        ) else (do
          pure .nil
        )
      raiseCM "NameError" (← interp [← strLit "uninitialized constant Rates::", ← var "k"])
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lookup_1_eq» (call : Callee) : denote call RateCard.«__sr_lookup_1».body = «__sr_lookup_1» call := by
  simp only [RateCard.«__sr_lookup_1», «__sr_lookup_1», denote_unfold] <;> rfl

/-- `def rate(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «rate» (call : Callee) : RubyM Value := do
  call "__sr_lookup_1" [← var "name"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rate_eq» (call : Callee) : denote call RateCard.«rate».body = «rate» call := by
  simp only [RateCard.«rate», «rate», denote_unfold] <;> rfl

/-- `def quote(name, count)` を翻訳した Lean のコード（引数はローカル変数 `name`, `count`）。 -/
def «quote» (call : Callee) : RubyM Value := do
  arrLit [← call "rate" [← var "name"], ← var "count"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quote_eq» (call : Callee) : denote call RateCard.«quote».body = «quote» call := by
  simp only [RateCard.«quote», «quote», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RateCard.Code
