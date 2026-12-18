-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/pattern_area.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PatternArea

open SpinelSem

/-- `def area(shape)` -/
def «area» : MethodDef where
  name := "area"
  params := ["shape"]
  body := (.seq (.assign "%pm0" (.var "shape")) (.seq (.assign "%pdf1" (.bool false)) (.ite (.andOp (.andOp (.ite (.var "%pdf1") (.seq (.assign "%pd5" (.var "%pdc2")) (.bool true)) (.ite (.orOp (.isA (.var "%pm0") "Array") (.isA (.var "%pm0") "MatchData")) (.seq (.assign "%pdc2" (.send (.var "%pm0") "deconstruct" [])) (.seq (.assign "%pdf1" (.bool true)) (.seq (.assign "%pd5" (.var "%pdc2")) (.bool true)))) (.bool false))) (.ite (.isA (.var "%pd5") "Array") (.bool true) (.raiseC "TypeError" (.str "deconstruct must return Array")))) (.andOp (.binop .eq (.send (.var "%pd5") "length" []) (.int 2)) (.andOp (.seq (.assign "%pa6" (.send (.var "%pd5") "[]" [(.int 0)])) (.send (.sym "circle") "===" [(.var "%pa6")])) (.seq (.assign "r" (.send (.var "%pd5") "[]" [(.int 1)])) (.bool true))))) (.binop .mul (.binop .mul (.int 3) (.var "r")) (.var "r")) (.ite (.andOp (.andOp (.ite (.var "%pdf1") (.seq (.assign "%pd3" (.var "%pdc2")) (.bool true)) (.ite (.orOp (.isA (.var "%pm0") "Array") (.isA (.var "%pm0") "MatchData")) (.seq (.assign "%pdc2" (.send (.var "%pm0") "deconstruct" [])) (.seq (.assign "%pdf1" (.bool true)) (.seq (.assign "%pd3" (.var "%pdc2")) (.bool true)))) (.bool false))) (.ite (.isA (.var "%pd3") "Array") (.bool true) (.raiseC "TypeError" (.str "deconstruct must return Array")))) (.andOp (.binop .eq (.send (.var "%pd3") "length" []) (.int 3)) (.andOp (.seq (.assign "%pa4" (.send (.var "%pd3") "[]" [(.int 0)])) (.send (.sym "rect") "===" [(.var "%pa4")])) (.andOp (.seq (.assign "w" (.send (.var "%pd3") "[]" [(.int 1)])) (.bool true)) (.seq (.assign "h" (.send (.var "%pd3") "[]" [(.int 2)])) (.bool true)))))) (.binop .mul (.var "w") (.var "h")) (.int 0)))))

/-- `def quadrant(pt)` -/
def «quadrant» : MethodDef where
  name := "quadrant"
  params := ["pt"]
  body := (.seq (.assign "%pm7" (.var "pt")) (.ite (.orOp (.andOp (.ite (.orOp (.orOp (.isA (.var "%pm7") "Hash") (.isA (.var "%pm7") "MatchData")) (.isA (.var "%pm7") "Time")) (.seq (.assign "%ph14" (.send (.var "%pm7") "deconstruct_keys" [(.arr [(.sym "x"), (.sym "y")])])) (.ite (.isA (.var "%ph14") "Hash") (.bool true) (.raiseC "TypeError" (.str "deconstruct_keys must return Hash")))) (.bool false)) (.andOp (.send (.var "%ph14") "key?" [(.sym "x")]) (.andOp (.seq (.assign "%pa15" (.send (.var "%ph14") "[]" [(.sym "x")])) (.send (.int 0) "===" [(.var "%pa15")])) (.andOp (.send (.var "%ph14") "key?" [(.sym "y")]) (.seq (.assign "_" (.send (.var "%ph14") "[]" [(.sym "y")])) (.bool true)))))) (.andOp (.ite (.orOp (.orOp (.isA (.var "%pm7") "Hash") (.isA (.var "%pm7") "MatchData")) (.isA (.var "%pm7") "Time")) (.seq (.assign "%ph16" (.send (.var "%pm7") "deconstruct_keys" [(.arr [(.sym "x"), (.sym "y")])])) (.ite (.isA (.var "%ph16") "Hash") (.bool true) (.raiseC "TypeError" (.str "deconstruct_keys must return Hash")))) (.bool false)) (.andOp (.send (.var "%ph16") "key?" [(.sym "x")]) (.andOp (.seq (.assign "_" (.send (.var "%ph16") "[]" [(.sym "x")])) (.bool true)) (.andOp (.send (.var "%ph16") "key?" [(.sym "y")]) (.seq (.assign "%pa17" (.send (.var "%ph16") "[]" [(.sym "y")])) (.send (.int 0) "===" [(.var "%pa17")]))))))) (.int 0) (.ite (.andOp (.andOp (.ite (.orOp (.orOp (.isA (.var "%pm7") "Hash") (.isA (.var "%pm7") "MatchData")) (.isA (.var "%pm7") "Time")) (.seq (.assign "%ph11" (.send (.var "%pm7") "deconstruct_keys" [(.arr [(.sym "x"), (.sym "y")])])) (.ite (.isA (.var "%ph11") "Hash") (.bool true) (.raiseC "TypeError" (.str "deconstruct_keys must return Hash")))) (.bool false)) (.andOp (.send (.var "%ph11") "key?" [(.sym "x")]) (.andOp (.seq (.assign "%pa12" (.send (.var "%ph11") "[]" [(.sym "x")])) (.seq (.assign "x" (.var "%pa12")) (.bool true))) (.andOp (.send (.var "%ph11") "key?" [(.sym "y")]) (.seq (.assign "%pa13" (.send (.var "%ph11") "[]" [(.sym "y")])) (.seq (.assign "y" (.var "%pa13")) (.bool true))))))) (.binop .gt (.var "x") (.int 0))) (.ite (.binop .gt (.var "y") (.int 0)) (.int 1) (.int 4)) (.ite (.andOp (.ite (.orOp (.orOp (.isA (.var "%pm7") "Hash") (.isA (.var "%pm7") "MatchData")) (.isA (.var "%pm7") "Time")) (.seq (.assign "%ph8" (.send (.var "%pm7") "deconstruct_keys" [(.arr [(.sym "x"), (.sym "y")])])) (.ite (.isA (.var "%ph8") "Hash") (.bool true) (.raiseC "TypeError" (.str "deconstruct_keys must return Hash")))) (.bool false)) (.andOp (.send (.var "%ph8") "key?" [(.sym "x")]) (.andOp (.seq (.assign "%pa9" (.send (.var "%ph8") "[]" [(.sym "x")])) (.seq (.assign "x" (.var "%pa9")) (.bool true))) (.andOp (.send (.var "%ph8") "key?" [(.sym "y")]) (.seq (.assign "%pa10" (.send (.var "%ph8") "[]" [(.sym "y")])) (.seq (.assign "y" (.var "%pa10")) (.bool true))))))) (.ite (.binop .gt (.var "y") (.int 0)) (.int 2) (.int 3)) (.raiseC "NoMatchingPatternError" (.send (.var "%pm7") "inspect" []))))))

/-- `tests/programs/pattern_area.rb` のプログラム全体。 -/
def program : Program := [
  .defn «area»,
  .defn «quadrant»,
  .expr (.pOut [(.call "area" [(.arr [(.sym "circle"), (.int 2)])])]),
  .expr (.pOut [(.call "area" [(.arr [(.sym "rect"), (.int 3), (.int 4)])])]),
  .expr (.pOut [(.call "area" [(.arr [(.sym "tri"), (.int 1)])])]),
  .expr (.pOut [(.call "area" [(.int 5)])]),
  .expr (.pOut [(.call "quadrant" [(.hash [.nil, (.sym "x"), (.int 1), (.sym "y"), (.int 2)])])]),
  .expr (.pOut [(.call "quadrant" [(.hash [.nil, (.sym "x"), (.int (-1)), (.sym "y"), (.int 2)])])]),
  .expr (.pOut [(.call "quadrant" [(.hash [.nil, (.sym "x"), (.int (-1)), (.sym "y"), (.int (-2))])])]),
  .expr (.pOut [(.call "quadrant" [(.hash [.nil, (.sym "x"), (.int 3), (.sym "y"), (.int (-2))])])]),
  .expr (.pOut [(.call "quadrant" [(.hash [.nil, (.sym "x"), (.int 0), (.sym "y"), (.int 5)])])])]

end SpinelSem.FromRuby.PatternArea

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PatternArea.Code

open SpinelSem

/-- `def area(shape)` を翻訳した Lean のコード（引数はローカル変数 `shape`）。 -/
def «area» (call : Callee) : RubyM Value := do
  let _ ← assign "%pm0" (← var "shape")
  let _ ← assign "%pdf1" (.bool false)
  if (← andM (do andM (do (if (← var "%pdf1").truthy then (do (do let _ ← assign "%pd5" (← var "%pdc2"); pure (.bool true))) else (do (if (← orM (do isAM "Array" (← var "%pm0")) (do isAM "MatchData" (← var "%pm0"))).truthy then (do (do let _ ← assign "%pdc2" (← dispatch call (← var "%pm0") "deconstruct" []); let _ ← assign "%pdf1" (.bool true); let _ ← assign "%pd5" (← var "%pdc2"); pure (.bool true))) else (do pure (.bool false)))))) (do (if (← isAM "Array" (← var "%pd5")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct must return Array"))))) (do andM (do binop .eq (← dispatch call (← var "%pd5") "length" []) (← lit 2)) (do andM (do (do let _ ← assign "%pa6" (← dispatch call (← var "%pd5") "[]" [← lit 0]); dispatch call (← symLit "circle") "===" [← var "%pa6"])) (do (do let _ ← assign "r" (← dispatch call (← var "%pd5") "[]" [← lit 1]); pure (.bool true)))))).truthy then
    binop .mul (← binop .mul (← lit 3) (← var "r")) (← var "r")
  else
    if (← andM (do andM (do (if (← var "%pdf1").truthy then (do (do let _ ← assign "%pd3" (← var "%pdc2"); pure (.bool true))) else (do (if (← orM (do isAM "Array" (← var "%pm0")) (do isAM "MatchData" (← var "%pm0"))).truthy then (do (do let _ ← assign "%pdc2" (← dispatch call (← var "%pm0") "deconstruct" []); let _ ← assign "%pdf1" (.bool true); let _ ← assign "%pd3" (← var "%pdc2"); pure (.bool true))) else (do pure (.bool false)))))) (do (if (← isAM "Array" (← var "%pd3")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct must return Array"))))) (do andM (do binop .eq (← dispatch call (← var "%pd3") "length" []) (← lit 3)) (do andM (do (do let _ ← assign "%pa4" (← dispatch call (← var "%pd3") "[]" [← lit 0]); dispatch call (← symLit "rect") "===" [← var "%pa4"])) (do andM (do (do let _ ← assign "w" (← dispatch call (← var "%pd3") "[]" [← lit 1]); pure (.bool true))) (do (do let _ ← assign "h" (← dispatch call (← var "%pd3") "[]" [← lit 2]); pure (.bool true))))))).truthy then
      binop .mul (← var "w") (← var "h")
    else
      lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «area_eq» (call : Callee) : denote call PatternArea.«area».body = «area» call := by
  simp only [PatternArea.«area», «area», denote_unfold] <;> rfl

/-- `def quadrant(pt)` を翻訳した Lean のコード（引数はローカル変数 `pt`）。 -/
def «quadrant» (call : Callee) : RubyM Value := do
  let _ ← assign "%pm7" (← var "pt")
  if (← orM (do andM (do (if (← orM (do orM (do isAM "Hash" (← var "%pm7")) (do isAM "MatchData" (← var "%pm7"))) (do isAM "Time" (← var "%pm7"))).truthy then (do (do let _ ← assign "%ph14" (← dispatch call (← var "%pm7") "deconstruct_keys" [← arrLit [← symLit "x", ← symLit "y"]]); (if (← isAM "Hash" (← var "%ph14")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct_keys must return Hash"))))) else (do pure (.bool false)))) (do andM (do dispatch call (← var "%ph14") "key?" [← symLit "x"]) (do andM (do (do let _ ← assign "%pa15" (← dispatch call (← var "%ph14") "[]" [← symLit "x"]); dispatch call (← lit 0) "===" [← var "%pa15"])) (do andM (do dispatch call (← var "%ph14") "key?" [← symLit "y"]) (do (do let _ ← assign "_" (← dispatch call (← var "%ph14") "[]" [← symLit "y"]); pure (.bool true))))))) (do andM (do (if (← orM (do orM (do isAM "Hash" (← var "%pm7")) (do isAM "MatchData" (← var "%pm7"))) (do isAM "Time" (← var "%pm7"))).truthy then (do (do let _ ← assign "%ph16" (← dispatch call (← var "%pm7") "deconstruct_keys" [← arrLit [← symLit "x", ← symLit "y"]]); (if (← isAM "Hash" (← var "%ph16")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct_keys must return Hash"))))) else (do pure (.bool false)))) (do andM (do dispatch call (← var "%ph16") "key?" [← symLit "x"]) (do andM (do (do let _ ← assign "_" (← dispatch call (← var "%ph16") "[]" [← symLit "x"]); pure (.bool true))) (do andM (do dispatch call (← var "%ph16") "key?" [← symLit "y"]) (do (do let _ ← assign "%pa17" (← dispatch call (← var "%ph16") "[]" [← symLit "y"]); dispatch call (← lit 0) "===" [← var "%pa17"]))))))).truthy then
    lit 0
  else
    if (← andM (do andM (do (if (← orM (do orM (do isAM "Hash" (← var "%pm7")) (do isAM "MatchData" (← var "%pm7"))) (do isAM "Time" (← var "%pm7"))).truthy then (do (do let _ ← assign "%ph11" (← dispatch call (← var "%pm7") "deconstruct_keys" [← arrLit [← symLit "x", ← symLit "y"]]); (if (← isAM "Hash" (← var "%ph11")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct_keys must return Hash"))))) else (do pure (.bool false)))) (do andM (do dispatch call (← var "%ph11") "key?" [← symLit "x"]) (do andM (do (do let _ ← assign "%pa12" (← dispatch call (← var "%ph11") "[]" [← symLit "x"]); let _ ← assign "x" (← var "%pa12"); pure (.bool true))) (do andM (do dispatch call (← var "%ph11") "key?" [← symLit "y"]) (do (do let _ ← assign "%pa13" (← dispatch call (← var "%ph11") "[]" [← symLit "y"]); let _ ← assign "y" (← var "%pa13"); pure (.bool true))))))) (do binop .gt (← var "x") (← lit 0))).truthy then
      if (← binop .gt (← var "y") (← lit 0)).truthy then
        lit 1
      else
        lit 4
    else
      if (← andM (do (if (← orM (do orM (do isAM "Hash" (← var "%pm7")) (do isAM "MatchData" (← var "%pm7"))) (do isAM "Time" (← var "%pm7"))).truthy then (do (do let _ ← assign "%ph8" (← dispatch call (← var "%pm7") "deconstruct_keys" [← arrLit [← symLit "x", ← symLit "y"]]); (if (← isAM "Hash" (← var "%ph8")).truthy then (do pure (.bool true)) else (do raiseCM "TypeError" (← strLit "deconstruct_keys must return Hash"))))) else (do pure (.bool false)))) (do andM (do dispatch call (← var "%ph8") "key?" [← symLit "x"]) (do andM (do (do let _ ← assign "%pa9" (← dispatch call (← var "%ph8") "[]" [← symLit "x"]); let _ ← assign "x" (← var "%pa9"); pure (.bool true))) (do andM (do dispatch call (← var "%ph8") "key?" [← symLit "y"]) (do (do let _ ← assign "%pa10" (← dispatch call (← var "%ph8") "[]" [← symLit "y"]); let _ ← assign "y" (← var "%pa10"); pure (.bool true))))))).truthy then
        if (← binop .gt (← var "y") (← lit 0)).truthy then
          lit 2
        else
          lit 3
      else
        raiseCM "NoMatchingPatternError" (← dispatch call (← var "%pm7") "inspect" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quadrant_eq» (call : Callee) : denote call PatternArea.«quadrant».body = «quadrant» call := by
  simp only [PatternArea.«quadrant», «quadrant», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PatternArea.Code
