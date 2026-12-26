-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/bankers_round.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BankersRound

open SpinelSem

/-- `def __sr_half(h)` -/
def «__sr_half» : MethodDef where
  name := "__sr_half"
  params := ["h"]
  body := (.seq (.ite (.isA (.var "h") "NilClass") (.ret (.sym "up")) .nil) (.seq (.assign "s" (.ite (.isA (.var "h") "Symbol") (.send (.var "h") "to_s" []) (.var "h"))) (.seq (.ite (.opCall .eq (.var "s") (.str "up")) (.ret (.sym "up")) .nil) (.seq (.ite (.opCall .eq (.var "s") (.str "even")) (.ret (.sym "even")) .nil) (.seq (.ite (.opCall .eq (.var "s") (.str "down")) (.ret (.sym "down")) .nil) (.seq (.ite (.andOp (.isA (.var "s") "String") (.send (.arr [(.str "up"), (.str "even"), (.str "down")]) "include?" [(.send (.var "s") "downcase" [])])) (.send .nil "%oom:round(half:) with a mode in upper case" []) .nil) (.raiseC "ArgumentError" (.interp [(.str "invalid rounding mode: "), (.var "h")]))))))))

/-- `def __sr_round_exact(x, digits, mode)` -/
def «__sr_round_exact» : MethodDef where
  name := "__sr_round_exact"
  params := ["x", "digits", "mode"]
  body := (.seq (.assign "up" (.send (.var "x") "round" [(.var "digits")])) (.seq (.assign "low" (.send (.var "x") "truncate" [(.var "digits")])) (.seq (.ite (.orOp (.orOp (.opCall .eq (.var "mode") (.sym "up")) (.opCall .eq (.var "up") (.var "low"))) (.opCall .ne (.opCall .sub (.var "x") (.var "low")) (.opCall .sub (.var "up") (.var "x")))) (.ret (.var "up")) .nil) (.seq (.ite (.opCall .eq (.var "mode") (.sym "down")) (.ret (.var "low")) .nil) (.ite (.send (.send (.opCall .div (.var "low") (.opCall .sub (.var "up") (.var "low"))) "to_i" []) "even?" []) (.var "low") (.var "up"))))))

/-- `def __sr_round_tens(x, digits, mode)` -/
def «__sr_round_tens» : MethodDef where
  name := "__sr_round_tens"
  params := ["x", "digits", "mode"]
  body := (.seq (.assign "low" (.send (.var "x") "truncate" [(.var "digits")])) (.seq (.assign "half" (.opCall .mul (.int (-5)) (.send (.int 10) "**" [(.opCall .sub (.send (.var "digits") "-@" []) (.int 1))]))) (.seq (.assign "rest" (.ite (.opCall .lt (.var "x") (.var "low")) (.opCall .sub (.var "x") (.var "low")) (.opCall .sub (.var "low") (.var "x")))) (.seq (.ite (.orOp (.opCall .gt (.var "rest") (.var "half")) (.andOp (.opCall .eq (.var "rest") (.var "half")) (.orOp (.opCall .eq (.var "mode") (.sym "down")) (.andOp (.opCall .eq (.var "mode") (.sym "even")) (.opCall .eq (.opCall .mod (.opCall .div (.var "low") (.var "half")) (.int 4)) (.int 0)))))) (.ret (.var "low")) .nil) (.send (.var "x") "round" [(.var "digits")])))))

/-- `def __sr_round_scaled(x, scale, mode)` -/
def «__sr_round_scaled» : MethodDef where
  name := "__sr_round_scaled"
  params := ["x", "scale", "mode"]
  body := (.seq (.assign "a" (.send (.var "x") "abs" [])) (.seq (.assign "whole" (.ite (.opCall .ge (.var "a") (.float 45035996273704960 (-1))) (.var "a") (.send (.send (.var "a") "floor" []) "to_f" []))) (.seq (.ite (.opCall .eq (.var "mode") (.sym "even")) (.seq (.assign "rest" (.opCall .mul (.opCall .sub (.var "a") (.var "whole")) (.var "scale"))) (.seq (.assign "f" (.ite (.opCall .ge (.var "rest") (.float 45035996273704960 (-1))) (.var "rest") (.send (.send (.var "rest") "floor" []) "to_f" []))) (.seq (.assign "u" (.opCall .add (.opCall .mul (.var "whole") (.var "scale")) (.var "f"))) (.seq (.assign "d" (.opCall .sub (.var "rest") (.var "f"))) (.seq (.assign "d" (.ite (.opCall .gt (.var "d") (.float 5 (-1))) (.float 10 (-1)) (.ite (.orOp (.opCall .eq (.var "d") (.float 5 (-1))) (.opCall .le (.opCall .div (.opCall .add (.var "u") (.float 5 (-1))) (.var "scale")) (.var "a"))) (.opCall .mod (.var "u") (.float 20 (-1))) (.float 0 (-1))))) (.assign "r" (.opCall .add (.opCall .mul (.var "whole") (.var "scale")) (.opCall .add (.var "f") (.var "d"))))))))) (.seq (.assign "r" (.opCall .mul (.var "a") (.var "scale"))) (.seq (.ite (.opCall .lt (.var "r") (.float 45035996273704960 (-1))) (.assign "r" (.send (.send (.var "r") "round" []) "to_f" [])) .nil) (.ite (.opCall .ge (.opCall .div (.opCall .sub (.var "r") (.float 5 (-1))) (.var "scale")) (.var "a")) (.assign "r" (.opCall .sub (.var "r") (.float 10 (-1)))) .nil)))) (.ite (.opCall .lt (.var "x") (.float 0 (-1))) (.send (.var "r") "-@" []) (.var "r")))))

/-- `def __sr_round_float(x, digits, mode)` -/
def «__sr_round_float» : MethodDef where
  name := "__sr_round_float"
  params := ["x", "digits", "mode"]
  body := (.seq (.ite (.andOp (.andOp (.send (.var "x") "infinite?" []) (.opCall .eq (.var "mode") (.sym "even"))) (.opCall .eq (.var "digits") (.int 0))) (.ret (.send (.opCall .sub (.var "x") (.var "x")) "to_i" [])) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.opCall .eq (.var "mode") (.sym "up")) (.send (.var "x") "nan?" [])) (.send (.var "x") "infinite?" [])) (.opCall .eq (.var "x") (.float 0 (-1)))) (.ret (.send (.var "x") "round" [(.var "digits")])) .nil) (.seq (.ite (.opCall .lt (.var "digits") (.int 0)) (.ret (.call "__sr_round_exact" [(.send (.var "x") "to_i" []), (.var "digits"), (.var "mode")])) .nil) (.seq (.ite (.opCall .eq (.var "digits") (.int 0)) (.ret (.send (.call "__sr_round_scaled" [(.var "x"), (.float 10 (-1)), (.var "mode")]) "to_i" [])) .nil) (.seq (.assign "e" (.send (.arr [(.send .nil "%math" [(.str "frexp"), (.var "x")]), (.send .nil "%math" [(.str "%frexp_exp"), (.var "x")])]) "[]" [(.int 1)])) (.seq (.ite (.opCall .ge (.var "digits") (.opCall .sub (.int 17) (.ite (.opCall .gt (.var "e") (.int 0)) (.opCall .div (.var "e") (.int 4)) (.opCall .sub (.send (.opCall .div (.send (.var "e") "-@" []) (.int 3)) "-@" []) (.int 1))))) (.ret (.var "x")) .nil) (.seq (.ite (.opCall .lt (.var "digits") (.send (.ite (.opCall .gt (.var "e") (.int 0)) (.opCall .add (.opCall .div (.var "e") (.int 3)) (.int 1)) (.send (.opCall .div (.send (.var "e") "-@" []) (.int 4)) "-@" [])) "-@" [])) (.ret (.float 0 (-1))) .nil) (.seq (.ite (.opCall .gt (.var "digits") (.int 14)) (.seq (.assign "t" (.opCall .mul (.send (.var "x") "abs" []) (.send (.float 20 (-1)) "**" [(.opCall .add (.var "digits") (.int 1))]))) (.seq (.ite (.opCall .eq (.opCall .mod (.var "t") (.float 20 (-1))) (.float 10 (-1))) .nil (.ret (.send (.var "x") "round" [(.var "digits")]))) (.seq (.ite (.opCall .ge (.opCall .mul (.var "t") (.send (.float 50 (-1)) "**" [(.var "digits")])) (.float 90071992547409920 (-1))) (.send .nil "%oom:Float#round of a tie with this many digits" []) .nil) (.seq (.ite (.andOp (.opCall .eq (.var "mode") (.sym "even")) (.opCall .eq (.opCall .mod (.var "t") (.float 40 (-1))) (.float 30 (-1)))) (.ret (.send (.var "x") "round" [(.var "digits")])) .nil) (.ret (.send (.var "x") "truncate" [(.var "digits")])))))) .nil) (.seq (.assign "s" (.send (.float 100 (-1)) "**" [(.var "digits")])) (.opCall .div (.call "__sr_round_scaled" [(.var "x"), (.var "s"), (.var "mode")]) (.var "s")))))))))))

/-- `def __sr_wide_float(d)` -/
def «__sr_wide_float» : MethodDef where
  name := "__sr_wide_float"
  params := ["d"]
  body := (.seq (.masgn [(.var "head"), (.var "e")] [(.send (.send (.send (.var "d") "abs" []) "to_s" []) "split" [(.str "e+")])]) (.seq (.assign "n" (.send (.send (.send (.var "head") "delete" [(.str ".")]) "ljust" [(.int 17), (.str "0")]) "to_i" [])) (.seq (.assign "e" (.send (.var "e") "to_i" [])) (.seq (.assign "unit" (.int 10000000)) (.seq (.assign "q" (.opCall .div (.var "n") (.var "unit"))) (.seq (.assign "rest" (.opCall .mul (.opCall .mod (.var "n") (.var "unit")) (.int 2))) (.seq (.ite (.opCall .lt (.opCall .mul (.send (.opCall .sub (.var "rest") (.var "unit")) "abs" []) (.int 1000)) (.var "unit")) (.send .nil "%oom:the digits of a Float close to a tie" []) .nil) (.seq (.ite (.opCall .gt (.var "rest") (.var "unit")) (.assign "q" (.opCall .add (.var "q") (.int 1))) .nil) (.seq (.ite (.opCall .eq (.var "q") (.int 10000000000)) (.assign "e" (.opCall .add (.var "e") (.int 1))) .nil) (.seq (.assign "tail" (.send (.send (.send (.var "q") "to_s" []) "[]" [(.int 1), (.int 9)]) "sub" [(.send (.str "0+\\z") "%regexp" [(.int 0)]), (.str "")])) (.interp [(.ite (.opCall .lt (.var "d") (.int 0)) (.str "-") (.str "")), (.send (.send (.var "q") "to_s" []) "[]" [(.int 0), (.int 1)]), (.ite (.send (.var "tail") "empty?" []) (.str "") (.str ".")), (.var "tail"), (.str "e+"), (.var "e")])))))))))))

/-- `def __sr_round_to(x, digits, h)` -/
def «__sr_round_to» : MethodDef where
  name := "__sr_round_to"
  params := ["x", "digits", "h"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.ret (.send (.var "x") "round" [(.var "digits")])) .nil) (.seq (.ite (.andOp (.isA (.var "x") "Rational") (.notOp (.isA (.var "digits") "Integer"))) (.seq (.rescue (.call "__sr_half" [(.var "h")]) [{ classes := [], var := none }] [(.send .nil "%oom:Rational#round(half:) with two wrong arguments" [])]) (.raiseC "TypeError" (.str "not an integer"))) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "digits") "Integer")) (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float"))) (.seq (.ite (.isA (.var "digits") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.opCall .eq (.var "digits") (.bool true)) (.opCall .eq (.var "digits") (.bool false))) (.isA (.var "digits") "String")) (.isA (.var "digits") "Symbol")) (.isA (.var "digits") "Array")) (.isA (.var "digits") "Hash")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.ite (.orOp (.opCall .eq (.var "digits") (.bool true)) (.opCall .eq (.var "digits") (.bool false))) (.var "digits") (.send .nil "%conv" [(.str "%class"), (.var "digits")])), (.str " into Integer")])) .nil) (.seq (.ite (.orOp (.isA (.var "digits") "Float") (.isA (.var "digits") "Rational")) .nil (.send .nil "%oom:round(half:) with digits that are not a number" [])) (.seq (.ite (.andOp (.isA (.var "digits") "Float") (.orOp (.send (.var "digits") "nan?" []) (.send (.var "digits") "infinite?" []))) (.raiseC "RangeError" (.interp [(.str "float "), (.ite (.send (.var "digits") "nan?" []) (.str "NaN") (.ite (.opCall .gt (.var "digits") (.int 0)) (.str "Inf") (.str "-Inf"))), (.str " out of range of integer")])) .nil) (.seq (.ite (.andOp (.isA (.var "digits") "Float") (.orOp (.opCall .ge (.var "digits") (.float 92233720368547758080 (-1))) (.opCall .lt (.var "digits") (.neg (.float 92233720368547758080 (-1)))))) (.raiseC "RangeError" (.interp [(.str "float "), (.call "__sr_wide_float" [(.var "digits")]), (.str " out of range of integer")])) .nil) (.assign "digits" (.send (.var "digits") "to_i" []))))))) .nil) (.seq (.ite (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.seq (.ite (.orOp (.opCall .gt (.var "digits") (.int 9223372036854775807)) (.opCall .lt (.var "digits") (.int (-9223372036854775808)))) (.raiseC "RangeError" (.str "bignum too big to convert into 'long'")) .nil) (.ite (.orOp (.opCall .gt (.var "digits") (.int 2147483647)) (.opCall .lt (.var "digits") (.int (-2147483648)))) (.raiseC "RangeError" (.interp [(.str "integer "), (.var "digits"), (.str " too "), (.ite (.opCall .gt (.var "digits") (.int 0)) (.str "big") (.str "small")), (.str " to convert to 'int'")])) .nil)) .nil) (.seq (.ite (.orOp (.isA (.var "x") "Integer") (.andOp (.isA (.var "x") "Rational") (.orOp (.opCall .ge (.var "digits") (.int 0)) (.opCall .lt (.var "digits") (.int (-19)))))) (.ret (.call "__sr_round_exact" [(.var "x"), (.var "digits"), (.call "__sr_half" [(.var "h")])])) .nil) (.seq (.ite (.isA (.var "x") "Rational") (.ret (.call "__sr_round_tens" [(.var "x"), (.var "digits"), (.call "__sr_half" [(.var "h")])])) .nil) (.seq (.ite (.isA (.var "x") "Float") (.ret (.call "__sr_round_float" [(.var "x"), (.var "digits"), (.call "__sr_half" [(.var "h")])])) .nil) (.send .nil "%oom:round(half:) of this class" []))))))))

/-- `def settle(amount)` -/
def «settle» : MethodDef where
  name := "settle"
  params := ["amount"]
  body := (.call "__sr_round_to" [(.var "amount"), (.int (-2)), (.sym "even")])

/-- `tests/programs/bankers_round.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_half»,
  .defn «__sr_round_exact»,
  .defn «__sr_round_tens»,
  .defn «__sr_round_scaled»,
  .defn «__sr_round_float»,
  .defn «__sr_wide_float»,
  .defn «__sr_round_to»,
  .defn «settle»,
  .expr (.pOut [(.call "settle" [(.int 250)]), (.call "settle" [(.int 350)]), (.call "settle" [(.int 251)]), (.call "settle" [(.int (-250))]), (.call "settle" [(.int (-349))])])]

end SpinelSem.FromRuby.BankersRound

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BankersRound.Code

open SpinelSem

/-- `def __sr_half(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «__sr_half» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "h")).truthy then (do
      returnM (← symLit "up")
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← (if (← isAM "Symbol" (← var "h")).truthy then (do dispatch call (← var "h") "to_s" []) else (do var "h")))
  let _ ← if (← binopM call .eq (← var "s") (← strLit "up")).truthy then (do
      returnM (← symLit "up")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "s") (← strLit "even")).truthy then (do
      returnM (← symLit "even")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "s") (← strLit "down")).truthy then (do
      returnM (← symLit "down")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "String" (← var "s")) (do dispatch call (← arrLit [← strLit "up", ← strLit "even", ← strLit "down"]) "include?" [← dispatch call (← var "s") "downcase" []])).truthy then (do
      dispatch call .nil "%oom:round(half:) with a mode in upper case" []
    ) else (do
      pure .nil
    )
  raiseCM "ArgumentError" (← interp [← strLit "invalid rounding mode: ", ← var "h"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_half_eq» (call : Callee) : denote call BankersRound.«__sr_half».body = «__sr_half» call := by
  simp only [BankersRound.«__sr_half», «__sr_half», denote_unfold] <;> rfl

/-- `def __sr_round_exact(x, digits, mode)` を翻訳した Lean のコード（引数はローカル変数 `x`, `digits`, `mode`）。 -/
def «__sr_round_exact» (call : Callee) : RubyM Value := do
  let _ ← assign "up" (← dispatch call (← var "x") "round" [← var "digits"])
  let _ ← assign "low" (← dispatch call (← var "x") "truncate" [← var "digits"])
  let _ ← if (← orM (do orM (do binopM call .eq (← var "mode") (← symLit "up")) (do binopM call .eq (← var "up") (← var "low"))) (do binopM call .ne (← binopM call .sub (← var "x") (← var "low")) (← binopM call .sub (← var "up") (← var "x")))).truthy then (do
      returnM (← var "up")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "mode") (← symLit "down")).truthy then (do
      returnM (← var "low")
    ) else (do
      pure .nil
    )
  if (← dispatch call (← dispatch call (← binopM call .div (← var "low") (← binopM call .sub (← var "up") (← var "low"))) "to_i" []) "even?" []).truthy then
    var "low"
  else
    var "up"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_round_exact_eq» (call : Callee) : denote call BankersRound.«__sr_round_exact».body = «__sr_round_exact» call := by
  simp only [BankersRound.«__sr_round_exact», «__sr_round_exact», denote_unfold] <;> rfl

/-- `def __sr_round_tens(x, digits, mode)` を翻訳した Lean のコード（引数はローカル変数 `x`, `digits`, `mode`）。 -/
def «__sr_round_tens» (call : Callee) : RubyM Value := do
  let _ ← assign "low" (← dispatch call (← var "x") "truncate" [← var "digits"])
  let _ ← assign "half" (← binopM call .mul (← lit (-5)) (← dispatch call (← lit 10) "**" [← binopM call .sub (← dispatch call (← var "digits") "-@" []) (← lit 1)]))
  let _ ← assign "rest" (← (if (← binopM call .lt (← var "x") (← var "low")).truthy then (do binopM call .sub (← var "x") (← var "low")) else (do binopM call .sub (← var "low") (← var "x"))))
  let _ ← if (← orM (do binopM call .gt (← var "rest") (← var "half")) (do andM (do binopM call .eq (← var "rest") (← var "half")) (do orM (do binopM call .eq (← var "mode") (← symLit "down")) (do andM (do binopM call .eq (← var "mode") (← symLit "even")) (do binopM call .eq (← binopM call .mod (← binopM call .div (← var "low") (← var "half")) (← lit 4)) (← lit 0)))))).truthy then (do
      returnM (← var "low")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "round" [← var "digits"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_round_tens_eq» (call : Callee) : denote call BankersRound.«__sr_round_tens».body = «__sr_round_tens» call := by
  simp only [BankersRound.«__sr_round_tens», «__sr_round_tens», denote_unfold] <;> rfl

/-- `def __sr_round_scaled(x, scale, mode)` を翻訳した Lean のコード（引数はローカル変数 `x`, `scale`, `mode`）。 -/
def «__sr_round_scaled» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "x") "abs" [])
  let _ ← assign "whole" (← (if (← binopM call .ge (← var "a") (← floatLitM 45035996273704960 (-1))).truthy then (do var "a") else (do dispatch call (← dispatch call (← var "a") "floor" []) "to_f" [])))
  let _ ← if (← binopM call .eq (← var "mode") (← symLit "even")).truthy then (do
      let _ ← assign "rest" (← binopM call .mul (← binopM call .sub (← var "a") (← var "whole")) (← var "scale"))
      let _ ← assign "f" (← (if (← binopM call .ge (← var "rest") (← floatLitM 45035996273704960 (-1))).truthy then (do var "rest") else (do dispatch call (← dispatch call (← var "rest") "floor" []) "to_f" [])))
      let _ ← assign "u" (← binopM call .add (← binopM call .mul (← var "whole") (← var "scale")) (← var "f"))
      let _ ← assign "d" (← binopM call .sub (← var "rest") (← var "f"))
      let _ ← assign "d" (← (if (← binopM call .gt (← var "d") (← floatLitM 5 (-1))).truthy then (do floatLitM 10 (-1)) else (do (if (← orM (do binopM call .eq (← var "d") (← floatLitM 5 (-1))) (do binopM call .le (← binopM call .div (← binopM call .add (← var "u") (← floatLitM 5 (-1))) (← var "scale")) (← var "a"))).truthy then (do binopM call .mod (← var "u") (← floatLitM 20 (-1))) else (do floatLitM 0 (-1))))))
      assign "r" (← binopM call .add (← binopM call .mul (← var "whole") (← var "scale")) (← binopM call .add (← var "f") (← var "d")))
    ) else (do
      let _ ← assign "r" (← binopM call .mul (← var "a") (← var "scale"))
      let _ ← if (← binopM call .lt (← var "r") (← floatLitM 45035996273704960 (-1))).truthy then (do
          assign "r" (← dispatch call (← dispatch call (← var "r") "round" []) "to_f" [])
        ) else (do
          pure .nil
        )
      if (← binopM call .ge (← binopM call .div (← binopM call .sub (← var "r") (← floatLitM 5 (-1))) (← var "scale")) (← var "a")).truthy then
        assign "r" (← binopM call .sub (← var "r") (← floatLitM 10 (-1)))
      else
        pure .nil
    )
  if (← binopM call .lt (← var "x") (← floatLitM 0 (-1))).truthy then
    dispatch call (← var "r") "-@" []
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_round_scaled_eq» (call : Callee) : denote call BankersRound.«__sr_round_scaled».body = «__sr_round_scaled» call := by
  simp only [BankersRound.«__sr_round_scaled», «__sr_round_scaled», denote_unfold] <;> rfl

/-- `def __sr_round_float(x, digits, mode)` を翻訳した Lean のコード（引数はローカル変数 `x`, `digits`, `mode`）。 -/
def «__sr_round_float» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do dispatch call (← var "x") "infinite?" []) (do binopM call .eq (← var "mode") (← symLit "even"))) (do binopM call .eq (← var "digits") (← lit 0))).truthy then (do
      returnM (← dispatch call (← binopM call .sub (← var "x") (← var "x")) "to_i" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do binopM call .eq (← var "mode") (← symLit "up")) (do dispatch call (← var "x") "nan?" [])) (do dispatch call (← var "x") "infinite?" [])) (do binopM call .eq (← var "x") (← floatLitM 0 (-1)))).truthy then (do
      returnM (← dispatch call (← var "x") "round" [← var "digits"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← var "digits") (← lit 0)).truthy then (do
      returnM (← call "__sr_round_exact" [← dispatch call (← var "x") "to_i" [], ← var "digits", ← var "mode"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "digits") (← lit 0)).truthy then (do
      returnM (← dispatch call (← call "__sr_round_scaled" [← var "x", ← floatLitM 10 (-1), ← var "mode"]) "to_i" [])
    ) else (do
      pure .nil
    )
  let _ ← assign "e" (← dispatch call (← arrLit [← dispatch call .nil "%math" [← strLit "frexp", ← var "x"], ← dispatch call .nil "%math" [← strLit "%frexp_exp", ← var "x"]]) "[]" [← lit 1])
  let _ ← if (← binopM call .ge (← var "digits") (← binopM call .sub (← lit 17) (← (if (← binopM call .gt (← var "e") (← lit 0)).truthy then (do binopM call .div (← var "e") (← lit 4)) else (do binopM call .sub (← dispatch call (← binopM call .div (← dispatch call (← var "e") "-@" []) (← lit 3)) "-@" []) (← lit 1)))))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← var "digits") (← dispatch call (← (if (← binopM call .gt (← var "e") (← lit 0)).truthy then (do binopM call .add (← binopM call .div (← var "e") (← lit 3)) (← lit 1)) else (do dispatch call (← binopM call .div (← dispatch call (← var "e") "-@" []) (← lit 4)) "-@" []))) "-@" [])).truthy then (do
      returnM (← floatLitM 0 (-1))
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← var "digits") (← lit 14)).truthy then (do
      let _ ← assign "t" (← binopM call .mul (← dispatch call (← var "x") "abs" []) (← dispatch call (← floatLitM 20 (-1)) "**" [← binopM call .add (← var "digits") (← lit 1)]))
      let _ ← if (← binopM call .eq (← binopM call .mod (← var "t") (← floatLitM 20 (-1))) (← floatLitM 10 (-1))).truthy then (do
          pure .nil
        ) else (do
          returnM (← dispatch call (← var "x") "round" [← var "digits"])
        )
      let _ ← if (← binopM call .ge (← binopM call .mul (← var "t") (← dispatch call (← floatLitM 50 (-1)) "**" [← var "digits"])) (← floatLitM 90071992547409920 (-1))).truthy then (do
          dispatch call .nil "%oom:Float#round of a tie with this many digits" []
        ) else (do
          pure .nil
        )
      let _ ← if (← andM (do binopM call .eq (← var "mode") (← symLit "even")) (do binopM call .eq (← binopM call .mod (← var "t") (← floatLitM 40 (-1))) (← floatLitM 30 (-1)))).truthy then (do
          returnM (← dispatch call (← var "x") "round" [← var "digits"])
        ) else (do
          pure .nil
        )
      returnM (← dispatch call (← var "x") "truncate" [← var "digits"])
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← floatLitM 100 (-1)) "**" [← var "digits"])
  binopM call .div (← call "__sr_round_scaled" [← var "x", ← var "s", ← var "mode"]) (← var "s")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_round_float_eq» (call : Callee) : denote call BankersRound.«__sr_round_float».body = «__sr_round_float» call := by
  simp only [BankersRound.«__sr_round_float», «__sr_round_float», denote_unfold] <;> rfl

/-- `def __sr_wide_float(d)` を翻訳した Lean のコード（引数はローカル変数 `d`）。 -/
def «__sr_wide_float» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "head"), (.var "e")] [← dispatch call (← dispatch call (← dispatch call (← var "d") "abs" []) "to_s" []) "split" [← strLit "e+"]]
  let _ ← assign "n" (← dispatch call (← dispatch call (← dispatch call (← var "head") "delete" [← strLit "."]) "ljust" [← lit 17, ← strLit "0"]) "to_i" [])
  let _ ← assign "e" (← dispatch call (← var "e") "to_i" [])
  let _ ← assign "unit" (← lit 10000000)
  let _ ← assign "q" (← binopM call .div (← var "n") (← var "unit"))
  let _ ← assign "rest" (← binopM call .mul (← binopM call .mod (← var "n") (← var "unit")) (← lit 2))
  let _ ← if (← binopM call .lt (← binopM call .mul (← dispatch call (← binopM call .sub (← var "rest") (← var "unit")) "abs" []) (← lit 1000)) (← var "unit")).truthy then (do
      dispatch call .nil "%oom:the digits of a Float close to a tie" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← var "rest") (← var "unit")).truthy then (do
      assign "q" (← binopM call .add (← var "q") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "q") (← lit 10000000000)).truthy then (do
      assign "e" (← binopM call .add (← var "e") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← assign "tail" (← dispatch call (← dispatch call (← dispatch call (← var "q") "to_s" []) "[]" [← lit 1, ← lit 9]) "sub" [← dispatch call (← strLit "0+\\z") "%regexp" [← lit 0], ← strLit ""])
  interp [← (if (← binopM call .lt (← var "d") (← lit 0)).truthy then (do strLit "-") else (do strLit "")), ← dispatch call (← dispatch call (← var "q") "to_s" []) "[]" [← lit 0, ← lit 1], ← (if (← dispatch call (← var "tail") "empty?" []).truthy then (do strLit "") else (do strLit ".")), ← var "tail", ← strLit "e+", ← var "e"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_wide_float_eq» (call : Callee) : denote call BankersRound.«__sr_wide_float».body = «__sr_wide_float» call := by
  simp only [BankersRound.«__sr_wide_float», «__sr_wide_float», denote_unfold] <;> rfl

/-- `def __sr_round_to(x, digits, h)` を翻訳した Lean のコード（引数はローカル変数 `x`, `digits`, `h`）。 -/
def «__sr_round_to» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "round" [← var "digits"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Rational" (← var "x")) (do notM (← isAM "Integer" (← var "digits")))).truthy then (do
      let _ ← rescueM (do
        call "__sr_half" [← var "h"]
      ) [{ classes := [], var := none }] [
        (do
          dispatch call .nil "%oom:Rational#round(half:) with two wrong arguments" []
        )]
      raiseCM "TypeError" (← strLit "not an integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "Integer" (← var "digits"))) (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x")))).truthy then (do
      let _ ← if (← isAM "NilClass" (← var "digits")).truthy then (do
          raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
        ) else (do
          pure .nil
        )
      let _ ← if (← orM (do orM (do orM (do orM (do orM (do binopM call .eq (← var "digits") (.bool true)) (do binopM call .eq (← var "digits") (.bool false))) (do isAM "String" (← var "digits"))) (do isAM "Symbol" (← var "digits"))) (do isAM "Array" (← var "digits"))) (do isAM "Hash" (← var "digits"))).truthy then (do
          raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← (if (← orM (do binopM call .eq (← var "digits") (.bool true)) (do binopM call .eq (← var "digits") (.bool false))).truthy then (do var "digits") else (do dispatch call .nil "%conv" [← strLit "%class", ← var "digits"])), ← strLit " into Integer"])
        ) else (do
          pure .nil
        )
      let _ ← if (← orM (do isAM "Float" (← var "digits")) (do isAM "Rational" (← var "digits"))).truthy then (do
          pure .nil
        ) else (do
          dispatch call .nil "%oom:round(half:) with digits that are not a number" []
        )
      let _ ← if (← andM (do isAM "Float" (← var "digits")) (do orM (do dispatch call (← var "digits") "nan?" []) (do dispatch call (← var "digits") "infinite?" []))).truthy then (do
          raiseCM "RangeError" (← interp [← strLit "float ", ← (if (← dispatch call (← var "digits") "nan?" []).truthy then (do strLit "NaN") else (do (if (← binopM call .gt (← var "digits") (← lit 0)).truthy then (do strLit "Inf") else (do strLit "-Inf")))), ← strLit " out of range of integer"])
        ) else (do
          pure .nil
        )
      let _ ← if (← andM (do isAM "Float" (← var "digits")) (do orM (do binopM call .ge (← var "digits") (← floatLitM 92233720368547758080 (-1))) (do binopM call .lt (← var "digits") (← neg (← floatLitM 92233720368547758080 (-1)))))).truthy then (do
          raiseCM "RangeError" (← interp [← strLit "float ", ← call "__sr_wide_float" [← var "digits"], ← strLit " out of range of integer"])
        ) else (do
          pure .nil
        )
      assign "digits" (← dispatch call (← var "digits") "to_i" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))).truthy then (do
      let _ ← if (← orM (do binopM call .gt (← var "digits") (← lit 9223372036854775807)) (do binopM call .lt (← var "digits") (← lit (-9223372036854775808)))).truthy then (do
          raiseCM "RangeError" (← strLit "bignum too big to convert into 'long'")
        ) else (do
          pure .nil
        )
      if (← orM (do binopM call .gt (← var "digits") (← lit 2147483647)) (do binopM call .lt (← var "digits") (← lit (-2147483648)))).truthy then
        raiseCM "RangeError" (← interp [← strLit "integer ", ← var "digits", ← strLit " too ", ← (if (← binopM call .gt (← var "digits") (← lit 0)).truthy then (do strLit "big") else (do strLit "small")), ← strLit " to convert to 'int'"])
      else
        pure .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "Integer" (← var "x")) (do andM (do isAM "Rational" (← var "x")) (do orM (do binopM call .ge (← var "digits") (← lit 0)) (do binopM call .lt (← var "digits") (← lit (-19)))))).truthy then (do
      returnM (← call "__sr_round_exact" [← var "x", ← var "digits", ← call "__sr_half" [← var "h"]])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Rational" (← var "x")).truthy then (do
      returnM (← call "__sr_round_tens" [← var "x", ← var "digits", ← call "__sr_half" [← var "h"]])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Float" (← var "x")).truthy then (do
      returnM (← call "__sr_round_float" [← var "x", ← var "digits", ← call "__sr_half" [← var "h"]])
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:round(half:) of this class" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_round_to_eq» (call : Callee) : denote call BankersRound.«__sr_round_to».body = «__sr_round_to» call := by
  simp only [BankersRound.«__sr_round_to», «__sr_round_to», denote_unfold] <;> rfl

/-- `def settle(amount)` を翻訳した Lean のコード（引数はローカル変数 `amount`）。 -/
def «settle» (call : Callee) : RubyM Value := do
  call "__sr_round_to" [← var "amount", ← lit (-2), ← symLit "even"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «settle_eq» (call : Callee) : denote call BankersRound.«settle».body = «settle» call := by
  simp only [BankersRound.«settle», «settle», denote_unfold] <;> rfl

end SpinelSem.FromRuby.BankersRound.Code
