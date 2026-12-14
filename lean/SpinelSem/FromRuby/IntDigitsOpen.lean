-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_digits_open.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntDigitsOpen

open SpinelSem

/-- `class Integer` の `def digits(base = 10)` -/
def Integer.«digits» : MethodDef where
  name := "digits"
  params := ["base"]
  body := (.seq (.ite (.isA (.var "base") "Integer") .nil (.raiseC "TypeError" (.str "no implicit conversion into Integer"))) (.seq (.ite (.binop .lt (.var "base") (.int 0)) (.raiseC "ArgumentError" (.str "negative radix")) .nil) (.seq (.ite (.binop .lt (.var "base") (.int 2)) (.raiseC "ArgumentError" (.interp [(.str "invalid radix "), (.var "base")])) .nil) (.seq (.ite (.binop .lt .self (.int 0)) (.raiseC "Math::DomainError" (.str "out of domain")) .nil) (.seq (.ite (.binop .eq .self (.int 0)) (.ret (.arr [(.int 0)])) .nil) (.seq (.assign "result" (.arr [])) (.seq (.assign "n" .self) (.seq (.whileLoop (.binop .gt (.var "n") (.int 0)) (.seq (.send (.var "result") "<<" [(.binop .mod (.var "n") (.var "base"))]) (.assign "n" (.binop .div (.var "n") (.var "base"))))) (.var "result")))))))))
  defaults := [(.int 10)]

/-- `class Integer` の `def bit_length_r()` -/
def Integer.«bit_length_r» : MethodDef where
  name := "bit_length_r"
  params := []
  body := (.seq (.assign "n" (.ite (.binop .lt .self (.int 0)) (.send .self "~" []) .self)) (.seq (.assign "b" (.int 0)) (.seq (.whileLoop (.binop .ge (.var "n") (.int 65536)) (.seq (.assign "b" (.binop .add (.var "b") (.int 16))) (.assign "n" (.send (.var "n") ">>" [(.int 16)])))) (.seq (.ite (.binop .ge (.var "n") (.int 256)) (.seq (.assign "b" (.binop .add (.var "b") (.int 8))) (.assign "n" (.send (.var "n") ">>" [(.int 8)]))) .nil) (.seq (.ite (.binop .ge (.var "n") (.int 16)) (.seq (.assign "b" (.binop .add (.var "b") (.int 4))) (.assign "n" (.send (.var "n") ">>" [(.int 4)]))) .nil) (.seq (.ite (.binop .ge (.var "n") (.int 4)) (.seq (.assign "b" (.binop .add (.var "b") (.int 2))) (.assign "n" (.send (.var "n") ">>" [(.int 2)]))) .nil) (.seq (.ite (.binop .ge (.var "n") (.int 2)) (.seq (.assign "b" (.binop .add (.var "b") (.int 1))) (.assign "n" (.send (.var "n") ">>" [(.int 1)]))) .nil) (.binop .add (.var "b") (.var "n")))))))))

/-- `class Integer` の `def ceildiv_r(other)` -/
def Integer.«ceildiv_r» : MethodDef where
  name := "ceildiv_r"
  params := ["other"]
  body := (.ite (.isA (.var "other") "Integer") (.neg (.send .self "div" [(.neg (.var "other"))])) (.raiseC "TypeError" (.str "not an integer")))

/-- `class Integer` -/
def «Integer» : ClassDef where
  name := "Integer"
  members := [.defn Integer.«digits», .defn Integer.«bit_length_r», .defn Integer.«ceildiv_r»]

/-- `tests/programs/int_digits_open.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Integer»,
  .expr (.pOut [(.send (.int 1203) "digits" [])]),
  .expr (.pOut [(.send (.int 0) "digits" [])]),
  .expr (.pOut [(.send (.int 255) "digits" [(.int 16)])]),
  .expr (.pOut [(.send (.int 9223372036854775807) "digits" [(.int 1000)])]),
  .expr (.rescue (.send (.int (-5)) "digits" []) [{ classes := ["Math::DomainError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 5) "digits" [(.int 1)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.send (.int 0) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int 1) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int 255) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int 256) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int (-1)) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int (-256)) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int 9223372036854775807) "bit_length_r" [])]),
  .expr (.pOut [(.send (.int 7) "ceildiv_r" [(.int 2)])]),
  .expr (.pOut [(.send (.int (-7)) "ceildiv_r" [(.int 2)])]),
  .expr (.pOut [(.send (.int 7) "ceildiv_r" [(.int (-2))])]),
  .expr (.pOut [(.send (.int 6) "ceildiv_r" [(.int 3)])]),
  .expr (.rescue (.send (.int 7) "ceildiv_r" [(.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.IntDigitsOpen

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntDigitsOpen.Code

open SpinelSem

/-- `class Integer` の `def digits(base = 10)` を翻訳した Lean のコード。 -/
def Integer.«digits» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← var "base")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← strLit "no implicit conversion into Integer")
    )
  let _ ← if (← binop .lt (← var "base") (← lit 0)).truthy then (do
      raiseCM "ArgumentError" (← strLit "negative radix")
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .lt (← var "base") (← lit 2)).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid radix ", ← var "base"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .lt (← selfVal) (← lit 0)).truthy then (do
      raiseCM "Math::DomainError" (← strLit "out of domain")
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← selfVal) (← lit 0)).truthy then (do
      returnM (← arrLit [← lit 0])
    ) else (do
      pure .nil
    )
  let _ ← assign "result" (← arrLit [])
  let _ ← assign "n" (← selfVal)
  let _ ← whileM (do binop .gt (← var "n") (← lit 0)) (do
    let _ ← dispatch call (← var "result") "<<" [← binop .mod (← var "n") (← var "base")]
    assign "n" (← binop .div (← var "n") (← var "base"))
  )
  var "result"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«digits_eq» (call : Callee) : denote call IntDigitsOpen.Integer.«digits».body = Integer.«digits» call := by
  simp only [IntDigitsOpen.Integer.«digits», Integer.«digits», denote_unfold] <;> rfl

/-- `class Integer` の `def bit_length_r()` を翻訳した Lean のコード。 -/
def Integer.«bit_length_r» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← binop .lt (← selfVal) (← lit 0)).truthy then (do dispatch call (← selfVal) "~" []) else (do selfVal)))
  let _ ← assign "b" (← lit 0)
  let _ ← whileM (do binop .ge (← var "n") (← lit 65536)) (do
    let _ ← assign "b" (← binop .add (← var "b") (← lit 16))
    assign "n" (← dispatch call (← var "n") ">>" [← lit 16])
  )
  let _ ← if (← binop .ge (← var "n") (← lit 256)).truthy then (do
      let _ ← assign "b" (← binop .add (← var "b") (← lit 8))
      assign "n" (← dispatch call (← var "n") ">>" [← lit 8])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .ge (← var "n") (← lit 16)).truthy then (do
      let _ ← assign "b" (← binop .add (← var "b") (← lit 4))
      assign "n" (← dispatch call (← var "n") ">>" [← lit 4])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .ge (← var "n") (← lit 4)).truthy then (do
      let _ ← assign "b" (← binop .add (← var "b") (← lit 2))
      assign "n" (← dispatch call (← var "n") ">>" [← lit 2])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .ge (← var "n") (← lit 2)).truthy then (do
      let _ ← assign "b" (← binop .add (← var "b") (← lit 1))
      assign "n" (← dispatch call (← var "n") ">>" [← lit 1])
    ) else (do
      pure .nil
    )
  binop .add (← var "b") (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«bit_length_r_eq» (call : Callee) : denote call IntDigitsOpen.Integer.«bit_length_r».body = Integer.«bit_length_r» call := by
  simp only [IntDigitsOpen.Integer.«bit_length_r», Integer.«bit_length_r», denote_unfold] <;> rfl

/-- `class Integer` の `def ceildiv_r(other)` を翻訳した Lean のコード。 -/
def Integer.«ceildiv_r» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    neg (← dispatch call (← selfVal) "div" [← neg (← var "other")])
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«ceildiv_r_eq» (call : Callee) : denote call IntDigitsOpen.Integer.«ceildiv_r».body = Integer.«ceildiv_r» call := by
  simp only [IntDigitsOpen.Integer.«ceildiv_r», Integer.«ceildiv_r», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntDigitsOpen.Code
