-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ip4_addr.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Ip4Addr

open SpinelSem

/-- `class Ip4Addr` の `def initialize(addr, mask_addr)` -/
def Ip4Addr.«initialize» : MethodDef where
  name := "initialize"
  params := ["addr", "mask_addr"]
  body := (.seq (.ivarSet "@addr" (.var "addr")) (.ivarSet "@mask_addr" (.var "mask_addr")))

/-- `class Ip4Addr` の `def set(addr)` -/
def Ip4Addr.«set» : MethodDef where
  name := "set"
  params := ["addr"]
  body := (.seq (.ite (.orOp (.binop .lt (.var "addr") (.int 0)) (.binop .gt (.var "addr") (.const "Ip4Addr::IN4MASK"))) (.raiseC "ArgumentError" (.interp [(.str "invalid address: "), (.var "addr")])) .nil) (.seq (.ivarSet "@addr" (.var "addr")) .self))

/-- `class Ip4Addr` の `def mask!(prefixlen)` -/
def Ip4Addr.«mask!» : MethodDef where
  name := "mask!"
  params := ["prefixlen"]
  body := (.seq (.ite (.orOp (.binop .lt (.var "prefixlen") (.int 0)) (.binop .gt (.var "prefixlen") (.int 32))) (.raiseC "ArgumentError" (.str "invalid length")) .nil) (.seq (.assign "masklen" (.binop .sub (.int 32) (.var "prefixlen"))) (.seq (.ivarSet "@mask_addr" (.send (.send (.const "Ip4Addr::IN4MASK") ">>" [(.var "masklen")]) "<<" [(.var "masklen")])) (.seq (.ivarSet "@addr" (.send (.send (.ivar "@addr") ">>" [(.var "masklen")]) "<<" [(.var "masklen")])) .self))))

/-- `class Ip4Addr` の `def mask(prefixlen)` -/
def Ip4Addr.«mask» : MethodDef where
  name := "mask"
  params := ["prefixlen"]
  body := (.send (.new "Ip4Addr" [(.ivar "@addr"), (.ivar "@mask_addr")]) "mask!" [(.var "prefixlen")])

/-- `class Ip4Addr` の `def to_i()` -/
def Ip4Addr.«to_i» : MethodDef where
  name := "to_i"
  params := []
  body := (.ivar "@addr")

/-- `class Ip4Addr` の `def begin_addr()` -/
def Ip4Addr.«begin_addr» : MethodDef where
  name := "begin_addr"
  params := []
  body := (.send (.ivar "@addr") "&" [(.ivar "@mask_addr")])

/-- `class Ip4Addr` の `def end_addr()` -/
def Ip4Addr.«end_addr» : MethodDef where
  name := "end_addr"
  params := []
  body := (.send (.ivar "@addr") "|" [(.send (.const "Ip4Addr::IN4MASK") "^" [(.ivar "@mask_addr")])])

/-- `class Ip4Addr` の `def include?(other)` -/
def Ip4Addr.«include?» : MethodDef where
  name := "include?"
  params := ["other"]
  body := (.andOp (.binop .le (.send .self "begin_addr" []) (.send (.var "other") "begin_addr" [])) (.binop .ge (.send .self "end_addr" []) (.send (.var "other") "end_addr" [])))

/-- `class Ip4Addr` の `def prefix()` -/
def Ip4Addr.«prefix» : MethodDef where
  name := "prefix"
  params := []
  body := (.seq (.assign "n" (.send (.const "Ip4Addr::IN4MASK") "^" [(.ivar "@mask_addr")])) (.seq (.assign "i" (.int 32)) (.seq (.whileLoop (.send (.var "n") "positive?" []) (.seq (.assign "n" (.send (.var "n") ">>" [(.int 1)])) (.assign "i" (.binop .sub (.var "i") (.int 1))))) (.var "i"))))

/-- `class Ip4Addr` の `def to_string()` -/
def Ip4Addr.«to_string» : MethodDef where
  name := "to_string"
  params := []
  body := (.send (.sendBlock (.range (.int 0) (.int 3) false) "map" [] ["i"] ["i"] (.send (.send (.ivar "@addr") ">>" [(.binop .sub (.int 24) (.binop .mul (.int 8) (.var "i")))]) "&" [(.int 255)])) "join" [(.str ".")])

/-- `class Ip4Addr` -/
def «Ip4Addr» : ClassDef where
  name := "Ip4Addr"
  members := [.defn Ip4Addr.«initialize», .defn Ip4Addr.«set», .defn Ip4Addr.«mask!», .defn Ip4Addr.«mask», .defn Ip4Addr.«to_i», .defn Ip4Addr.«begin_addr», .defn Ip4Addr.«end_addr», .defn Ip4Addr.«include?», .defn Ip4Addr.«prefix», .defn Ip4Addr.«to_string»]

/-- `def ip4(addr)` -/
def «ip4» : MethodDef where
  name := "ip4"
  params := ["addr"]
  body := (.send (.new "Ip4Addr" [(.int 0), (.const "Ip4Addr::IN4MASK")]) "set" [(.var "addr")])

/-- `tests/programs/ip4_addr.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Ip4Addr»,
  .expr (.constSet "Ip4Addr::IN4MASK" (.int 4294967295)),
  .defn «ip4»,
  .expr (.assign "net" (.send (.call "ip4" [(.int 3232235811)]) "mask" [(.int 24)])),
  .expr (.pOut [(.send (.var "net") "to_string" [])]),
  .expr (.pOut [(.send (.var "net") "prefix" [])]),
  .expr (.pOut [(.send (.var "net") "include?" [(.call "ip4" [(.int 3232235876)])])]),
  .expr (.pOut [(.send (.var "net") "include?" [(.call "ip4" [(.int 3232236132)])])]),
  .expr (.pOut [(.send (.send (.call "ip4" [(.int 167838211)]) "mask" [(.int 8)]) "to_string" [])]),
  .expr (.pOut [(.send (.send (.call "ip4" [(.int 167838211)]) "mask" [(.int 0)]) "include?" [(.call "ip4" [(.int 4294967295)])])]),
  .expr (.pOut [(.send (.call "ip4" [(.int 167838211)]) "to_string" [])]),
  .expr (.rescue (.call "ip4" [(.int 4294967296)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.Ip4Addr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Ip4Addr.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Ip4Addr` の `def initialize(addr, mask_addr)` を翻訳した Lean のコード。 -/
def Ip4Addr.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@addr" (← var "addr")
  ivarSet "@mask_addr" (← var "mask_addr")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«initialize_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«initialize».body = Ip4Addr.«initialize» call := by
  simp only [Ip4Addr.Ip4Addr.«initialize», Ip4Addr.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ip4Addr` の `def set(addr)` を翻訳した Lean のコード。 -/
def Ip4Addr.«set» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binop .lt (← var "addr") (← lit 0)) (do binop .gt (← var "addr") (← constM "Ip4Addr::IN4MASK"))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid address: ", ← var "addr"])
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@addr" (← var "addr")
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«set_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«set».body = Ip4Addr.«set» call := by
  simp only [Ip4Addr.Ip4Addr.«set», Ip4Addr.«set», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def mask!(prefixlen)` を翻訳した Lean のコード。 -/
def Ip4Addr.«mask!» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binop .lt (← var "prefixlen") (← lit 0)) (do binop .gt (← var "prefixlen") (← lit 32))).truthy then (do
      raiseCM "ArgumentError" (← strLit "invalid length")
    ) else (do
      pure .nil
    )
  let _ ← assign "masklen" (← binop .sub (← lit 32) (← var "prefixlen"))
  let _ ← ivarSet "@mask_addr" (← dispatch call (← dispatch call (← constM "Ip4Addr::IN4MASK") ">>" [← var "masklen"]) "<<" [← var "masklen"])
  let _ ← ivarSet "@addr" (← dispatch call (← dispatch call (← ivar "@addr") ">>" [← var "masklen"]) "<<" [← var "masklen"])
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«mask!_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«mask!».body = Ip4Addr.«mask!» call := by
  simp only [Ip4Addr.Ip4Addr.«mask!», Ip4Addr.«mask!», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def mask(prefixlen)` を翻訳した Lean のコード。 -/
def Ip4Addr.«mask» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Ip4Addr" [← ivar "@addr", ← ivar "@mask_addr"]) "mask!" [← var "prefixlen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«mask_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«mask».body = Ip4Addr.«mask» call := by
  simp only [Ip4Addr.Ip4Addr.«mask», Ip4Addr.«mask», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ip4Addr` の `def to_i()` を翻訳した Lean のコード。 -/
def Ip4Addr.«to_i» (call : Callee) : RubyM Value := do
  ivar "@addr"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«to_i_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«to_i».body = Ip4Addr.«to_i» call := by
  simp only [Ip4Addr.Ip4Addr.«to_i», Ip4Addr.«to_i», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def begin_addr()` を翻訳した Lean のコード。 -/
def Ip4Addr.«begin_addr» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@addr") "&" [← ivar "@mask_addr"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«begin_addr_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«begin_addr».body = Ip4Addr.«begin_addr» call := by
  simp only [Ip4Addr.Ip4Addr.«begin_addr», Ip4Addr.«begin_addr», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def end_addr()` を翻訳した Lean のコード。 -/
def Ip4Addr.«end_addr» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@addr") "|" [← dispatch call (← constM "Ip4Addr::IN4MASK") "^" [← ivar "@mask_addr"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«end_addr_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«end_addr».body = Ip4Addr.«end_addr» call := by
  simp only [Ip4Addr.Ip4Addr.«end_addr», Ip4Addr.«end_addr», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def include?(other)` を翻訳した Lean のコード。 -/
def Ip4Addr.«include?» (call : Callee) : RubyM Value := do
  andM (do binop .le (← dispatch call (← selfVal) "begin_addr" []) (← dispatch call (← var "other") "begin_addr" [])) (do binop .ge (← dispatch call (← selfVal) "end_addr" []) (← dispatch call (← var "other") "end_addr" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«include?_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«include?».body = Ip4Addr.«include?» call := by
  simp only [Ip4Addr.Ip4Addr.«include?», Ip4Addr.«include?», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def prefix()` を翻訳した Lean のコード。 -/
def Ip4Addr.«prefix» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← constM "Ip4Addr::IN4MASK") "^" [← ivar "@mask_addr"])
  let _ ← assign "i" (← lit 32)
  let _ ← whileM (do dispatch call (← var "n") "positive?" []) (do
    let _ ← assign "n" (← dispatch call (← var "n") ">>" [← lit 1])
    assign "i" (← binop .sub (← var "i") (← lit 1))
  )
  var "i"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«prefix_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«prefix».body = Ip4Addr.«prefix» call := by
  simp only [Ip4Addr.Ip4Addr.«prefix», Ip4Addr.«prefix», denote_unfold] <;> rfl

/-- `class Ip4Addr` の `def to_string()` を翻訳した Lean のコード。 -/
def Ip4Addr.«to_string» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← rangeM false (← lit 0) (← lit 3)) "map" [] (blockM ["i"] ["i"] (do
    dispatch call (← dispatch call (← ivar "@addr") ">>" [← binop .sub (← lit 24) (← binop .mul (← lit 8) (← var "i"))]) "&" [← lit 255]
  ))) "join" [← strLit "."]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip4Addr.«to_string_eq» (call : Callee) : denote call Ip4Addr.Ip4Addr.«to_string».body = Ip4Addr.«to_string» call := by
  simp only [Ip4Addr.Ip4Addr.«to_string», Ip4Addr.«to_string», denote_unfold] <;> rfl

/-- `def ip4(addr)` を翻訳した Lean のコード（引数はローカル変数 `addr`）。 -/
def «ip4» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Ip4Addr" [← lit 0, ← constM "Ip4Addr::IN4MASK"]) "set" [← var "addr"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ip4_eq» (call : Callee) : denote call Ip4Addr.«ip4».body = «ip4» call := by
  simp only [Ip4Addr.«ip4», «ip4», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Ip4Addr.Code
