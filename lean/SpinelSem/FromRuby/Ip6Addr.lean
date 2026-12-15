-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ip6_addr.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Ip6Addr

open SpinelSem

/-- `class Ip6Addr` の `def initialize(addr, mask_addr)` -/
def Ip6Addr.«initialize» : MethodDef where
  name := "initialize"
  params := ["addr", "mask_addr"]
  body := (.seq (.ivarSet "@addr" (.var "addr")) (.ivarSet "@mask_addr" (.var "mask_addr")))

/-- `class Ip6Addr` の `def set(addr)` -/
def Ip6Addr.«set» : MethodDef where
  name := "set"
  params := ["addr"]
  body := (.seq (.ite (.orOp (.binop .lt (.var "addr") (.int 0)) (.binop .gt (.var "addr") (.const "Ip6Addr::IN6MASK"))) (.raiseC "ArgumentError" (.interp [(.str "invalid address: "), (.var "addr")])) .nil) (.seq (.ivarSet "@addr" (.var "addr")) .self))

/-- `class Ip6Addr` の `def mask!(prefixlen)` -/
def Ip6Addr.«mask!» : MethodDef where
  name := "mask!"
  params := ["prefixlen"]
  body := (.seq (.ite (.orOp (.binop .lt (.var "prefixlen") (.int 0)) (.binop .gt (.var "prefixlen") (.int 128))) (.raiseC "ArgumentError" (.str "invalid length")) .nil) (.seq (.assign "masklen" (.binop .sub (.int 128) (.var "prefixlen"))) (.seq (.ivarSet "@mask_addr" (.send (.send (.const "Ip6Addr::IN6MASK") ">>" [(.var "masklen")]) "<<" [(.var "masklen")])) (.seq (.ivarSet "@addr" (.send (.send (.ivar "@addr") ">>" [(.var "masklen")]) "<<" [(.var "masklen")])) .self))))

/-- `class Ip6Addr` の `def mask(prefixlen)` -/
def Ip6Addr.«mask» : MethodDef where
  name := "mask"
  params := ["prefixlen"]
  body := (.send (.new "Ip6Addr" [(.ivar "@addr"), (.ivar "@mask_addr")]) "mask!" [(.var "prefixlen")])

/-- `class Ip6Addr` の `def to_i()` -/
def Ip6Addr.«to_i» : MethodDef where
  name := "to_i"
  params := []
  body := (.ivar "@addr")

/-- `class Ip6Addr` の `def begin_addr()` -/
def Ip6Addr.«begin_addr» : MethodDef where
  name := "begin_addr"
  params := []
  body := (.send (.ivar "@addr") "&" [(.ivar "@mask_addr")])

/-- `class Ip6Addr` の `def end_addr()` -/
def Ip6Addr.«end_addr» : MethodDef where
  name := "end_addr"
  params := []
  body := (.send (.ivar "@addr") "|" [(.send (.const "Ip6Addr::IN6MASK") "^" [(.ivar "@mask_addr")])])

/-- `class Ip6Addr` の `def include?(other)` -/
def Ip6Addr.«include?» : MethodDef where
  name := "include?"
  params := ["other"]
  body := (.andOp (.binop .le (.send .self "begin_addr" []) (.send (.var "other") "begin_addr" [])) (.binop .ge (.send .self "end_addr" []) (.send (.var "other") "end_addr" [])))

/-- `class Ip6Addr` の `def prefix()` -/
def Ip6Addr.«prefix» : MethodDef where
  name := "prefix"
  params := []
  body := (.seq (.assign "n" (.send (.const "Ip6Addr::IN6MASK") "^" [(.ivar "@mask_addr")])) (.seq (.assign "i" (.int 128)) (.seq (.whileLoop (.send (.var "n") "positive?" []) (.seq (.assign "n" (.send (.var "n") ">>" [(.int 1)])) (.assign "i" (.binop .sub (.var "i") (.int 1))))) (.var "i"))))

/-- `class Ip6Addr` の `def ipv4_mapped?()` -/
def Ip6Addr.«ipv4_mapped?» : MethodDef where
  name := "ipv4_mapped?"
  params := []
  body := (.binop .eq (.send (.ivar "@addr") ">>" [(.int 32)]) (.int 65535))

/-- `class Ip6Addr` の `def to_string()` -/
def Ip6Addr.«to_string» : MethodDef where
  name := "to_string"
  params := []
  body := (.send (.binop .mod (.str "%.32x") (.ivar "@addr")) "%fresh" [(.str "gsub"), (.send (.str ".{4}(?!$)") "%regexp" [(.int 0)]), (.str "\\&:")])

/-- `class Ip6Addr` -/
def «Ip6Addr» : ClassDef where
  name := "Ip6Addr"
  members := [.defn Ip6Addr.«initialize», .defn Ip6Addr.«set», .defn Ip6Addr.«mask!», .defn Ip6Addr.«mask», .defn Ip6Addr.«to_i», .defn Ip6Addr.«begin_addr», .defn Ip6Addr.«end_addr», .defn Ip6Addr.«include?», .defn Ip6Addr.«prefix», .defn Ip6Addr.«ipv4_mapped?», .defn Ip6Addr.«to_string»]

/-- `def ip6(addr)` -/
def «ip6» : MethodDef where
  name := "ip6"
  params := ["addr"]
  body := (.send (.new "Ip6Addr" [(.int 0), (.const "Ip6Addr::IN6MASK")]) "set" [(.var "addr")])

/-- `tests/programs/ip6_addr.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Ip6Addr»,
  .expr (.constSet "Ip6Addr::IN6MASK" (.int 340282366920938463463374607431768211455)),
  .defn «ip6»,
  .expr (.assign "net" (.send (.call "ip6" [(.int 42540766411282592856903984951653826561)]) "mask" [(.int 32)])),
  .expr (.pOut [(.send (.var "net") "to_string" [])]),
  .expr (.pOut [(.send (.var "net") "prefix" [])]),
  .expr (.pOut [(.send (.var "net") "include?" [(.call "ip6" [(.int 42540766490509546445348707916023070786)])])]),
  .expr (.pOut [(.send (.var "net") "include?" [(.call "ip6" [(.int 42540766490510755371168322545197776897)])])]),
  .expr (.pOut [(.send (.send (.call "ip6" [(.int 338288524927261089655330665308811484912)]) "mask" [(.int 10)]) "to_string" [])]),
  .expr (.pOut [(.send (.send (.call "ip6" [(.int 1)]) "mask" [(.int 0)]) "include?" [(.call "ip6" [(.const "Ip6Addr::IN6MASK")])])]),
  .expr (.pOut [(.send (.call "ip6" [(.int 281473913979137)]) "ipv4_mapped?" [])]),
  .expr (.pOut [(.send (.call "ip6" [(.int 281469619011841)]) "ipv4_mapped?" [])]),
  .expr (.pOut [(.send (.call "ip6" [(.int 281473913979137)]) "to_string" [])]),
  .expr (.pOut [(.send (.send (.call "ip6" [(.int 281473913979137)]) "mask" [(.int 96)]) "prefix" [])]),
  .expr (.rescue (.call "ip6" [(.binop .add (.const "Ip6Addr::IN6MASK") (.int 1))]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.call "ip6" [(.int 0)]) "mask" [(.int 129)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.Ip6Addr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Ip6Addr.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Ip6Addr` の `def initialize(addr, mask_addr)` を翻訳した Lean のコード。 -/
def Ip6Addr.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@addr" (← var "addr")
  ivarSet "@mask_addr" (← var "mask_addr")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«initialize_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«initialize».body = Ip6Addr.«initialize» call := by
  simp only [Ip6Addr.Ip6Addr.«initialize», Ip6Addr.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ip6Addr` の `def set(addr)` を翻訳した Lean のコード。 -/
def Ip6Addr.«set» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binop .lt (← var "addr") (← lit 0)) (do binop .gt (← var "addr") (← constM "Ip6Addr::IN6MASK"))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid address: ", ← var "addr"])
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@addr" (← var "addr")
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«set_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«set».body = Ip6Addr.«set» call := by
  simp only [Ip6Addr.Ip6Addr.«set», Ip6Addr.«set», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def mask!(prefixlen)` を翻訳した Lean のコード。 -/
def Ip6Addr.«mask!» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binop .lt (← var "prefixlen") (← lit 0)) (do binop .gt (← var "prefixlen") (← lit 128))).truthy then (do
      raiseCM "ArgumentError" (← strLit "invalid length")
    ) else (do
      pure .nil
    )
  let _ ← assign "masklen" (← binop .sub (← lit 128) (← var "prefixlen"))
  let _ ← ivarSet "@mask_addr" (← dispatch call (← dispatch call (← constM "Ip6Addr::IN6MASK") ">>" [← var "masklen"]) "<<" [← var "masklen"])
  let _ ← ivarSet "@addr" (← dispatch call (← dispatch call (← ivar "@addr") ">>" [← var "masklen"]) "<<" [← var "masklen"])
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«mask!_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«mask!».body = Ip6Addr.«mask!» call := by
  simp only [Ip6Addr.Ip6Addr.«mask!», Ip6Addr.«mask!», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def mask(prefixlen)` を翻訳した Lean のコード。 -/
def Ip6Addr.«mask» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Ip6Addr" [← ivar "@addr", ← ivar "@mask_addr"]) "mask!" [← var "prefixlen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«mask_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«mask».body = Ip6Addr.«mask» call := by
  simp only [Ip6Addr.Ip6Addr.«mask», Ip6Addr.«mask», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ip6Addr` の `def to_i()` を翻訳した Lean のコード。 -/
def Ip6Addr.«to_i» (call : Callee) : RubyM Value := do
  ivar "@addr"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«to_i_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«to_i».body = Ip6Addr.«to_i» call := by
  simp only [Ip6Addr.Ip6Addr.«to_i», Ip6Addr.«to_i», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def begin_addr()` を翻訳した Lean のコード。 -/
def Ip6Addr.«begin_addr» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@addr") "&" [← ivar "@mask_addr"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«begin_addr_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«begin_addr».body = Ip6Addr.«begin_addr» call := by
  simp only [Ip6Addr.Ip6Addr.«begin_addr», Ip6Addr.«begin_addr», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def end_addr()` を翻訳した Lean のコード。 -/
def Ip6Addr.«end_addr» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@addr") "|" [← dispatch call (← constM "Ip6Addr::IN6MASK") "^" [← ivar "@mask_addr"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«end_addr_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«end_addr».body = Ip6Addr.«end_addr» call := by
  simp only [Ip6Addr.Ip6Addr.«end_addr», Ip6Addr.«end_addr», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def include?(other)` を翻訳した Lean のコード。 -/
def Ip6Addr.«include?» (call : Callee) : RubyM Value := do
  andM (do binop .le (← dispatch call (← selfVal) "begin_addr" []) (← dispatch call (← var "other") "begin_addr" [])) (do binop .ge (← dispatch call (← selfVal) "end_addr" []) (← dispatch call (← var "other") "end_addr" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«include?_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«include?».body = Ip6Addr.«include?» call := by
  simp only [Ip6Addr.Ip6Addr.«include?», Ip6Addr.«include?», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def prefix()` を翻訳した Lean のコード。 -/
def Ip6Addr.«prefix» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← constM "Ip6Addr::IN6MASK") "^" [← ivar "@mask_addr"])
  let _ ← assign "i" (← lit 128)
  let _ ← whileM (do dispatch call (← var "n") "positive?" []) (do
    let _ ← assign "n" (← dispatch call (← var "n") ">>" [← lit 1])
    assign "i" (← binop .sub (← var "i") (← lit 1))
  )
  var "i"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«prefix_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«prefix».body = Ip6Addr.«prefix» call := by
  simp only [Ip6Addr.Ip6Addr.«prefix», Ip6Addr.«prefix», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def ipv4_mapped?()` を翻訳した Lean のコード。 -/
def Ip6Addr.«ipv4_mapped?» (call : Callee) : RubyM Value := do
  binop .eq (← dispatch call (← ivar "@addr") ">>" [← lit 32]) (← lit 65535)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«ipv4_mapped?_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«ipv4_mapped?».body = Ip6Addr.«ipv4_mapped?» call := by
  simp only [Ip6Addr.Ip6Addr.«ipv4_mapped?», Ip6Addr.«ipv4_mapped?», denote_unfold] <;> rfl

/-- `class Ip6Addr` の `def to_string()` を翻訳した Lean のコード。 -/
def Ip6Addr.«to_string» (call : Callee) : RubyM Value := do
  dispatch call (← binop .mod (← strLit "%.32x") (← ivar "@addr")) "%fresh" [← strLit "gsub", ← dispatch call (← strLit ".{4}(?!$)") "%regexp" [← lit 0], ← strLit "\\&:"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ip6Addr.«to_string_eq» (call : Callee) : denote call Ip6Addr.Ip6Addr.«to_string».body = Ip6Addr.«to_string» call := by
  simp only [Ip6Addr.Ip6Addr.«to_string», Ip6Addr.«to_string», denote_unfold] <;> rfl

/-- `def ip6(addr)` を翻訳した Lean のコード（引数はローカル変数 `addr`）。 -/
def «ip6» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Ip6Addr" [← lit 0, ← constM "Ip6Addr::IN6MASK"]) "set" [← var "addr"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ip6_eq» (call : Callee) : denote call Ip6Addr.«ip6».body = «ip6» call := by
  simp only [Ip6Addr.«ip6», «ip6», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Ip6Addr.Code
