-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shelf_slots.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShelfSlots

open SpinelSem

/-- `def __sr_cv_own(x)` -/
def «__sr_cv_own» : MethodDef where
  name := "__sr_cv_own"
  params := ["x"]
  body := (.orOp (.isA (.var "x") "Slot") (.isA (.var "x") "Sticker"))

/-- `def __sr_cv_user(x)` -/
def «__sr_cv_user» : MethodDef where
  name := "__sr_cv_user"
  params := ["x"]
  body := (.orOp (.orOp (.isA (.var "x") "Slot") (.isA (.var "x") "Sticker")) (.isA (.var "x") "Pebble"))

/-- `def __sr_cv_none(x)` -/
def «__sr_cv_none» : MethodDef where
  name := "__sr_cv_none"
  params := ["x"]
  body := (.ite (.call "__sr_cv_own" [(.var "x")]) (.send .nil "%oom:a value with a conversion method" []) (.var "x"))

/-- `def __sr_cv_none_in(x)` -/
def «__sr_cv_none_in» : MethodDef where
  name := "__sr_cv_none_in"
  params := ["x"]
  body := (.seq (.call "__sr_cv_none" [(.var "x")]) (.seq (.ite (.isA (.var "x") "Array") (.sendBlock (.var "x") "each" [] ["e"] ["e"] (.call "__sr_cv_none_in" [(.var "e")])) (.ite (.isA (.var "x") "Hash") (.sendBlock (.var "x") "each" [] ["k", "e"] ["k", "e"] (.seq (.call "__sr_cv_none" [(.var "k")]) (.call "__sr_cv_none_in" [(.var "e")]))) .nil)) (.var "x")))

/-- `def __sr_cv_op1_1_0(r, x)` -/
def «__sr_cv_op1_1_0» : MethodDef where
  name := "__sr_cv_op1_1_0"
  params := ["r", "x"]
  body := (.seq (.ite (.isA (.var "r") "Array") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.call "__sr_cv_need_to_int" [(.var "x")]) (.var "x"))) .nil) (.seq (.ite (.isA (.var "r") "String") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.call "__sr_cv_need_to_int" [(.var "x")]) (.var "x"))) .nil) (.seq (.ite (.isA (.var "r") "Integer") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.call "__sr_cv_need_to_int" [(.var "x")]) (.var "x"))) .nil) (.seq (.ite (.isA (.var "r") "Hash") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "r") "Symbol") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.call "__sr_cv_need_to_int" [(.var "x")]) (.var "x"))) .nil) (.seq (.ite (.isA (.var "r") "Proc") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "r") "Struct") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.send .nil "%oom:a value with a conversion method" []) (.var "x"))) .nil) (.ite (.orOp (.orOp (.orOp (.orOp (.call "__sr_cv_user" [(.var "r")]) (.isA (.var "r") "Float")) (.isA (.var "r") "NilClass")) (.isA (.var "r") "TrueClass")) (.isA (.var "r") "FalseClass")) (.var "x") (.call "__sr_cv_none_in" [(.var "x")])))))))))

/-- `def __sr_cv_copy(r)` -/
def «__sr_cv_copy» : MethodDef where
  name := "__sr_cv_copy"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Hash") (.send (.var "r") "merge" [(.hash [.nil])]) (.var "r"))

/-- `def __sr_cv_merge_1_0(r, x)` -/
def «__sr_cv_merge_1_0» : MethodDef where
  name := "__sr_cv_merge_1_0"
  params := ["r", "x"]
  body := (.seq (.ite (.isA (.var "r") "Hash") (.ret (.call "__sr_cv_need_to_hash" [(.var "x")])) .nil) (.seq (.ite (.isA (.var "r") "Set") (.ret (.ite (.call "__sr_cv_user" [(.var "x")]) (.send .nil "%oom:a value with a conversion method" []) (.var "x"))) .nil) (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.call "__sr_cv_user" [(.var "r")]) (.isA (.var "r") "Integer")) (.isA (.var "r") "Float")) (.isA (.var "r") "String")) (.isA (.var "r") "Symbol")) (.isA (.var "r") "Array")) (.isA (.var "r") "NilClass")) (.isA (.var "r") "TrueClass")) (.isA (.var "r") "FalseClass")) (.var "x") (.call "__sr_cv_none_in" [(.var "x")]))))

/-- `def __sr_cv_need_to_int(x)` -/
def «__sr_cv_need_to_int» : MethodDef where
  name := "__sr_cv_need_to_int"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Integer") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "x") "Slot") (.seq (.assign "v" (.send (.var "x") "__sr_to_int" [])) (.seq (.ite (.isA (.var "v") "Integer") (.ret (.var "v")) .nil) (.raiseC "TypeError" (.interp [(.str "can't convert "), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str " to Integer ("), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str "#to_int gives "), (.send .nil "%conv" [(.str "%class"), (.var "v")]), (.str ")")])))) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.call "__sr_cv_user" [(.var "x")]) (.isA (.var "x") "String")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Array")) (.isA (.var "x") "Hash")) (.isA (.var "x") "Range")) (.isA (.var "x") "Proc")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str " into Integer")])) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "x") (.bool true)) (.opCall .eq (.var "x") (.bool false))) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.var "x"), (.str " into Integer")])) .nil) (.seq (.ite (.andOp (.isA (.var "x") "Float") (.opCall .lt (.send (.var "x") "abs" []) (.float 1 18))) (.ret (.send (.var "x") "to_i" [])) .nil) (.var "x"))))))

/-- `def __sr_cv_need_to_hash(x)` -/
def «__sr_cv_need_to_hash» : MethodDef where
  name := "__sr_cv_need_to_hash"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Hash") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "x") "Sticker") (.seq (.assign "v" (.send (.var "x") "__sr_to_hash" [])) (.seq (.ite (.isA (.var "v") "Hash") (.ret (.var "v")) .nil) (.raiseC "TypeError" (.interp [(.str "can't convert "), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str " to Hash ("), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str "#to_hash gives "), (.send .nil "%conv" [(.str "%class"), (.var "v")]), (.str ")")])))) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.call "__sr_cv_user" [(.var "x")]) (.isA (.var "x") "Integer")) (.isA (.var "x") "Float")) (.isA (.var "x") "String")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Array")) (.isA (.var "x") "Range")) (.isA (.var "x") "Proc")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.send .nil "%conv" [(.str "%class"), (.var "x")]), (.str " into Hash")])) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "x") (.bool true)) (.opCall .eq (.var "x") (.bool false))) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.var "x"), (.str " into Hash")])) .nil) (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion of nil into Hash")) .nil) (.var "x"))))))

/-- `class Slot` の `def initialize(number)` -/
def Slot.«initialize» : MethodDef where
  name := "initialize"
  params := ["number"]
  body := (.ivarSet "@number" (.var "number"))

/-- `class Slot` の `def __sr_to_int()` -/
def Slot.«__sr_to_int» : MethodDef where
  name := "__sr_to_int"
  params := []
  body := (.ivar "@number")

/-- `class Slot` -/
def «Slot» : ClassDef where
  name := "Slot"
  members := [.defn Slot.«initialize», .defn Slot.«__sr_to_int»]

/-- `class Sticker` の `def initialize(color)` -/
def Sticker.«initialize» : MethodDef where
  name := "initialize"
  params := ["color"]
  body := (.ivarSet "@color" (.var "color"))

/-- `class Sticker` の `def __sr_to_hash()` -/
def Sticker.«__sr_to_hash» : MethodDef where
  name := "__sr_to_hash"
  params := []
  body := (.hash [.nil, (.sym "color"), (.ivar "@color")])

/-- `class Sticker` -/
def «Sticker» : ClassDef where
  name := "Sticker"
  members := [.defn Sticker.«initialize», .defn Sticker.«__sr_to_hash»]

/-- `class Pebble` -/
def «Pebble» : ClassDef where
  name := "Pebble"
  members := []

/-- `def middle(left, center, right)` -/
def «middle» : MethodDef where
  name := "middle"
  params := ["left", "center", "right"]
  body := (.seq (.assign "__sr_1" (.arr [(.var "left"), (.var "center"), (.var "right")])) (.seq (.assign "__sr_2" (.new "Slot" [(.int 1)])) (.seq (.assign "__sr_2" (.call "__sr_cv_op1_1_0" [(.var "__sr_1"), (.var "__sr_2")])) (.send (.var "__sr_1") "[]" [(.var "__sr_2")]))))

/-- `def stickered(size, color)` -/
def «stickered» : MethodDef where
  name := "stickered"
  params := ["size", "color"]
  body := (.seq (.assign "__sr_3" (.hash [.nil, (.sym "size"), (.var "size"), (.sym "color"), (.str "none")])) (.seq (.assign "__sr_4" (.new "Sticker" [(.var "color")])) (.seq (.assign "__sr_3" (.call "__sr_cv_copy" [(.var "__sr_3")])) (.seq (.assign "__sr_4" (.call "__sr_cv_merge_1_0" [(.var "__sr_3"), (.var "__sr_4")])) (.send (.var "__sr_3") "merge" [(.var "__sr_4")])))))

/-- `def color_of(size, color)` -/
def «color_of» : MethodDef where
  name := "color_of"
  params := ["size", "color"]
  body := (.send (.call "stickered" [(.var "size"), (.var "color")]) "[]" [(.sym "color")])

/-- `def size_of(size, color)` -/
def «size_of» : MethodDef where
  name := "size_of"
  params := ["size", "color"]
  body := (.send (.call "stickered" [(.var "size"), (.var "color")]) "[]" [(.sym "size")])

/-- `def refusal(item)` -/
def «refusal» : MethodDef where
  name := "refusal"
  params := ["item"]
  body := (.rescue (.seq (.assign "__sr_5" (.arr [(.var "item")])) (.seq (.assign "__sr_6" (.send (.arr [(.new "Pebble" []), (.int 1)]) "first" [])) (.seq (.assign "__sr_6" (.call "__sr_cv_op1_1_0" [(.var "__sr_5"), (.var "__sr_6")])) (.send (.var "__sr_5") "[]" [(.var "__sr_6")])))) [{ classes := ["TypeError"], var := some (.var "e") }] [(.send (.var "e") "message" [])])

/-- `tests/programs/shelf_slots.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_cv_own»,
  .defn «__sr_cv_user»,
  .defn «__sr_cv_none»,
  .defn «__sr_cv_none_in»,
  .defn «__sr_cv_op1_1_0»,
  .defn «__sr_cv_copy»,
  .defn «__sr_cv_merge_1_0»,
  .defn «__sr_cv_need_to_int»,
  .defn «__sr_cv_need_to_hash»,
  .classDef «Slot»,
  .classDef «Sticker»,
  .classDef «Pebble»,
  .defn «middle»,
  .defn «stickered»,
  .defn «color_of»,
  .defn «size_of»,
  .defn «refusal»,
  .expr (.pOut [(.call "middle" [(.str "red"), (.str "green"), (.str "blue")]), (.call "color_of" [(.int 3), (.str "gold")]), (.call "size_of" [(.int 3), (.str "gold")])]),
  .expr (.puts [(.call "refusal" [(.str "red")])])]

end SpinelSem.FromRuby.ShelfSlots

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShelfSlots.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_cv_own(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_own» (call : Callee) : RubyM Value := do
  orM (do isAM "Slot" (← var "x")) (do isAM "Sticker" (← var "x"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_own_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_own».body = «__sr_cv_own» call := by
  simp only [ShelfSlots.«__sr_cv_own», «__sr_cv_own», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __sr_cv_user(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_user» (call : Callee) : RubyM Value := do
  orM (do orM (do isAM "Slot" (← var "x")) (do isAM "Sticker" (← var "x"))) (do isAM "Pebble" (← var "x"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_user_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_user».body = «__sr_cv_user» call := by
  simp only [ShelfSlots.«__sr_cv_user», «__sr_cv_user», denote_unfold] <;> rfl

/-- `def __sr_cv_none(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_none» (call : Callee) : RubyM Value := do
  if (← call "__sr_cv_own" [← var "x"]).truthy then
    dispatch call .nil "%oom:a value with a conversion method" []
  else
    var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_none_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_none».body = «__sr_cv_none» call := by
  simp only [ShelfSlots.«__sr_cv_none», «__sr_cv_none», denote_unfold] <;> rfl

/-- `def __sr_cv_none_in(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_none_in» (call : Callee) : RubyM Value := do
  let _ ← call "__sr_cv_none" [← var "x"]
  let _ ← if (← isAM "Array" (← var "x")).truthy then (do
      sendBlock call (← var "x") "each" [] (blockM ["e"] ["e"] (do
        call "__sr_cv_none_in" [← var "e"]
      ))
    ) else (do
      if (← isAM "Hash" (← var "x")).truthy then
        sendBlock call (← var "x") "each" [] (blockM ["k", "e"] ["k", "e"] (do
          let _ ← call "__sr_cv_none" [← var "k"]
          call "__sr_cv_none_in" [← var "e"]
        ))
      else
        pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_none_in_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_none_in».body = «__sr_cv_none_in» call := by
  simp only [ShelfSlots.«__sr_cv_none_in», «__sr_cv_none_in», denote_unfold] <;> rfl

/-- `def __sr_cv_op1_1_0(r, x)` を翻訳した Lean のコード（引数はローカル変数 `r`, `x`）。 -/
def «__sr_cv_op1_1_0» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Array" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do call "__sr_cv_need_to_int" [← var "x"]) else (do var "x")))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do call "__sr_cv_need_to_int" [← var "x"]) else (do var "x")))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do call "__sr_cv_need_to_int" [← var "x"]) else (do var "x")))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Hash" (← var "r")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Symbol" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do call "__sr_cv_need_to_int" [← var "x"]) else (do var "x")))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Proc" (← var "r")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Struct" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do dispatch call .nil "%oom:a value with a conversion method" []) else (do var "x")))
    ) else (do
      pure .nil
    )
  if (← orM (do orM (do orM (do orM (do call "__sr_cv_user" [← var "r"]) (do isAM "Float" (← var "r"))) (do isAM "NilClass" (← var "r"))) (do isAM "TrueClass" (← var "r"))) (do isAM "FalseClass" (← var "r"))).truthy then
    var "x"
  else
    call "__sr_cv_none_in" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_op1_1_0_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_op1_1_0».body = «__sr_cv_op1_1_0» call := by
  simp only [ShelfSlots.«__sr_cv_op1_1_0», «__sr_cv_op1_1_0», denote_unfold] <;> rfl

/-- `def __sr_cv_copy(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_cv_copy» (call : Callee) : RubyM Value := do
  if (← isAM "Hash" (← var "r")).truthy then
    dispatch call (← var "r") "merge" [← hashLit [.nil]]
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_copy_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_copy».body = «__sr_cv_copy» call := by
  simp only [ShelfSlots.«__sr_cv_copy», «__sr_cv_copy», denote_unfold] <;> rfl

/-- `def __sr_cv_merge_1_0(r, x)` を翻訳した Lean のコード（引数はローカル変数 `r`, `x`）。 -/
def «__sr_cv_merge_1_0» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Hash" (← var "r")).truthy then (do
      returnM (← call "__sr_cv_need_to_hash" [← var "x"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Set" (← var "r")).truthy then (do
      returnM (← (if (← call "__sr_cv_user" [← var "x"]).truthy then (do dispatch call .nil "%oom:a value with a conversion method" []) else (do var "x")))
    ) else (do
      pure .nil
    )
  if (← orM (do orM (do orM (do orM (do orM (do orM (do orM (do orM (do call "__sr_cv_user" [← var "r"]) (do isAM "Integer" (← var "r"))) (do isAM "Float" (← var "r"))) (do isAM "String" (← var "r"))) (do isAM "Symbol" (← var "r"))) (do isAM "Array" (← var "r"))) (do isAM "NilClass" (← var "r"))) (do isAM "TrueClass" (← var "r"))) (do isAM "FalseClass" (← var "r"))).truthy then
    var "x"
  else
    call "__sr_cv_none_in" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_merge_1_0_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_merge_1_0».body = «__sr_cv_merge_1_0» call := by
  simp only [ShelfSlots.«__sr_cv_merge_1_0», «__sr_cv_merge_1_0», denote_unfold] <;> rfl

/-- `def __sr_cv_need_to_int(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_need_to_int» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Slot" (← var "x")).truthy then (do
      let _ ← assign "v" (← dispatch call (← var "x") "__sr_to_int" [])
      let _ ← if (← isAM "Integer" (← var "v")).truthy then (do
          returnM (← var "v")
        ) else (do
          pure .nil
        )
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit " to Integer (", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit "#to_int gives ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "v"], ← strLit ")"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do call "__sr_cv_user" [← var "x"]) (do isAM "String" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Hash" (← var "x"))) (do isAM "Range" (← var "x"))) (do isAM "Proc" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit " into Integer"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "x") (.bool true)) (do binopM call .eq (← var "x") (.bool false))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← var "x", ← strLit " into Integer"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Float" (← var "x")) (do binopM call .lt (← dispatch call (← var "x") "abs" []) (← floatLitM 1 18))).truthy then (do
      returnM (← dispatch call (← var "x") "to_i" [])
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_need_to_int_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_need_to_int».body = «__sr_cv_need_to_int» call := by
  simp only [ShelfSlots.«__sr_cv_need_to_int», «__sr_cv_need_to_int», denote_unfold] <;> rfl

/-- `def __sr_cv_need_to_hash(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_cv_need_to_hash» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Hash" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Sticker" (← var "x")).truthy then (do
      let _ ← assign "v" (← dispatch call (← var "x") "__sr_to_hash" [])
      let _ ← if (← isAM "Hash" (← var "v")).truthy then (do
          returnM (← var "v")
        ) else (do
          pure .nil
        )
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit " to Hash (", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit "#to_hash gives ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "v"], ← strLit ")"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do orM (do call "__sr_cv_user" [← var "x"]) (do isAM "Integer" (← var "x"))) (do isAM "Float" (← var "x"))) (do isAM "String" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Range" (← var "x"))) (do isAM "Proc" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"], ← strLit " into Hash"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "x") (.bool true)) (do binopM call .eq (← var "x") (.bool false))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← var "x", ← strLit " into Hash"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of nil into Hash")
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_cv_need_to_hash_eq» (call : Callee) : denote call ShelfSlots.«__sr_cv_need_to_hash».body = «__sr_cv_need_to_hash» call := by
  simp only [ShelfSlots.«__sr_cv_need_to_hash», «__sr_cv_need_to_hash», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Slot` の `def initialize(number)` を翻訳した Lean のコード。 -/
def Slot.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@number" (← var "number")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Slot.«initialize_eq» (call : Callee) : denote call ShelfSlots.Slot.«initialize».body = Slot.«initialize» call := by
  simp only [ShelfSlots.Slot.«initialize», Slot.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Slot` の `def __sr_to_int()` を翻訳した Lean のコード。 -/
def Slot.«__sr_to_int» (call : Callee) : RubyM Value := do
  ivar "@number"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Slot.«__sr_to_int_eq» (call : Callee) : denote call ShelfSlots.Slot.«__sr_to_int».body = Slot.«__sr_to_int» call := by
  simp only [ShelfSlots.Slot.«__sr_to_int», Slot.«__sr_to_int», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Sticker` の `def initialize(color)` を翻訳した Lean のコード。 -/
def Sticker.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@color" (← var "color")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Sticker.«initialize_eq» (call : Callee) : denote call ShelfSlots.Sticker.«initialize».body = Sticker.«initialize» call := by
  simp only [ShelfSlots.Sticker.«initialize», Sticker.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Sticker` の `def __sr_to_hash()` を翻訳した Lean のコード。 -/
def Sticker.«__sr_to_hash» (call : Callee) : RubyM Value := do
  hashLit [.nil, ← symLit "color", ← ivar "@color"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Sticker.«__sr_to_hash_eq» (call : Callee) : denote call ShelfSlots.Sticker.«__sr_to_hash».body = Sticker.«__sr_to_hash» call := by
  simp only [ShelfSlots.Sticker.«__sr_to_hash», Sticker.«__sr_to_hash», denote_unfold] <;> rfl

/-- `def middle(left, center, right)` を翻訳した Lean のコード（引数はローカル変数 `left`, `center`, `right`）。 -/
def «middle» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← arrLit [← var "left", ← var "center", ← var "right"])
  let _ ← assign "__sr_2" (← newObj call "Slot" [← lit 1])
  let _ ← assign "__sr_2" (← call "__sr_cv_op1_1_0" [← var "__sr_1", ← var "__sr_2"])
  dispatch call (← var "__sr_1") "[]" [← var "__sr_2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «middle_eq» (call : Callee) : denote call ShelfSlots.«middle».body = «middle» call := by
  simp only [ShelfSlots.«middle», «middle», denote_unfold] <;> rfl

/-- `def stickered(size, color)` を翻訳した Lean のコード（引数はローカル変数 `size`, `color`）。 -/
def «stickered» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_3" (← hashLit [.nil, ← symLit "size", ← var "size", ← symLit "color", ← strLit "none"])
  let _ ← assign "__sr_4" (← newObj call "Sticker" [← var "color"])
  let _ ← assign "__sr_3" (← call "__sr_cv_copy" [← var "__sr_3"])
  let _ ← assign "__sr_4" (← call "__sr_cv_merge_1_0" [← var "__sr_3", ← var "__sr_4"])
  dispatch call (← var "__sr_3") "merge" [← var "__sr_4"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stickered_eq» (call : Callee) : denote call ShelfSlots.«stickered».body = «stickered» call := by
  simp only [ShelfSlots.«stickered», «stickered», denote_unfold] <;> rfl

/-- `def color_of(size, color)` を翻訳した Lean のコード（引数はローカル変数 `size`, `color`）。 -/
def «color_of» (call : Callee) : RubyM Value := do
  dispatch call (← call "stickered" [← var "size", ← var "color"]) "[]" [← symLit "color"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «color_of_eq» (call : Callee) : denote call ShelfSlots.«color_of».body = «color_of» call := by
  simp only [ShelfSlots.«color_of», «color_of», denote_unfold] <;> rfl

/-- `def size_of(size, color)` を翻訳した Lean のコード（引数はローカル変数 `size`, `color`）。 -/
def «size_of» (call : Callee) : RubyM Value := do
  dispatch call (← call "stickered" [← var "size", ← var "color"]) "[]" [← symLit "size"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «size_of_eq» (call : Callee) : denote call ShelfSlots.«size_of».body = «size_of» call := by
  simp only [ShelfSlots.«size_of», «size_of», denote_unfold] <;> rfl

/-- `def refusal(item)` を翻訳した Lean のコード（引数はローカル変数 `item`）。 -/
def «refusal» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← assign "__sr_5" (← arrLit [← var "item"])
    let _ ← assign "__sr_6" (← dispatch call (← arrLit [← newObj call "Pebble" [], ← lit 1]) "first" [])
    let _ ← assign "__sr_6" (← call "__sr_cv_op1_1_0" [← var "__sr_5", ← var "__sr_6"])
    dispatch call (← var "__sr_5") "[]" [← var "__sr_6"]
  ) [{ classes := ["TypeError"], var := some (.var "e") }] [
    (do
      dispatch call (← var "e") "message" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «refusal_eq» (call : Callee) : denote call ShelfSlots.«refusal».body = «refusal» call := by
  simp only [ShelfSlots.«refusal», «refusal», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ShelfSlots.Code
