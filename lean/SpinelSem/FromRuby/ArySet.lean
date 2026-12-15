-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ary_set.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArySet

open SpinelSem

/-- `class ArySet` の `def initialize()` -/
def ArySet.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@data" (.arr []))

/-- `class ArySet` の `def merge(enum)` -/
def ArySet.«merge» : MethodDef where
  name := "merge"
  params := ["enum"]
  body := (.seq (.sendBlock (.send (.var "enum") "to_a" []) "each" [] ["x"] ["x"] (.send .self "add" [(.var "x")])) .self)

/-- `class ArySet` の `def find_member(x)` -/
def ArySet.«find_member» : MethodDef where
  name := "find_member"
  params := ["x"]
  body := (.sendBlock (.ivar "@data") "any?" [] ["e"] ["e"] (.send (.var "e") "eql?" [(.var "x")]))

/-- `class ArySet` の `def remove_member(x)` -/
def ArySet.«remove_member» : MethodDef where
  name := "remove_member"
  params := ["x"]
  body := (.sendBlock (.ivar "@data") "delete_if" [] ["e"] ["e"] (.send (.var "e") "eql?" [(.var "x")]))

/-- `class ArySet` の `def add(x)` -/
def ArySet.«add» : MethodDef where
  name := "add"
  params := ["x"]
  body := (.seq (.ite (.send .self "include?" [(.var "x")]) .nil (.send (.ivar "@data") "push" [(.var "x")])) .self)

/-- `class ArySet` の `def delete(x)` -/
def ArySet.«delete» : MethodDef where
  name := "delete"
  params := ["x"]
  body := (.seq (.send .self "remove_member" [(.var "x")]) .self)

/-- `class ArySet` の `def include?(x)` -/
def ArySet.«include?» : MethodDef where
  name := "include?"
  params := ["x"]
  body := (.send .self "find_member" [(.var "x")])

/-- `class ArySet` の `def size()` -/
def ArySet.«size» : MethodDef where
  name := "size"
  params := []
  body := (.send (.ivar "@data") "size" [])

/-- `class ArySet` の `def to_a()` -/
def ArySet.«to_a» : MethodDef where
  name := "to_a"
  params := []
  body := (.send (.ivar "@data") "dup" [])

/-- `class ArySet` の `def intersection(other)` -/
def ArySet.«intersection» : MethodDef where
  name := "intersection"
  params := ["other"]
  body := (.seq (.assign "r" (.new "ArySet" [])) (.seq (.sendBlock (.send (.var "other") "to_a" []) "each" [] ["x"] ["x"] (.ite (.send .self "include?" [(.var "x")]) (.send (.var "r") "add" [(.var "x")]) .nil)) (.var "r")))

/-- `class ArySet` の `def union(other)` -/
def ArySet.«union» : MethodDef where
  name := "union"
  params := ["other"]
  body := (.seq (.assign "r" (.send (.new "ArySet" []) "merge" [(.ivar "@data")])) (.seq (.sendBlock (.send (.var "other") "to_a" []) "each" [] ["x"] ["x"] (.send (.var "r") "add" [(.var "x")])) (.var "r")))

/-- `class ArySet` の `def difference(other)` -/
def ArySet.«difference» : MethodDef where
  name := "difference"
  params := ["other"]
  body := (.seq (.assign "r" (.send (.new "ArySet" []) "merge" [(.ivar "@data")])) (.seq (.sendBlock (.send (.var "other") "to_a" []) "each" [] ["x"] ["x"] (.send (.var "r") "delete" [(.var "x")])) (.var "r")))

/-- `class ArySet` -/
def «ArySet» : ClassDef where
  name := "ArySet"
  members := [.defn ArySet.«initialize», .defn ArySet.«merge», .defn ArySet.«find_member», .defn ArySet.«remove_member», .defn ArySet.«add», .defn ArySet.«delete», .defn ArySet.«include?», .defn ArySet.«size», .defn ArySet.«to_a», .defn ArySet.«intersection», .defn ArySet.«union», .defn ArySet.«difference»]

/-- `tests/programs/ary_set.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «ArySet»,
  .expr (.assign "a" (.send (.new "ArySet" []) "merge" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])),
  .expr (.assign "b" (.send (.new "ArySet" []) "merge" [(.arr [(.int 5), (.int 9), (.int 2), (.int 6), (.int 5), (.int 3)])])),
  .expr (.pOut [(.send (.var "a") "to_a" [])]),
  .expr (.pOut [(.send (.var "a") "size" [])]),
  .expr (.pOut [(.send (.var "a") "include?" [(.int 4)])]),
  .expr (.pOut [(.send (.var "a") "include?" [(.int 2)])]),
  .expr (.pOut [(.send (.send (.var "a") "union" [(.var "b")]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "a") "intersection" [(.var "b")]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "a") "difference" [(.var "b")]) "to_a" [])]),
  .expr (.send (.send (.var "a") "add" [(.int 9)]) "add" [(.int 3)]),
  .expr (.pOut [(.send (.var "a") "to_a" [])]),
  .expr (.send (.var "a") "delete" [(.int 1)]),
  .expr (.pOut [(.send (.var "a") "to_a" [])]),
  .expr (.assign "s" (.send (.new "ArySet" []) "merge" [(.arr [(.str "b"), (.str "a"), (.str "b"), (.sym "a"), .nil, (.bool true), (.bool false), .nil])])),
  .expr (.assign "t" (.send (.new "ArySet" []) "merge" [(.arr [(.sym "a"), (.str "c"), (.bool false), (.int 1)])])),
  .expr (.pOut [(.send (.var "s") "to_a" [])]),
  .expr (.pOut [(.send (.var "s") "include?" [(.str "a")])]),
  .expr (.pOut [(.send (.var "s") "include?" [(.sym "b")])]),
  .expr (.pOut [(.send (.send (.var "s") "union" [(.var "t")]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "s") "intersection" [(.var "t")]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "s") "difference" [(.var "t")]) "to_a" [])])]

end SpinelSem.FromRuby.ArySet

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArySet.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class ArySet` の `def initialize()` を翻訳した Lean のコード。 -/
def ArySet.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@data" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«initialize_eq» (call : Callee) : denote call ArySet.ArySet.«initialize».body = ArySet.«initialize» call := by
  simp only [ArySet.ArySet.«initialize», ArySet.«initialize», denote_unfold] <;> rfl

/-- `class ArySet` の `def merge(enum)` を翻訳した Lean のコード。 -/
def ArySet.«merge» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← dispatch call (← var "enum") "to_a" []) "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← selfVal) "add" [← var "x"]
  ))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«merge_eq» (call : Callee) : denote call ArySet.ArySet.«merge».body = ArySet.«merge» call := by
  simp only [ArySet.ArySet.«merge», ArySet.«merge», denote_unfold] <;> rfl

/-- `class ArySet` の `def find_member(x)` を翻訳した Lean のコード。 -/
def ArySet.«find_member» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@data") "any?" [] (blockM ["e"] ["e"] (do
    dispatch call (← var "e") "eql?" [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«find_member_eq» (call : Callee) : denote call ArySet.ArySet.«find_member».body = ArySet.«find_member» call := by
  simp only [ArySet.ArySet.«find_member», ArySet.«find_member», denote_unfold] <;> rfl

/-- `class ArySet` の `def remove_member(x)` を翻訳した Lean のコード。 -/
def ArySet.«remove_member» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@data") "delete_if" [] (blockM ["e"] ["e"] (do
    dispatch call (← var "e") "eql?" [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«remove_member_eq» (call : Callee) : denote call ArySet.ArySet.«remove_member».body = ArySet.«remove_member» call := by
  simp only [ArySet.ArySet.«remove_member», ArySet.«remove_member», denote_unfold] <;> rfl

/-- `class ArySet` の `def add(x)` を翻訳した Lean のコード。 -/
def ArySet.«add» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← selfVal) "include?" [← var "x"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@data") "push" [← var "x"]
    )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«add_eq» (call : Callee) : denote call ArySet.ArySet.«add».body = ArySet.«add» call := by
  simp only [ArySet.ArySet.«add», ArySet.«add», denote_unfold] <;> rfl

/-- `class ArySet` の `def delete(x)` を翻訳した Lean のコード。 -/
def ArySet.«delete» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "remove_member" [← var "x"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«delete_eq» (call : Callee) : denote call ArySet.ArySet.«delete».body = ArySet.«delete» call := by
  simp only [ArySet.ArySet.«delete», ArySet.«delete», denote_unfold] <;> rfl

/-- `class ArySet` の `def include?(x)` を翻訳した Lean のコード。 -/
def ArySet.«include?» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "find_member" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«include?_eq» (call : Callee) : denote call ArySet.ArySet.«include?».body = ArySet.«include?» call := by
  simp only [ArySet.ArySet.«include?», ArySet.«include?», denote_unfold] <;> rfl

/-- `class ArySet` の `def size()` を翻訳した Lean のコード。 -/
def ArySet.«size» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@data") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«size_eq» (call : Callee) : denote call ArySet.ArySet.«size».body = ArySet.«size» call := by
  simp only [ArySet.ArySet.«size», ArySet.«size», denote_unfold] <;> rfl

/-- `class ArySet` の `def to_a()` を翻訳した Lean のコード。 -/
def ArySet.«to_a» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@data") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«to_a_eq» (call : Callee) : denote call ArySet.ArySet.«to_a».body = ArySet.«to_a» call := by
  simp only [ArySet.ArySet.«to_a», ArySet.«to_a», denote_unfold] <;> rfl

/-- `class ArySet` の `def intersection(other)` を翻訳した Lean のコード。 -/
def ArySet.«intersection» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← newObj call "ArySet" [])
  let _ ← sendBlock call (← dispatch call (← var "other") "to_a" []) "each" [] (blockM ["x"] ["x"] (do
    if (← dispatch call (← selfVal) "include?" [← var "x"]).truthy then
      dispatch call (← var "r") "add" [← var "x"]
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«intersection_eq» (call : Callee) : denote call ArySet.ArySet.«intersection».body = ArySet.«intersection» call := by
  simp only [ArySet.ArySet.«intersection», ArySet.«intersection», denote_unfold] <;> rfl

/-- `class ArySet` の `def union(other)` を翻訳した Lean のコード。 -/
def ArySet.«union» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← dispatch call (← newObj call "ArySet" []) "merge" [← ivar "@data"])
  let _ ← sendBlock call (← dispatch call (← var "other") "to_a" []) "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "r") "add" [← var "x"]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«union_eq» (call : Callee) : denote call ArySet.ArySet.«union».body = ArySet.«union» call := by
  simp only [ArySet.ArySet.«union», ArySet.«union», denote_unfold] <;> rfl

/-- `class ArySet` の `def difference(other)` を翻訳した Lean のコード。 -/
def ArySet.«difference» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← dispatch call (← newObj call "ArySet" []) "merge" [← ivar "@data"])
  let _ ← sendBlock call (← dispatch call (← var "other") "to_a" []) "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "r") "delete" [← var "x"]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ArySet.«difference_eq» (call : Callee) : denote call ArySet.ArySet.«difference».body = ArySet.«difference» call := by
  simp only [ArySet.ArySet.«difference», ArySet.«difference», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArySet.Code
