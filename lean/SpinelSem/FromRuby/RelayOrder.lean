-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/relay_order.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RelayOrder

open SpinelSem

/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` -/
def Enumerator__sr_1.«initialize» : MethodDef where
  name := "initialize"
  params := ["__sr_r"]
  body := (.ivarSet "@__sr_r" (.var "__sr_r"))

/-- `class Enumerator__sr_1` の `def each()` -/
def Enumerator__sr_1.«each» : MethodDef where
  name := "each"
  params := []
  body := (.sendBlock (.ivar "@__sr_r") "each" [] ["a"] ["a"] (.yield [(.var "a")]))

/-- `class Enumerator__sr_1` -/
def «Enumerator__sr_1» : ClassDef where
  name := "Enumerator__sr_1"
  members := [.defn Enumerator__sr_1.«initialize», .defn Enumerator__sr_1.«each»]

/-- `class Enumerator__sr_2` の `def initialize(__sr_r)` -/
def Enumerator__sr_2.«initialize» : MethodDef where
  name := "initialize"
  params := ["__sr_r"]
  body := (.ivarSet "@__sr_r" (.var "__sr_r"))

/-- `class Enumerator__sr_2` の `def each_with_index()` -/
def Enumerator__sr_2.«each_with_index» : MethodDef where
  name := "each_with_index"
  params := []
  body := (.sendBlock (.ivar "@__sr_r") "pairs" [] ["a", "b"] ["a", "b"] (.yield [(.var "a"), (.var "b")]))

/-- `class Enumerator__sr_2` -/
def «Enumerator__sr_2» : ClassDef where
  name := "Enumerator__sr_2"
  members := [.defn Enumerator__sr_2.«initialize», .defn Enumerator__sr_2.«each_with_index»]

/-- `def running_order(first, second)` -/
def «running_order» : MethodDef where
  name := "running_order"
  params := ["first", "second"]
  body := (.send (.send (.var "first") "chain" [(.var "second")]) "to_a" [])

/-- `class Team` の `def initialize(names)` -/
def Team.«initialize» : MethodDef where
  name := "initialize"
  params := ["names"]
  body := (.ivarSet "@names" (.var "names"))

/-- `class Team` の `def each()` -/
def Team.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.ret (.new "Enumerator" [(.new "Enumerator__sr_1" [.self]), (.sym "each"), (.sym "%unsized")]))) (.seq (.sendBlock (.ivar "@names") "each" [] ["name"] ["name"] (.yield [(.var "name")])) .self))

/-- `class Team` の `def pairs()` -/
def Team.«pairs» : MethodDef where
  name := "pairs"
  params := []
  body := (.seq (.ite .blockGiven .nil (.ret (.new "Enumerator" [(.new "Enumerator__sr_2" [.self]), (.sym "each_with_index"), (.sym "%unsized")]))) (.sendBlock (.ivar "@names") "each_with_index" [] ["name", "i"] ["name", "i"] (.yield [(.var "name"), (.var "i")])))

/-- `class Team` -/
def «Team» : ClassDef where
  name := "Team"
  members := [.defn Team.«initialize», .defn Team.«each», .defn Team.«pairs»]
  includes := ["Enumerable"]

/-- `tests/programs/relay_order.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Enumerator__sr_1»,
  .classDef «Enumerator__sr_2»,
  .defn «running_order»,
  .classDef «Team»,
  .expr (.assign "red" (.new "Team" [(.arr [(.str "ann"), (.str "bob"), (.str "cid")])])),
  .expr (.assign "blue" (.arr [(.str "dan"), (.str "eve")])),
  .expr (.assign "order" (.call "running_order" [(.var "red"), (.var "blue")])),
  .expr (.pOut [(.var "order")]),
  .expr (.pOut [(.call "running_order" [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])])]),
  .expr (.assign "picks" (.send (.var "order") "select" [])),
  .expr (.pOut [(.var "picks")]),
  .expr (.pOut [(.sendBlock (.var "picks") "with_index" [] ["name", "i"] ["name", "i"] (.send (.var "i") "even?" []))]),
  .expr (.pOut [(.sendBlock (.send (.var "order") "sort_by" []) "with_index" [] ["name", "i"] ["name", "i"] (.neg (.var "i")))]),
  .expr (.pOut [(.sendBlock (.send (.var "red") "group_by" []) "with_index" [] ["name", "i"] ["name", "i"] (.binop .mod (.var "i") (.int 2)))]),
  .expr (.pOut [(.send (.send (.var "red") "each_slice" [(.int 2)]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "red") "each" []) "size" []), (.send (.send (.var "red") "pairs" []) "size" [])]),
  .expr (.pOut [(.send (.send (.var "red") "pairs" []) "to_a" [])]),
  .expr (.assign "one" (.send (.var "blue") "each" [])),
  .expr (.pOut [(.send (.var "one") "next" []), (.send (.var "one") "next" [])]),
  .expr (.rescue (.send (.var "one") "next" []) [{ classes := ["StopIteration"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RelayOrder

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RelayOrder.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_r" (← var "__sr_r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«initialize_eq» (call : Callee) : denote call RelayOrder.Enumerator__sr_1.«initialize».body = Enumerator__sr_1.«initialize» call := by
  simp only [RelayOrder.Enumerator__sr_1.«initialize», Enumerator__sr_1.«initialize», denote_unfold] <;> rfl

/-- `class Enumerator__sr_1` の `def each()` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«each» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@__sr_r") "each" [] (blockM ["a"] ["a"] (do
    yieldM [← var "a"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«each_eq» (call : Callee) : denote call RelayOrder.Enumerator__sr_1.«each».body = Enumerator__sr_1.«each» call := by
  simp only [RelayOrder.Enumerator__sr_1.«each», Enumerator__sr_1.«each», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_2` の `def initialize(__sr_r)` を翻訳した Lean のコード。 -/
def Enumerator__sr_2.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_r" (← var "__sr_r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_2.«initialize_eq» (call : Callee) : denote call RelayOrder.Enumerator__sr_2.«initialize».body = Enumerator__sr_2.«initialize» call := by
  simp only [RelayOrder.Enumerator__sr_2.«initialize», Enumerator__sr_2.«initialize», denote_unfold] <;> rfl

/-- `class Enumerator__sr_2` の `def each_with_index()` を翻訳した Lean のコード。 -/
def Enumerator__sr_2.«each_with_index» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@__sr_r") "pairs" [] (blockM ["a", "b"] ["a", "b"] (do
    yieldM [← var "a", ← var "b"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_2.«each_with_index_eq» (call : Callee) : denote call RelayOrder.Enumerator__sr_2.«each_with_index».body = Enumerator__sr_2.«each_with_index» call := by
  simp only [RelayOrder.Enumerator__sr_2.«each_with_index», Enumerator__sr_2.«each_with_index», denote_unfold] <;> rfl

/-- `def running_order(first, second)` を翻訳した Lean のコード（引数はローカル変数 `first`, `second`）。 -/
def «running_order» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "first") "chain" [← var "second"]) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «running_order_eq» (call : Callee) : denote call RelayOrder.«running_order».body = «running_order» call := by
  simp only [RelayOrder.«running_order», «running_order», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Team` の `def initialize(names)` を翻訳した Lean のコード。 -/
def Team.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@names" (← var "names")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Team.«initialize_eq» (call : Callee) : denote call RelayOrder.Team.«initialize».body = Team.«initialize» call := by
  simp only [RelayOrder.Team.«initialize», Team.«initialize», denote_unfold] <;> rfl

/-- `class Team` の `def each()` を翻訳した Lean のコード。 -/
def Team.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← newObj call "Enumerator" [← newObj call "Enumerator__sr_1" [← selfVal], ← symLit "each", ← symLit "%unsized"])
    )
  let _ ← sendBlock call (← ivar "@names") "each" [] (blockM ["name"] ["name"] (do
    yieldM [← var "name"]
  ))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Team.«each_eq» (call : Callee) : denote call RelayOrder.Team.«each».body = Team.«each» call := by
  simp only [RelayOrder.Team.«each», Team.«each», denote_unfold] <;> rfl

/-- `class Team` の `def pairs()` を翻訳した Lean のコード。 -/
def Team.«pairs» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← newObj call "Enumerator" [← newObj call "Enumerator__sr_2" [← selfVal], ← symLit "each_with_index", ← symLit "%unsized"])
    )
  sendBlock call (← ivar "@names") "each_with_index" [] (blockM ["name", "i"] ["name", "i"] (do
    yieldM [← var "name", ← var "i"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Team.«pairs_eq» (call : Callee) : denote call RelayOrder.Team.«pairs».body = Team.«pairs» call := by
  simp only [RelayOrder.Team.«pairs», Team.«pairs», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RelayOrder.Code
