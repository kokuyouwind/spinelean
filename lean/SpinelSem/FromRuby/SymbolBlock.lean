-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/symbol_block.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SymbolBlock

open SpinelSem

/-- `class Money` の `def initialize(cents)` -/
def Money.«initialize» : MethodDef where
  name := "initialize"
  params := ["cents"]
  body := (.ivarSet "@cents" (.var "cents"))

/-- `class Money` の `def <=>(other)` -/
def Money.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.send .self "cents" []) "<=>" [(.send (.var "other") "cents" [])])

/-- `class Money` -/
def «Money» : ClassDef where
  name := "Money"
  members := [.reader "cents", .defn Money.«initialize», .defn Money.«<=>»]
  includes := ["Comparable"]

/-- `tests/programs/symbol_block.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Money»,
  .expr (.assign "wallet" (.arr [(.new "Money" [(.int 300)]), (.new "Money" [(.int 120)]), (.new "Money" [(.int 450)])])),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym0" (.send (.var "wallet") "sort" [])) "Enumerator") (.send (.var "%sym0") "%sym_ok" []) (.var "%sym0")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "cents" []))]),
  .expr (.pOut [(.sendBlock (.var "wallet") "sum" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "cents" []))]),
  .expr (.pOut [(.send (.sendBlock (.var "wallet") "max_by" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "cents" [])) "cents" [])]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym1" (.sendBlock (.var "wallet") "sort_by" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "cents" []))) "Enumerator") (.send (.var "%sym1") "%sym_ok" []) (.var "%sym1")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "cents" []))]),
  .expr (.assign "words" (.arr [(.str "spinel"), (.str "lean"), (.str "go")])),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym2" (.var "words")) "Enumerator") (.send (.var "%sym2") "%sym_ok" []) (.var "%sym2")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "upcase" []))]),
  .expr (.pOut [(.sendBlock (.var "words") "sort_by" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "size" []))]),
  .expr (.pOut [(.sendBlock (.var "words") "group_by" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "size" []))]),
  .expr (.assign "nums" (.arr [(.int 3), (.int 8), (.int 5), (.int 6)])),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym3" (.var "nums")) "Hash") (.send (.var "%sym3") "%sym_hash_two" []) (.var "%sym3")) "select" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "even?" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym4" (.var "nums")) "Hash") (.send (.var "%sym4") "%sym_hash_two" []) (.var "%sym4")) "reject" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "even?" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym5" (.var "nums")) "Enumerator") (.send (.var "%sym5") "%sym_ok" []) (.var "%sym5")) "count" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "odd?" []))]),
  .expr (.pOut [(.sendBlock (.var "nums") "partition" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "odd?" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym6" (.var "nums")) "Enumerator") (.send (.var "%sym6") "%sym_ok" []) (.var "%sym6")) "any?" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "zero?" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym7" (.var "nums")) "Enumerator") (.send (.var "%sym7") "%sym_ok" []) (.var "%sym7")) "all?" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "odd?" []))]),
  .expr (.pOut [(.sendBlock (.var "nums") "find" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "even?" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym8" (.var "nums")) "Enumerator") (.send (.var "%sym8") "%sym_ok" []) (.var "%sym8")) "inject" [] ["__sym_x", "__sym_y"] ["__sym_x", "__sym_y"] (.binop .add (.var "__sym_x") (.var "__sym_y")))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym9" (.var "nums")) "Enumerator") (.send (.var "%sym9") "%sym_ok" []) (.var "%sym9")) "reduce" [(.int 1)] ["__sym_x", "__sym_y"] ["__sym_x", "__sym_y"] (.binop .mul (.var "__sym_x") (.var "__sym_y")))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym10" (.range (.int 1) (.int 5) false)) "Enumerator") (.send (.var "%sym10") "%sym_ok" []) (.var "%sym10")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "to_s" []))]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 5) false) "min_by" [] ["__sym_x"] ["__sym_x"] (.neg (.var "__sym_x")))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym11" (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3), (.int 4)])])) "Enumerator") (.send (.var "%sym11") "%sym_ok" []) (.var "%sym11")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "sum" []))]),
  .expr (.pOut [(.sendBlock (.ite (.isA (.assign "%sym12" (.send (.int 3) "times" [])) "Enumerator") (.send (.var "%sym12") "%sym_ok" []) (.var "%sym12")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "to_s" []))])]

end SpinelSem.FromRuby.SymbolBlock

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SymbolBlock.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Money` の `def initialize(cents)` を翻訳した Lean のコード。 -/
def Money.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@cents" (← var "cents")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«initialize_eq» (call : Callee) : denote call SymbolBlock.Money.«initialize».body = Money.«initialize» call := by
  simp only [SymbolBlock.Money.«initialize», Money.«initialize», denote_unfold] <;> rfl

/-- `class Money` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Money.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "cents" []) "<=>" [← dispatch call (← var "other") "cents" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«<=>_eq» (call : Callee) : denote call SymbolBlock.Money.«<=>».body = Money.«<=>» call := by
  simp only [SymbolBlock.Money.«<=>», Money.«<=>», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SymbolBlock.Code
