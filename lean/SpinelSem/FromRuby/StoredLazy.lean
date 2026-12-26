-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/stored_lazy.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StoredLazy

open SpinelSem

/-- `class Lazy__sr` の `def initialize(walk, label, src, many, none = false)` -/
def Lazy__sr.«initialize» : MethodDef where
  name := "initialize"
  params := ["walk", "label", "src", "many", "none"]
  body := (.seq (.ivarSet "@walk" (.var "walk")) (.seq (.ivarSet "@label" (.var "label")) (.seq (.ivarSet "@src" (.var "src")) (.seq (.ivarSet "@many" (.var "many")) (.ivarSet "@none" (.var "none"))))))
  defaults := [(.bool false)]

/-- `class Lazy__sr` の `def stage(name, walk, many = [false], src = nil, none = @none)` -/
def Lazy__sr.«stage» : MethodDef where
  name := "stage"
  params := ["name", "walk", "many", "src", "none"]
  body := (.seq (.cassign "label" (.ivar "@label")) (.new "Lazy__sr" [(.var "walk"), (.procLit true [] ["label", "name"] (.interp [(.str "#<Enumerator::Lazy: "), (.send (.cvar "label") "call" []), (.str ":"), (.ite (.isA (.cvar "name") "Proc") (.send (.cvar "name") "call" []) (.cvar "name")), (.str ">")])), (.var "src"), (.var "many"), (.var "none")]))
  defaults := [(.arr [(.bool false)]), .nil, (.ivar "@none")]

/-- `class Lazy__sr` の `def got(f, x)` -/
def Lazy__sr.«got» : MethodDef where
  name := "got"
  params := ["f", "x"]
  body := (.seq (.ite (.andOp (.send (.ivar "@many") "[]" [(.int 0)]) (.orOp (.opCall .lt (.send (.var "f") "arity" []) (.int 2)) (.send (.var "f") "lambda?" []))) (.send .nil "%oom:a block of Lazy that takes one of several values" []) .nil) (.send (.var "f") "call" [(.var "x")]))

/-- `class Lazy__sr` の `def inspect()` -/
def Lazy__sr.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send (.ivar "@label") "call" [])

/-- `class Lazy__sr` の `def map(&f)` -/
def Lazy__sr.«map» : MethodDef where
  name := "map"
  params := []
  body := (.seq (.ite (.isA (.cvar "f") "NilClass") (.raiseC "ArgumentError" (.str "tried to call lazy map without a block")) .nil) (.seq (.cassign "w" (.ivar "@walk")) (.send .self "stage" [(.str "map"), (.procLit true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["k", "f"] (.send (.cvar "k") "call" [(.send .self "got" [(.cvar "f"), (.var "x")])]))]))])))
  blockParam := some "f"

/-- `class Lazy__sr` の `def select(&f)` -/
def Lazy__sr.«select» : MethodDef where
  name := "select"
  params := []
  body := (.seq (.ite (.isA (.cvar "f") "NilClass") (.raiseC "ArgumentError" (.str "tried to call lazy select without a block")) .nil) (.seq (.cassign "w" (.ivar "@walk")) (.send .self "stage" [(.str "select"), (.procLit true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.send (.cvar "k") "call" [(.var "x")]) (.bool false)))])), (.ivar "@many")])))
  blockParam := some "f"

/-- `class Lazy__sr` の `def reject(&f)` -/
def Lazy__sr.«reject» : MethodDef where
  name := "reject"
  params := []
  body := (.seq (.ite (.isA (.cvar "f") "NilClass") (.raiseC "ArgumentError" (.str "tried to call lazy reject without a block")) .nil) (.seq (.cassign "w" (.ivar "@walk")) (.send .self "stage" [(.str "reject"), (.procLit true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.bool false) (.send (.cvar "k") "call" [(.var "x")])))])), (.ivar "@many")])))
  blockParam := some "f"

/-- `class Lazy__sr` の `def take_while(&f)` -/
def Lazy__sr.«take_while» : MethodDef where
  name := "take_while"
  params := []
  body := (.seq (.ite (.isA (.cvar "f") "NilClass") (.raiseC "ArgumentError" (.str "tried to call lazy take_while without a block")) .nil) (.seq (.cassign "w" (.ivar "@walk")) (.send .self "stage" [(.str "take_while"), (.procLit true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.send (.cvar "k") "call" [(.var "x")]) (.bool true)))])), (.ivar "@many")])))
  blockParam := some "f"

/-- `class Lazy__sr` の `def to_a()` -/
def Lazy__sr.«to_a» : MethodDef where
  name := "to_a"
  params := []
  body := (.seq (.cassign "out" (.arr [])) (.seq (.send (.ivar "@walk") "call" [(.procLit true ["x"] ["out"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.bool false)))]) (.cvar "out")))

/-- `class Lazy__sr` の `def first(n = :__sr_unset)` -/
def Lazy__sr.«first» : MethodDef where
  name := "first"
  params := ["n"]
  body := (.seq (.cassign "out" (.arr [])) (.seq (.ite (.opCall .eq (.cvar "n") (.sym "__sr_unset")) (.seq (.send (.ivar "@walk") "call" [(.procLit true ["x"] ["out"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.bool true)))]) (.ret (.send (.cvar "out") "[]" [(.int 0)]))) .nil) (.seq (.ite (.isA (.cvar "n") "Integer") .nil (.send .nil "%oom:Lazy#first with a value other than an Integer" [])) (.seq (.ite (.send (.cvar "n") "negative?" []) (.raiseC "ArgumentError" (.str "attempt to take negative size")) .nil) (.seq (.ite (.send (.cvar "n") "zero?" []) .nil (.send (.ivar "@walk") "call" [(.procLit true ["x"] ["out", "n"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.opCall .ge (.send (.cvar "out") "size" []) (.cvar "n"))))])) (.cvar "out"))))))
  defaults := [(.sym "__sr_unset")]

/-- `class Lazy__sr` の `def lazy(*xs)` -/
def Lazy__sr.«lazy» : MethodDef where
  name := "lazy"
  params := []
  body := (.send .nil "%oom:Lazy#lazy" [])
  rest := some "xs"

/-- `class Lazy__sr` の `def self.on(src)` -/
def Lazy__sr.«self.on» : MethodDef where
  name := "on"
  params := ["src"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.cvar "src") "Array") (.isA (.cvar "src") "Range")) (.isA (.cvar "src") "Hash")) (.isA (.cvar "src") "Enumerator")) (.isA (.cvar "src") "Set")) .nil (.send .nil "%oom:lazy of this value" [])) (.seq (.ite (.andOp (.andOp (.isA (.cvar "src") "Range") (.notOp (.isA (.send (.cvar "src") "begin" []) "Integer"))) (.notOp (.isA (.send (.cvar "src") "begin" []) "String"))) (.raiseC "TypeError" (.interp [(.str "can't iterate from "), (.send .nil "%conv" [(.str "%class"), (.send (.cvar "src") "begin" [])])])) .nil) (.seq (.cassign "many" (.arr [(.bool false)])) (.new "Lazy__sr" [(.procLit true ["k"] ["src", "many"] (.ite (.isA (.cvar "src") "Enumerator") (.call "__sr_lazy_steps" [(.cvar "src"), (.cvar "many"), (.var "k")]) (.call "__sr_lazy_each" [(.cvar "src"), (.var "k")]))), (.procLit true [] ["src"] (.interp [(.str "#<Enumerator::Lazy: "), (.send (.cvar "src") "inspect" []), (.str ">")])), (.cvar "src"), (.cvar "many")]))))

/-- `class Lazy__sr` -/
def «Lazy__sr» : ClassDef where
  name := "Lazy__sr"
  members := [.defn Lazy__sr.«initialize», .defn Lazy__sr.«stage», .defn Lazy__sr.«got», .defn Lazy__sr.«inspect», .defn Lazy__sr.«map», .defn Lazy__sr.«select», .defn Lazy__sr.«reject», .defn Lazy__sr.«take_while», .defn Lazy__sr.«to_a», .defn Lazy__sr.«first», .defn Lazy__sr.«lazy»]
  smethods := [Lazy__sr.«self.on»]

/-- `def __sr_lazy_each(src, k)` -/
def «__sr_lazy_each» : MethodDef where
  name := "__sr_lazy_each"
  params := ["src", "k"]
  body := (.seq (.sendBlock (.var "src") "each" [] ["x"] ["x"] (.ite (.send (.var "k") "call" [(.var "x")]) (.brk .nil) .nil)) .nil)

/-- `def __sr_lazy_steps(src, many, k)` -/
def «__sr_lazy_steps» : MethodDef where
  name := "__sr_lazy_steps"
  params := ["src", "many", "k"]
  body := (.seq (.sendBlock (.var "src") "with_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.andOp (.isA (.var "x") "Array") (.send (.send (.var "src") "inspect" []) "match?" [(.send (.str "_index|with_object|each_pair|Generator") "%regexp" [(.int 0)])])) (.send (.var "many") "[]=" [(.int 0), (.bool true)]) .nil) (.ite (.send (.var "k") "call" [(.var "x")]) (.brk .nil) .nil))) .nil)

/-- `def __sr_lazy_flat(y, k)` -/
def «__sr_lazy_flat» : MethodDef where
  name := "__sr_lazy_flat"
  params := ["y", "k"]
  body := (.seq (.ite (.orOp (.isA (.var "y") "Array") (.isA (.var "y") "Lazy__sr")) .nil (.ret (.send (.var "k") "call" [(.var "y")]))) (.seq (.assign "stop" (.bool false)) (.seq (.sendBlock (.ite (.isA (.var "y") "Array") (.var "y") (.send (.var "y") "to_a" [])) "each" [] ["z"] ["z"] (.ite (.assign "stop" (.send (.var "k") "call" [(.var "z")])) (.brk .nil) .nil)) (.ite (.var "stop") (.bool true) (.bool false)))))

/-- `def __sr_lazy(x)` -/
def «__sr_lazy» : MethodDef where
  name := "__sr_lazy"
  params := ["x"]
  body := (.ite (.isA (.var "x") "Lazy__sr") (.var "x") (.call "Lazy__sr.on" [(.var "x")]))

/-- `def odds(xs)` -/
def «odds» : MethodDef where
  name := "odds"
  params := ["xs"]
  body := (.seq (.cassign "seen" (.arr [])) (.seq (.assign "odd" (.seq (.assign "%bp2r" (.call "__sr_lazy" [(.var "xs")])) (.ite (.ite (.isA (.var "%bp2r") "Lazy__sr") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp2r") "Array") (.isA (.var "%bp2r") "Hash")) (.isA (.var "%bp2r") "Range")) (.isA (.var "%bp2r") "Integer")) (.isA (.var "%bp2r") "String")) (.isA (.var "%bp2r") "Enumerator"))) (.sendBlock (.var "%bp2r") "select" [] ["x"] ["x"] (.seq (.send (.cvar "seen") "<<" [(.var "x")]) (.send (.var "x") "odd?" []))) (.sendProc (.var "%bp2r") "select" [] (.procLit false ["x"] ["seen"] (.seq (.send (.cvar "seen") "<<" [(.var "x")]) (.send (.var "x") "odd?" []))))))) (.seq (.pOut [(.cvar "seen")]) (.seq (.pOut [(.send (.var "odd") "first" [(.int 2)]), (.cvar "seen")]) (.seq (.assign "double" (.seq (.assign "%bp1r" (.var "odd")) (.ite (.ite (.isA (.var "%bp1r") "Lazy__sr") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp1r") "Array") (.isA (.var "%bp1r") "Hash")) (.isA (.var "%bp1r") "Range")) (.isA (.var "%bp1r") "Integer")) (.isA (.var "%bp1r") "String")) (.isA (.var "%bp1r") "Enumerator"))) (.sendBlock (.var "%bp1r") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 2))) (.sendProc (.var "%bp1r") "map" [] (.procLit false ["x"] [] (.binop .mul (.var "x") (.int 2))))))) (.pOut [(.send (.var "double") "to_a" []), (.send (.var "double") "first" [])]))))))

/-- `def counting(n)` -/
def «counting» : MethodDef where
  name := "counting"
  params := ["n"]
  body := (.seq (.assign "small" (.seq (.assign "%bp5r" (.seq (.assign "%bp5r" (.call "__sr_lazy" [(.range (.int 1) (.var "n") false)])) (.ite (.ite (.isA (.var "%bp5r") "Lazy__sr") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp5r") "Array") (.isA (.var "%bp5r") "Hash")) (.isA (.var "%bp5r") "Range")) (.isA (.var "%bp5r") "Integer")) (.isA (.var "%bp5r") "String")) (.isA (.var "%bp5r") "Enumerator"))) (.sendBlock (.var "%bp5r") "reject" [] ["__sr_1"] ["__sr_1"] (.send (.var "__sr_1") "even?" [])) (.sendProc (.var "%bp5r") "reject" [] (.procLit false ["__sr_1"] [] (.send (.var "__sr_1") "even?" [])))))) (.ite (.ite (.isA (.var "%bp5r") "Lazy__sr") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp5r") "Array") (.isA (.var "%bp5r") "Hash")) (.isA (.var "%bp5r") "Range")) (.isA (.var "%bp5r") "Integer")) (.isA (.var "%bp5r") "String")) (.isA (.var "%bp5r") "Enumerator"))) (.sendBlock (.var "%bp5r") "take_while" [] ["x"] ["x"] (.opCall .lt (.var "x") (.int 8))) (.sendProc (.var "%bp5r") "take_while" [] (.procLit false ["x"] [] (.opCall .lt (.var "x") (.int 8))))))) (.pOut [(.send (.var "small") "to_a" []), (.send (.seq (.assign "%bp3r" (.var "small")) (.ite (.ite (.isA (.var "%bp3r") "Lazy__sr") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp3r") "Array") (.isA (.var "%bp3r") "Hash")) (.isA (.var "%bp3r") "Range")) (.isA (.var "%bp3r") "Integer")) (.isA (.var "%bp3r") "String")) (.isA (.var "%bp3r") "Enumerator"))) (.sendBlock (.var "%bp3r") "map" [] ["__sr_2"] ["__sr_2"] (.send (.var "__sr_2") "succ" [])) (.sendProc (.var "%bp3r") "map" [] (.procLit false ["__sr_2"] [] (.send (.var "__sr_2") "succ" []))))) "first" [(.int 2)])]))

/-- `tests/programs/stored_lazy.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Lazy__sr»,
  .defn «__sr_lazy_each»,
  .defn «__sr_lazy_steps»,
  .defn «__sr_lazy_flat»,
  .defn «__sr_lazy»,
  .defn «odds»,
  .defn «counting»,
  .expr (.call "odds" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])]),
  .expr (.call "counting" [(.int 20)])]

end SpinelSem.FromRuby.StoredLazy

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StoredLazy.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Lazy__sr` の `def initialize(walk, label, src, many, none = false)` を翻訳した Lean のコード。 -/
def Lazy__sr.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@walk" (← var "walk")
  let _ ← ivarSet "@label" (← var "label")
  let _ ← ivarSet "@src" (← var "src")
  let _ ← ivarSet "@many" (← var "many")
  ivarSet "@none" (← var "none")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«initialize_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«initialize».body = Lazy__sr.«initialize» call := by
  simp only [StoredLazy.Lazy__sr.«initialize», Lazy__sr.«initialize», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def stage(name, walk, many = [false], src = nil, none = @none)` を翻訳した Lean のコード。 -/
def Lazy__sr.«stage» (call : Callee) : RubyM Value := do
  let _ ← cassign "label" (← ivar "@label")
  newObj call "Lazy__sr" [← var "walk", ← procM true [] ["label", "name"] (.interp [(.str "#<Enumerator::Lazy: "), (.send (.cvar "label") "call" []), (.str ":"), (.ite (.isA (.cvar "name") "Proc") (.send (.cvar "name") "call" []) (.cvar "name")), (.str ">")]), ← var "src", ← var "many", ← var "none"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«stage_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«stage».body = Lazy__sr.«stage» call := by
  simp only [StoredLazy.Lazy__sr.«stage», Lazy__sr.«stage», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def got(f, x)` を翻訳した Lean のコード。 -/
def Lazy__sr.«got» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do dispatch call (← ivar "@many") "[]" [← lit 0]) (do orM (do binopM call .lt (← dispatch call (← var "f") "arity" []) (← lit 2)) (do dispatch call (← var "f") "lambda?" []))).truthy then (do
      dispatch call .nil "%oom:a block of Lazy that takes one of several values" []
    ) else (do
      pure .nil
    )
  dispatch call (← var "f") "call" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«got_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«got».body = Lazy__sr.«got» call := by
  simp only [StoredLazy.Lazy__sr.«got», Lazy__sr.«got», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def inspect()` を翻訳した Lean のコード。 -/
def Lazy__sr.«inspect» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@label") "call" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«inspect_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«inspect».body = Lazy__sr.«inspect» call := by
  simp only [StoredLazy.Lazy__sr.«inspect», Lazy__sr.«inspect», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def map(&f)` を翻訳した Lean のコード。 -/
def Lazy__sr.«map» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← cvar "f")).truthy then (do
      raiseCM "ArgumentError" (← strLit "tried to call lazy map without a block")
    ) else (do
      pure .nil
    )
  let _ ← cassign "w" (← ivar "@walk")
  dispatch call (← selfVal) "stage" [← strLit "map", ← procM true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["k", "f"] (.send (.cvar "k") "call" [(.send .self "got" [(.cvar "f"), (.var "x")])]))])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«map_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«map».body = Lazy__sr.«map» call := by
  simp only [StoredLazy.Lazy__sr.«map», Lazy__sr.«map», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def select(&f)` を翻訳した Lean のコード。 -/
def Lazy__sr.«select» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← cvar "f")).truthy then (do
      raiseCM "ArgumentError" (← strLit "tried to call lazy select without a block")
    ) else (do
      pure .nil
    )
  let _ ← cassign "w" (← ivar "@walk")
  dispatch call (← selfVal) "stage" [← strLit "select", ← procM true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.send (.cvar "k") "call" [(.var "x")]) (.bool false)))]), ← ivar "@many"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«select_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«select».body = Lazy__sr.«select» call := by
  simp only [StoredLazy.Lazy__sr.«select», Lazy__sr.«select», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def reject(&f)` を翻訳した Lean のコード。 -/
def Lazy__sr.«reject» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← cvar "f")).truthy then (do
      raiseCM "ArgumentError" (← strLit "tried to call lazy reject without a block")
    ) else (do
      pure .nil
    )
  let _ ← cassign "w" (← ivar "@walk")
  dispatch call (← selfVal) "stage" [← strLit "reject", ← procM true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.bool false) (.send (.cvar "k") "call" [(.var "x")])))]), ← ivar "@many"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«reject_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«reject».body = Lazy__sr.«reject» call := by
  simp only [StoredLazy.Lazy__sr.«reject», Lazy__sr.«reject», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def take_while(&f)` を翻訳した Lean のコード。 -/
def Lazy__sr.«take_while» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← cvar "f")).truthy then (do
      raiseCM "ArgumentError" (← strLit "tried to call lazy take_while without a block")
    ) else (do
      pure .nil
    )
  let _ ← cassign "w" (← ivar "@walk")
  dispatch call (← selfVal) "stage" [← strLit "take_while", ← procM true ["k"] ["w", "f"] (.send (.cvar "w") "call" [(.procLit true ["x"] ["f", "k"] (.ite (.send .self "got" [(.cvar "f"), (.var "x")]) (.send (.cvar "k") "call" [(.var "x")]) (.bool true)))]), ← ivar "@many"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«take_while_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«take_while».body = Lazy__sr.«take_while» call := by
  simp only [StoredLazy.Lazy__sr.«take_while», Lazy__sr.«take_while», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def to_a()` を翻訳した Lean のコード。 -/
def Lazy__sr.«to_a» (call : Callee) : RubyM Value := do
  let _ ← cassign "out" (← arrLit [])
  let _ ← dispatch call (← ivar "@walk") "call" [← procM true ["x"] ["out"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.bool false))]
  cvar "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«to_a_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«to_a».body = Lazy__sr.«to_a» call := by
  simp only [StoredLazy.Lazy__sr.«to_a», Lazy__sr.«to_a», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def first(n = :__sr_unset)` を翻訳した Lean のコード。 -/
def Lazy__sr.«first» (call : Callee) : RubyM Value := do
  let _ ← cassign "out" (← arrLit [])
  let _ ← if (← binopM call .eq (← cvar "n") (← symLit "__sr_unset")).truthy then (do
      let _ ← dispatch call (← ivar "@walk") "call" [← procM true ["x"] ["out"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.bool true))]
      returnM (← dispatch call (← cvar "out") "[]" [← lit 0])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← cvar "n")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Lazy#first with a value other than an Integer" []
    )
  let _ ← if (← dispatch call (← cvar "n") "negative?" []).truthy then (do
      raiseCM "ArgumentError" (← strLit "attempt to take negative size")
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← cvar "n") "zero?" []).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@walk") "call" [← procM true ["x"] ["out", "n"] (.seq (.send (.cvar "out") "<<" [(.var "x")]) (.opCall .ge (.send (.cvar "out") "size" []) (.cvar "n")))]
    )
  cvar "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«first_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«first».body = Lazy__sr.«first» call := by
  simp only [StoredLazy.Lazy__sr.«first», Lazy__sr.«first», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def lazy(*xs)` を翻訳した Lean のコード。 -/
def Lazy__sr.«lazy» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:Lazy#lazy" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«lazy_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«lazy».body = Lazy__sr.«lazy» call := by
  simp only [StoredLazy.Lazy__sr.«lazy», Lazy__sr.«lazy», denote_unfold] <;> rfl

/-- `class Lazy__sr` の `def self.on(src)` を翻訳した Lean のコード。 -/
def Lazy__sr.«self.on» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "Array" (← cvar "src")) (do isAM "Range" (← cvar "src"))) (do isAM "Hash" (← cvar "src"))) (do isAM "Enumerator" (← cvar "src"))) (do isAM "Set" (← cvar "src"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:lazy of this value" []
    )
  let _ ← if (← andM (do andM (do isAM "Range" (← cvar "src")) (do notM (← isAM "Integer" (← dispatch call (← cvar "src") "begin" [])))) (do notM (← isAM "String" (← dispatch call (← cvar "src") "begin" [])))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't iterate from ", ← dispatch call .nil "%conv" [← strLit "%class", ← dispatch call (← cvar "src") "begin" []]])
    ) else (do
      pure .nil
    )
  let _ ← cassign "many" (← arrLit [(.bool false)])
  newObj call "Lazy__sr" [← procM true ["k"] ["src", "many"] (.ite (.isA (.cvar "src") "Enumerator") (.call "__sr_lazy_steps" [(.cvar "src"), (.cvar "many"), (.var "k")]) (.call "__sr_lazy_each" [(.cvar "src"), (.var "k")])), ← procM true [] ["src"] (.interp [(.str "#<Enumerator::Lazy: "), (.send (.cvar "src") "inspect" []), (.str ">")]), ← cvar "src", ← cvar "many"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Lazy__sr.«self.on_eq» (call : Callee) : denote call StoredLazy.Lazy__sr.«self.on».body = Lazy__sr.«self.on» call := by
  simp only [StoredLazy.Lazy__sr.«self.on», Lazy__sr.«self.on», denote_unfold] <;> rfl

/-- `def __sr_lazy_each(src, k)` を翻訳した Lean のコード（引数はローカル変数 `src`, `k`）。 -/
def «__sr_lazy_each» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "src") "each" [] (blockM ["x"] ["x"] (do
    if (← dispatch call (← var "k") "call" [← var "x"]).truthy then
      breakM .nil
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lazy_each_eq» (call : Callee) : denote call StoredLazy.«__sr_lazy_each».body = «__sr_lazy_each» call := by
  simp only [StoredLazy.«__sr_lazy_each», «__sr_lazy_each», denote_unfold] <;> rfl

/-- `def __sr_lazy_steps(src, many, k)` を翻訳した Lean のコード（引数はローカル変数 `src`, `many`, `k`）。 -/
def «__sr_lazy_steps» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "src") "with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← andM (do isAM "Array" (← var "x")) (do dispatch call (← dispatch call (← var "src") "inspect" []) "match?" [← dispatch call (← strLit "_index|with_object|each_pair|Generator") "%regexp" [← lit 0]])).truthy then (do
        dispatch call (← var "many") "[]=" [← lit 0, (.bool true)]
      ) else (do
        pure .nil
      )
    if (← dispatch call (← var "k") "call" [← var "x"]).truthy then
      breakM .nil
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lazy_steps_eq» (call : Callee) : denote call StoredLazy.«__sr_lazy_steps».body = «__sr_lazy_steps» call := by
  simp only [StoredLazy.«__sr_lazy_steps», «__sr_lazy_steps», denote_unfold] <;> rfl

/-- `def __sr_lazy_flat(y, k)` を翻訳した Lean のコード（引数はローカル変数 `y`, `k`）。 -/
def «__sr_lazy_flat» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Array" (← var "y")) (do isAM "Lazy__sr" (← var "y"))).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← var "k") "call" [← var "y"])
    )
  let _ ← assign "stop" (.bool false)
  let _ ← sendBlock call (← (if (← isAM "Array" (← var "y")).truthy then (do var "y") else (do dispatch call (← var "y") "to_a" []))) "each" [] (blockM ["z"] ["z"] (do
    if (← assign "stop" (← dispatch call (← var "k") "call" [← var "z"])).truthy then
      breakM .nil
    else
      pure .nil
  ))
  if (← var "stop").truthy then
    pure (.bool true)
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lazy_flat_eq» (call : Callee) : denote call StoredLazy.«__sr_lazy_flat».body = «__sr_lazy_flat» call := by
  simp only [StoredLazy.«__sr_lazy_flat», «__sr_lazy_flat», denote_unfold] <;> rfl

/-- `def __sr_lazy(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_lazy» (call : Callee) : RubyM Value := do
  if (← isAM "Lazy__sr" (← var "x")).truthy then
    var "x"
  else
    call "Lazy__sr.on" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lazy_eq» (call : Callee) : denote call StoredLazy.«__sr_lazy».body = «__sr_lazy» call := by
  simp only [StoredLazy.«__sr_lazy», «__sr_lazy», denote_unfold] <;> rfl

/-- `def odds(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «odds» (call : Callee) : RubyM Value := do
  let _ ← cassign "seen" (← arrLit [])
  let _ ← assign "odd" (← (do
    let _ ← assign "%bp2r" (← call "__sr_lazy" [← var "xs"])
    (if (← (if (← isAM "Lazy__sr" (← var "%bp2r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp2r")) (do isAM "Hash" (← var "%bp2r"))) (do isAM "Range" (← var "%bp2r"))) (do isAM "Integer" (← var "%bp2r"))) (do isAM "String" (← var "%bp2r"))) (do isAM "Enumerator" (← var "%bp2r"))))).truthy then (do sendBlock call (← var "%bp2r") "select" [] (blockM ["x"] ["x"] (do
      let _ ← dispatch call (← cvar "seen") "<<" [← var "x"]
      dispatch call (← var "x") "odd?" []
    ))) else (do sendProcM call (← var "%bp2r") "select" [] (← procM false ["x"] ["seen"] (.seq (.send (.cvar "seen") "<<" [(.var "x")]) (.send (.var "x") "odd?" []))) true))
  ))
  let _ ← pM call [← cvar "seen"]
  let _ ← pM call [← dispatch call (← var "odd") "first" [← lit 2], ← cvar "seen"]
  let _ ← assign "double" (← (do
    let _ ← assign "%bp1r" (← var "odd")
    (if (← (if (← isAM "Lazy__sr" (← var "%bp1r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp1r")) (do isAM "Hash" (← var "%bp1r"))) (do isAM "Range" (← var "%bp1r"))) (do isAM "Integer" (← var "%bp1r"))) (do isAM "String" (← var "%bp1r"))) (do isAM "Enumerator" (← var "%bp1r"))))).truthy then (do sendBlock call (← var "%bp1r") "map" [] (blockM ["x"] ["x"] (do
      binop .mul (← var "x") (← lit 2)
    ))) else (do sendProcM call (← var "%bp1r") "map" [] (← procM false ["x"] [] (.binop .mul (.var "x") (.int 2))) true))
  ))
  pM call [← dispatch call (← var "double") "to_a" [], ← dispatch call (← var "double") "first" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odds_eq» (call : Callee) : denote call StoredLazy.«odds».body = «odds» call := by
  simp only [StoredLazy.«odds», «odds», denote_unfold] <;> rfl

/-- `def counting(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «counting» (call : Callee) : RubyM Value := do
  let _ ← assign "small" (← (do
    let _ ← assign "%bp5r" (← (do
      let _ ← assign "%bp5r" (← call "__sr_lazy" [← rangeM false (← lit 1) (← var "n")])
      (if (← (if (← isAM "Lazy__sr" (← var "%bp5r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp5r")) (do isAM "Hash" (← var "%bp5r"))) (do isAM "Range" (← var "%bp5r"))) (do isAM "Integer" (← var "%bp5r"))) (do isAM "String" (← var "%bp5r"))) (do isAM "Enumerator" (← var "%bp5r"))))).truthy then (do sendBlock call (← var "%bp5r") "reject" [] (blockM ["__sr_1"] ["__sr_1"] (do
        dispatch call (← var "__sr_1") "even?" []
      ))) else (do sendProcM call (← var "%bp5r") "reject" [] (← procM false ["__sr_1"] [] (.send (.var "__sr_1") "even?" [])) true))
    ))
    (if (← (if (← isAM "Lazy__sr" (← var "%bp5r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp5r")) (do isAM "Hash" (← var "%bp5r"))) (do isAM "Range" (← var "%bp5r"))) (do isAM "Integer" (← var "%bp5r"))) (do isAM "String" (← var "%bp5r"))) (do isAM "Enumerator" (← var "%bp5r"))))).truthy then (do sendBlock call (← var "%bp5r") "take_while" [] (blockM ["x"] ["x"] (do
      binopM call .lt (← var "x") (← lit 8)
    ))) else (do sendProcM call (← var "%bp5r") "take_while" [] (← procM false ["x"] [] (.opCall .lt (.var "x") (.int 8))) true))
  ))
  pM call [← dispatch call (← var "small") "to_a" [], ← dispatch call (← (do
    let _ ← assign "%bp3r" (← var "small")
    (if (← (if (← isAM "Lazy__sr" (← var "%bp3r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp3r")) (do isAM "Hash" (← var "%bp3r"))) (do isAM "Range" (← var "%bp3r"))) (do isAM "Integer" (← var "%bp3r"))) (do isAM "String" (← var "%bp3r"))) (do isAM "Enumerator" (← var "%bp3r"))))).truthy then (do sendBlock call (← var "%bp3r") "map" [] (blockM ["__sr_2"] ["__sr_2"] (do
      dispatch call (← var "__sr_2") "succ" []
    ))) else (do sendProcM call (← var "%bp3r") "map" [] (← procM false ["__sr_2"] [] (.send (.var "__sr_2") "succ" [])) true))
  )) "first" [← lit 2]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «counting_eq» (call : Callee) : denote call StoredLazy.«counting».body = «counting» call := by
  simp only [StoredLazy.«counting», «counting», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StoredLazy.Code
