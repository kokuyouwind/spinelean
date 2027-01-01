import SpinelSem.SpecSupport

/-!
# クラスの表を持つ意味論で書いた定理の例

クラスの表を作る読み方（まだ読む側にはつないでいない）が読んだ次のプログラムについて、全体の出力の定理が今までと同じ手順（`run_output`）で証明できることと、
値がわからない引数でもメソッドの行き先がカーネルの計算で決まることを確かめる（docs/decisions/2027-01-01-class-world.md）。
プログラムの項と読める Lean のコードは、`spinel-sem lean-src` が作ったものをそのまま置いた。

```ruby
class Animal
  attr_reader :name
  def initialize(name)
    @name = name
  end
  def label = name + "!"
end
class Dog < Animal
  def label = "dog " + super
end
puts Dog.new("pochi").label
```
-/

namespace SpinelSem.FromRuby.ClassWorldExample

open SpinelSem

/-- `def __wb0(self, %cref, %me, %kw, %blk)` -/
def «__wb0» : MethodDef where
  name := "__wb0"
  params := ["self", "%cref", "%me", "%kw", "%blk"]
  body := (.seq (.call "%world" [(.sym "send"), .self, (.sym "attr_reader"), (.bool true), .nil, .nil, (.sym "name")]) (.seq (.call "%world" [(.sym "def"), (.call "%world" [(.sym "crefcls"), (.cvar "%cref")]), (.sym "initialize"), (.str "__wb1"), (.str "1|0|0|0|0|||0"), (.cvar "%cref"), (.bool true)]) (.call "%world" [(.sym "def"), (.call "%world" [(.sym "crefcls"), (.cvar "%cref")]), (.sym "label"), (.str "__wb2"), (.str "0|0|0|0|0|||0"), (.cvar "%cref"), (.bool true)])))

/-- `def __wb1(self, %cref, %me, %kw, %blk, name)` -/
def «__wb1» : MethodDef where
  name := "__wb1"
  params := ["self", "%cref", "%me", "%kw", "%blk", "name"]
  body := (.call "%world" [(.sym "ivset"), .self, (.sym "@name"), (.cvar "name")])

/-- `def __wb2(self, %cref, %me, %kw, %blk)` -/
def «__wb2» : MethodDef where
  name := "__wb2"
  params := ["self", "%cref", "%me", "%kw", "%blk"]
  body := (.call "%world" [(.sym "send"), (.call "%world" [(.sym "send"), .self, (.sym "name"), (.sym "v"), .nil, .nil]), (.sym "+"), (.bool false), .nil, .nil, (.str "!")])

/-- `def __wb3(self, %cref, %me, %kw, %blk)` -/
def «__wb3» : MethodDef where
  name := "__wb3"
  params := ["self", "%cref", "%me", "%kw", "%blk"]
  body := (.call "%world" [(.sym "def"), (.call "%world" [(.sym "crefcls"), (.cvar "%cref")]), (.sym "label"), (.str "__wb4"), (.str "0|0|0|0|0|||0"), (.cvar "%cref"), (.bool true)])

/-- `def __wb4(self, %cref, %me, %kw, %blk)` -/
def «__wb4» : MethodDef where
  name := "__wb4"
  params := ["self", "%cref", "%me", "%kw", "%blk"]
  body := (.call "%world" [(.sym "send"), (.str "dog "), (.sym "+"), (.bool false), .nil, .nil, (.call "%world" [(.sym "super"), .self, (.cvar "%me"), .nil, (.cvar "%blk"), (.arr [])])])

/-- `x.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__wb0»,
  .defn «__wb1»,
  .defn «__wb2»,
  .defn «__wb3»,
  .defn «__wb4»,
  .expr (.assign "self" (.call "%world" [(.sym "init")])),
  .expr (.assign "%cref" .nil),
  .expr (.assign "%me" .nil),
  .expr (.assign "%kw" .nil),
  .expr (.assign "%blk" .nil),
  .expr (.call "%world" [(.sym "body"), (.call "%world" [(.sym "open"), (.call "%world" [(.sym "crefcls"), (.cvar "%cref")]), (.sym "Animal"), (.bool false), (.sym "%none"), (.bool false)]), (.cvar "%cref"), (.str "__wb0")]),
  .expr (.call "%world" [(.sym "body"), (.call "%world" [(.sym "open"), (.call "%world" [(.sym "crefcls"), (.cvar "%cref")]), (.sym "Dog"), (.bool false), (.call "%world" [(.sym "const"), (.cvar "%cref"), (.sym "Animal"), (.bool false)]), (.bool false)]), (.cvar "%cref"), (.str "__wb3")]),
  .expr (.call "%world" [(.sym "send"), .self, (.sym "puts"), (.bool true), .nil, .nil, (.call "%world" [(.sym "send"), (.call "%world" [(.sym "send"), (.call "%world" [(.sym "const"), (.cvar "%cref"), (.sym "Dog"), (.bool false)]), (.sym "new"), (.bool false), .nil, .nil, (.str "pochi")]), (.sym "label"), (.bool false), .nil, .nil])])]

end SpinelSem.FromRuby.ClassWorldExample

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ClassWorldExample.Code

open SpinelSem

/-- `def __wb0(self, %cref, %me, %kw, %blk)` を翻訳した Lean のコード（引数はローカル変数 `self`, `%cref`, `%me`, `%kw`, `%blk`）。 -/
def «__wb0» (call : Callee) : RubyM Value := do
  let _ ← call "%world" [← symLit "send", ← selfVal, ← symLit "attr_reader", (.bool true), .nil, .nil, ← symLit "name"]
  let _ ← call "%world" [← symLit "def", ← call "%world" [← symLit "crefcls", ← cvar "%cref"], ← symLit "initialize", ← strLit "__wb1", ← strLit "1|0|0|0|0|||0", ← cvar "%cref", (.bool true)]
  call "%world" [← symLit "def", ← call "%world" [← symLit "crefcls", ← cvar "%cref"], ← symLit "label", ← strLit "__wb2", ← strLit "0|0|0|0|0|||0", ← cvar "%cref", (.bool true)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__wb0_eq» (call : Callee) : denote call ClassWorldExample.«__wb0».body = «__wb0» call := by
  simp only [ClassWorldExample.«__wb0», «__wb0», denote_unfold] <;> rfl

/-- `def __wb1(self, %cref, %me, %kw, %blk, name)` を翻訳した Lean のコード（引数はローカル変数 `self`, `%cref`, `%me`, `%kw`, `%blk`, `name`）。 -/
def «__wb1» (call : Callee) : RubyM Value := do
  call "%world" [← symLit "ivset", ← selfVal, ← symLit "@name", ← cvar "name"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__wb1_eq» (call : Callee) : denote call ClassWorldExample.«__wb1».body = «__wb1» call := by
  simp only [ClassWorldExample.«__wb1», «__wb1», denote_unfold] <;> rfl

/-- `def __wb2(self, %cref, %me, %kw, %blk)` を翻訳した Lean のコード（引数はローカル変数 `self`, `%cref`, `%me`, `%kw`, `%blk`）。 -/
def «__wb2» (call : Callee) : RubyM Value := do
  call "%world" [← symLit "send", ← call "%world" [← symLit "send", ← selfVal, ← symLit "name", ← symLit "v", .nil, .nil], ← symLit "+", (.bool false), .nil, .nil, ← strLit "!"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__wb2_eq» (call : Callee) : denote call ClassWorldExample.«__wb2».body = «__wb2» call := by
  simp only [ClassWorldExample.«__wb2», «__wb2», denote_unfold] <;> rfl

/-- `def __wb3(self, %cref, %me, %kw, %blk)` を翻訳した Lean のコード（引数はローカル変数 `self`, `%cref`, `%me`, `%kw`, `%blk`）。 -/
def «__wb3» (call : Callee) : RubyM Value := do
  call "%world" [← symLit "def", ← call "%world" [← symLit "crefcls", ← cvar "%cref"], ← symLit "label", ← strLit "__wb4", ← strLit "0|0|0|0|0|||0", ← cvar "%cref", (.bool true)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__wb3_eq» (call : Callee) : denote call ClassWorldExample.«__wb3».body = «__wb3» call := by
  simp only [ClassWorldExample.«__wb3», «__wb3», denote_unfold] <;> rfl

/-- `def __wb4(self, %cref, %me, %kw, %blk)` を翻訳した Lean のコード（引数はローカル変数 `self`, `%cref`, `%me`, `%kw`, `%blk`）。 -/
def «__wb4» (call : Callee) : RubyM Value := do
  call "%world" [← symLit "send", ← strLit "dog ", ← symLit "+", (.bool false), .nil, .nil, ← call "%world" [← symLit "super", ← selfVal, ← cvar "%me", .nil, ← cvar "%blk", ← arrLit []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__wb4_eq» (call : Callee) : denote call ClassWorldExample.«__wb4».body = «__wb4» call := by
  simp only [ClassWorldExample.«__wb4», «__wb4», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ClassWorldExample.Code

namespace SpinelSem.ClassWorldExample

open SpinelSem SpinelSem.FromRuby

/-- 継承・`attr_reader`・`super` を使うプログラムの全体の出力（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ClassWorldExample.program = { stdout := "dog pochi!\n", error := none } := by
  exact program_output_of_run (F := 60) (by run_output) (by simp)

open Lean Elab Tactic Meta in
/-- 右辺で `rfl` とし、両辺が計算で等しいことはカーネルに確かめさせる（変数があってもよい `kernel_rfl`） -/
local elab "kernel_rfl_open" : tactic => do
  let g ← getMainGoal
  let some (_, _, r) := (← instantiateMVars (← g.getType)).eq? | throwError "kernel_rfl_open: 等式でない"
  g.assign (← mkEqRefl r)

/-- クラスの定義をすべて実行した後の `Dog.new(n)` は、`n` が何の整数でも `Dog` のオブジェクトになる -/
theorem new_open (n : Int) :
    Env.lookup (runTop .cruby 60 [] (ClassWorldExample.program.dropLast ++
      [.expr (.assign "d" (.call "%world" [.sym "send", .call "%world" [.sym "const", .cvar "%cref", .sym "Dog", .bool false], .sym "new",
        .bool false, .nil, .nil, .int n]))]) { env := [], out := [] }).2.env "d" = .ref "%w:Dog" 6 := by
  kernel_rfl_open

end SpinelSem.ClassWorldExample
