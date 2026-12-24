-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/level_names.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LevelNames

open SpinelSem

/-- `module LevelNames` の `def self.__sr_1()` -/
def LevelNames.«self.__sr_1» : MethodDef where
  name := "__sr_1"
  params := []
  body := (.send (.const "$__sr_si_LevelNames_names") "[]=" [(.int 0), (.arr [])])

/-- `module LevelNames` の `def self.register(name)` -/
def LevelNames.«self.register» : MethodDef where
  name := "register"
  params := ["name"]
  body := (.seq (.send (.send (.const "$__sr_si_LevelNames_names") "[]" [(.int 0)]) "<<" [(.var "name")]) (.binop .sub (.send (.send (.const "$__sr_si_LevelNames_names") "[]" [(.int 0)]) "size" []) (.int 1)))

/-- `module LevelNames` の `def self.__sr_2()` -/
def LevelNames.«self.__sr_2» : MethodDef where
  name := "__sr_2"
  params := []
  body := (.seq (.call "LevelNames.register" [(.sym "low")]) (.call "LevelNames.register" [(.sym "mid")]))

/-- `module LevelNames` の `def self.name_of(level)` -/
def LevelNames.«self.name_of» : MethodDef where
  name := "name_of"
  params := ["level"]
  body := (.send (.send (.const "$__sr_si_LevelNames_names") "[]" [(.int 0)]) "[]" [(.var "level")])

/-- `module LevelNames` の `def self.__sr_3()` -/
def LevelNames.«self.__sr_3» : MethodDef where
  name := "__sr_3"
  params := []
  body := (.call "LevelNames.register" [(.sym "high")])

/-- `module LevelNames` -/
def «LevelNames» : ClassDef where
  name := "LevelNames"
  members := []
  isModule := true
  smethods := [LevelNames.«self.__sr_1», LevelNames.«self.register», LevelNames.«self.__sr_2», LevelNames.«self.name_of», LevelNames.«self.__sr_3»]

/-- `tests/programs/level_names.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «LevelNames»,
  .expr (.seq (.constSet "$__sr_si_LevelNames_names" (.arr [.nil])) (.call "LevelNames.__sr_1" [])),
  .expr (.call "LevelNames.__sr_2" []),
  .expr (.call "LevelNames.__sr_3" []),
  .expr (.pOut [(.call "LevelNames.name_of" [(.int 0)])]),
  .expr (.pOut [(.call "LevelNames.register" [(.sym "peak")])]),
  .expr (.pOut [(.call "LevelNames.name_of" [(.int 3)])]),
  .expr (.pOut [(.call "LevelNames.name_of" [(.int 9)])])]

end SpinelSem.FromRuby.LevelNames

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LevelNames.Code

open SpinelSem

/-- `module LevelNames` の `def self.__sr_1()` を翻訳した Lean のコード。 -/
def LevelNames.«self.__sr_1» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_si_LevelNames_names") "[]=" [← lit 0, ← arrLit []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem LevelNames.«self.__sr_1_eq» (call : Callee) : denote call LevelNames.LevelNames.«self.__sr_1».body = LevelNames.«self.__sr_1» call := by
  simp only [LevelNames.LevelNames.«self.__sr_1», LevelNames.«self.__sr_1», denote_unfold] <;> rfl

/-- `module LevelNames` の `def self.register(name)` を翻訳した Lean のコード。 -/
def LevelNames.«self.register» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← dispatch call (← constM "$__sr_si_LevelNames_names") "[]" [← lit 0]) "<<" [← var "name"]
  binop .sub (← dispatch call (← dispatch call (← constM "$__sr_si_LevelNames_names") "[]" [← lit 0]) "size" []) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem LevelNames.«self.register_eq» (call : Callee) : denote call LevelNames.LevelNames.«self.register».body = LevelNames.«self.register» call := by
  simp only [LevelNames.LevelNames.«self.register», LevelNames.«self.register», denote_unfold] <;> rfl

/-- `module LevelNames` の `def self.__sr_2()` を翻訳した Lean のコード。 -/
def LevelNames.«self.__sr_2» (call : Callee) : RubyM Value := do
  let _ ← call "LevelNames.register" [← symLit "low"]
  call "LevelNames.register" [← symLit "mid"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem LevelNames.«self.__sr_2_eq» (call : Callee) : denote call LevelNames.LevelNames.«self.__sr_2».body = LevelNames.«self.__sr_2» call := by
  simp only [LevelNames.LevelNames.«self.__sr_2», LevelNames.«self.__sr_2», denote_unfold] <;> rfl

/-- `module LevelNames` の `def self.name_of(level)` を翻訳した Lean のコード。 -/
def LevelNames.«self.name_of» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← constM "$__sr_si_LevelNames_names") "[]" [← lit 0]) "[]" [← var "level"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem LevelNames.«self.name_of_eq» (call : Callee) : denote call LevelNames.LevelNames.«self.name_of».body = LevelNames.«self.name_of» call := by
  simp only [LevelNames.LevelNames.«self.name_of», LevelNames.«self.name_of», denote_unfold] <;> rfl

/-- `module LevelNames` の `def self.__sr_3()` を翻訳した Lean のコード。 -/
def LevelNames.«self.__sr_3» (call : Callee) : RubyM Value := do
  call "LevelNames.register" [← symLit "high"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem LevelNames.«self.__sr_3_eq» (call : Callee) : denote call LevelNames.LevelNames.«self.__sr_3».body = LevelNames.«self.__sr_3» call := by
  simp only [LevelNames.LevelNames.«self.__sr_3», LevelNames.«self.__sr_3», denote_unfold] <;> rfl

end SpinelSem.FromRuby.LevelNames.Code
