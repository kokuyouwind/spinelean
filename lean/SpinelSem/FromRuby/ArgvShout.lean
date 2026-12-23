-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/argv_shout.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArgvShout

open SpinelSem

/-- `def shout(s)` -/
def «shout» : MethodDef where
  name := "shout"
  params := ["s"]
  body := (.rescue (.send (.var "s") "<<" [(.str "!")]) [{ classes := ["FrozenError"], var := none }] [(.binop .add (.var "s") (.str "!"))])

/-- `tests/programs/argv_shout.rb` のプログラム全体。`args` は、起動のときに渡した引数の列（`ARGV`）。 -/
def programWith (args : List String) : Program := [
  .defn «shout»,
  .expr (.seq (.constSet "ARGV" (.arr (args.map fun s => .send .nil "%conv" [.str "%freeze", .send (.str s) "%str_new" []]))) (.sendBlock (.const "ARGV") "each" [] ["a"] ["a"] (.seq (.puts [(.call "shout" [(.var "a")])]) (.puts [(.var "a")]))))]

/-- `tests/programs/argv_shout.rb` を引数なしで起動したときのプログラム全体。 -/
def program : Program := programWith []

end SpinelSem.FromRuby.ArgvShout

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArgvShout.Code

open SpinelSem

/-- `def shout(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «shout» (call : Callee) : RubyM Value := do
  rescueM (do
    dispatch call (← var "s") "<<" [← strLit "!"]
  ) [{ classes := ["FrozenError"], var := none }] [
    (do
      binop .add (← var "s") (← strLit "!")
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shout_eq» (call : Callee) : denote call ArgvShout.«shout».body = «shout» call := by
  simp only [ArgvShout.«shout», «shout», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArgvShout.Code
