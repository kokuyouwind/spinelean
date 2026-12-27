-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/swapped_codec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SwappedCodec

open SpinelSem

/-- `def __sr_module_or_class(x)` -/
def «__sr_module_or_class» : MethodDef where
  name := "__sr_module_or_class"
  params := ["x"]
  body := (.seq (.assign "k" (.send .nil "%conv" [(.str "%class"), (.var "x")])) (.ite (.andOp (.binop .eq (.var "k") (.send .nil "%conv" [(.str "%class_const"), (.str "Class")])) (.send (.arr [(.str "ShiftCodec"), (.str "MirrorCodec"), (.str "Comparable")]) "include?" [(.send (.var "x") "name" [])])) (.send .nil "%conv" [(.str "%class_const"), (.str "Module")]) (.var "k")))

/-- `class ShiftCodec` の `def self.encode(n, key)` -/
def ShiftCodec.«self.encode» : MethodDef where
  name := "encode"
  params := ["n", "key"]
  body := (.binop .add (.var "n") (.var "key"))

/-- `class ShiftCodec` の `def self.decode(n, key)` -/
def ShiftCodec.«self.decode» : MethodDef where
  name := "decode"
  params := ["n", "key"]
  body := (.binop .sub (.var "n") (.var "key"))

/-- `class ShiftCodec` -/
def «ShiftCodec» : ClassDef where
  name := "ShiftCodec"
  members := []
  smethods := [ShiftCodec.«self.encode», ShiftCodec.«self.decode»]

/-- `class MirrorCodec` の `def self.encode(n, key)` -/
def MirrorCodec.«self.encode» : MethodDef where
  name := "encode"
  params := ["n", "key"]
  body := (.binop .sub (.var "key") (.var "n"))

/-- `class MirrorCodec` の `def self.decode(n, key)` -/
def MirrorCodec.«self.decode» : MethodDef where
  name := "decode"
  params := ["n", "key"]
  body := (.binop .sub (.var "key") (.var "n"))

/-- `class MirrorCodec` -/
def «MirrorCodec» : ClassDef where
  name := "MirrorCodec"
  members := []
  smethods := [MirrorCodec.«self.encode», MirrorCodec.«self.decode»]

/-- `def round_trip(codec, n, key)` -/
def «round_trip» : MethodDef where
  name := "round_trip"
  params := ["codec", "n", "key"]
  body := (.send (.var "codec") "decode" [(.send (.var "codec") "encode" [(.var "n"), (.var "key")]), (.var "key")])

/-- `tests/programs/swapped_codec.rb` のプログラム全体。`args` は、起動のときに渡した引数の列（`ARGV`）。 -/
def programWith (args : List String) : Program := [
  .defn «__sr_module_or_class»,
  .classDef «ShiftCodec»,
  .classDef «MirrorCodec»,
  .defn «round_trip»,
  .expr (.seq (.constSet "ARGV" (.arr (args.map .str))) (.sendBlock (.arr [(.send .nil "%conv" [(.str "%class_const"), (.str "ShiftCodec")]), (.send .nil "%conv" [(.str "%class_const"), (.str "MirrorCodec")])]) "each" [] ["codec"] ["codec"] (.puts [(.interp [(.var "codec"), (.str " "), (.call "__sr_module_or_class" [(.var "codec")]), (.str " "), (.send (.var "codec") "encode" [(.int 5), (.int 3)]), (.str " "), (.call "round_trip" [(.var "codec"), (.int 5), (.int 3)])])]))),
  .expr (.assign "chosen" (.ite (.send (.const "ARGV") "empty?" []) (.send .nil "%conv" [(.str "%class_const"), (.str "MirrorCodec")]) (.send .nil "%conv" [(.str "%class_const"), (.str "ShiftCodec")]))),
  .expr (.puts [(.binop .eq (.var "chosen") (.send .nil "%conv" [(.str "%class_const"), (.str "MirrorCodec")]))]),
  .expr (.puts [(.send (.send (.arr [(.int 1), (.str "a"), (.sym "b"), .nil]) "grep" [(.send .nil "%conv" [(.str "%class_const"), (.str "Comparable")])]) "size" [])])]

/-- `tests/programs/swapped_codec.rb` を引数なしで起動したときのプログラム全体。 -/
def program : Program := programWith []

end SpinelSem.FromRuby.SwappedCodec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SwappedCodec.Code

open SpinelSem

/-- `def __sr_module_or_class(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_module_or_class» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← dispatch call .nil "%conv" [← strLit "%class", ← var "x"])
  if (← andM (do binop .eq (← var "k") (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Class"])) (do dispatch call (← arrLit [← strLit "ShiftCodec", ← strLit "MirrorCodec", ← strLit "Comparable"]) "include?" [← dispatch call (← var "x") "name" []])).truthy then
    dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Module"]
  else
    var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_module_or_class_eq» (call : Callee) : denote call SwappedCodec.«__sr_module_or_class».body = «__sr_module_or_class» call := by
  simp only [SwappedCodec.«__sr_module_or_class», «__sr_module_or_class», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class ShiftCodec` の `def self.encode(n, key)` を翻訳した Lean のコード。 -/
def ShiftCodec.«self.encode» (call : Callee) : RubyM Value := do
  binop .add (← var "n") (← var "key")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ShiftCodec.«self.encode_eq» (call : Callee) : denote call SwappedCodec.ShiftCodec.«self.encode».body = ShiftCodec.«self.encode» call := by
  simp only [SwappedCodec.ShiftCodec.«self.encode», ShiftCodec.«self.encode», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class ShiftCodec` の `def self.decode(n, key)` を翻訳した Lean のコード。 -/
def ShiftCodec.«self.decode» (call : Callee) : RubyM Value := do
  binop .sub (← var "n") (← var "key")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ShiftCodec.«self.decode_eq» (call : Callee) : denote call SwappedCodec.ShiftCodec.«self.decode».body = ShiftCodec.«self.decode» call := by
  simp only [SwappedCodec.ShiftCodec.«self.decode», ShiftCodec.«self.decode», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MirrorCodec` の `def self.encode(n, key)` を翻訳した Lean のコード。 -/
def MirrorCodec.«self.encode» (call : Callee) : RubyM Value := do
  binop .sub (← var "key") (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MirrorCodec.«self.encode_eq» (call : Callee) : denote call SwappedCodec.MirrorCodec.«self.encode».body = MirrorCodec.«self.encode» call := by
  simp only [SwappedCodec.MirrorCodec.«self.encode», MirrorCodec.«self.encode», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MirrorCodec` の `def self.decode(n, key)` を翻訳した Lean のコード。 -/
def MirrorCodec.«self.decode» (call : Callee) : RubyM Value := do
  binop .sub (← var "key") (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MirrorCodec.«self.decode_eq» (call : Callee) : denote call SwappedCodec.MirrorCodec.«self.decode».body = MirrorCodec.«self.decode» call := by
  simp only [SwappedCodec.MirrorCodec.«self.decode», MirrorCodec.«self.decode», denote_unfold] <;> rfl

/-- `def round_trip(codec, n, key)` を翻訳した Lean のコード（引数はローカル変数 `codec`, `n`, `key`）。 -/
def «round_trip» (call : Callee) : RubyM Value := do
  dispatch call (← var "codec") "decode" [← dispatch call (← var "codec") "encode" [← var "n", ← var "key"], ← var "key"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «round_trip_eq» (call : Callee) : denote call SwappedCodec.«round_trip».body = «round_trip» call := by
  simp only [SwappedCodec.«round_trip», «round_trip», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SwappedCodec.Code
