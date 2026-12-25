-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/env_defaults.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.EnvDefaults

open SpinelSem

/-- `class Env__sr` の `def __sr_library()` -/
def Env__sr.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class Env__sr` の `def __sr_string(x)` -/
def Env__sr.«__sr_string» : MethodDef where
  name := "__sr_string"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "String") (.ret (.var "x")) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_text" [(.send (.var "x") "inspect" [])]), (.str " into String")])) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "Numeric") (.isA (.var "x") "Symbol")) (.isA (.var "x") "Array")) (.isA (.var "x") "Hash")) (.isA (.var "x") "Range")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " into String")])) .nil) (.send .self "__sr_env_unknown" [(.var "x"), (.str "String")]))))

/-- `class Env__sr` の `def __sr_env_unknown(x, name)` -/
def Env__sr.«__sr_env_unknown» : MethodDef where
  name := "__sr_env_unknown"
  params := ["x", "name"]
  body := (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " into "), (.call "__sr_text" [(.var "name")])]))

/-- `class Env__sr` の `def __sr_name(x)` -/
def Env__sr.«__sr_name» : MethodDef where
  name := "__sr_name"
  params := ["x"]
  body := (.seq (.assign "s" (.send .self "__sr_string" [(.var "x")])) (.seq (.ite (.send (.var "s") "include?" [(.str "\x00")]) (.raiseC "ArgumentError" (.str "bad environment variable name: contains null byte")) .nil) (.seq (.ite (.orOp (.send (.var "s") "ascii_only?" []) (.binop .eq (.send (.var "s") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "UTF-8")]))) .nil (.send .nil "%oom:an ENV name that is not in UTF-8" [])) (.var "s"))))

/-- `class Env__sr` の `def __sr_put(k, v)` -/
def Env__sr.«__sr_put» : MethodDef where
  name := "__sr_put"
  params := ["k", "v"]
  body := (.seq (.ite (.isA (.var "v") "NilClass") (.seq (.send (.const "ENV") "delete" [(.send .self "__sr_name" [(.var "k")])]) (.ret .nil)) .nil) (.seq (.assign "n" (.send .self "__sr_string" [(.var "k")])) (.seq (.assign "s" (.send .self "__sr_string" [(.var "v")])) (.seq (.send .self "__sr_name" [(.var "n")]) (.seq (.ite (.send (.var "s") "include?" [(.str "\x00")]) (.raiseC "ArgumentError" (.str "bad environment variable value: contains null byte")) .nil) (.seq (.ite (.orOp (.send (.var "n") "empty?" []) (.send (.var "n") "include?" [(.str "=")])) (.send .nil "%oom:setenv that fails with Errno::EINVAL" []) .nil) (.seq (.ite (.orOp (.send (.var "s") "ascii_only?" []) (.binop .eq (.send (.var "s") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "UTF-8")]))) .nil (.send .nil "%oom:an ENV value that is not in UTF-8" [])) (.seq (.call "__sr_aset" [(.const "ENV"), (.send .nil "%conv" [(.str "%freeze"), (.send (.interp [(.call "__sr_text" [(.var "n")])]) "%str_new" [])]), (.send .nil "%conv" [(.str "%freeze"), (.send (.interp [(.call "__sr_text" [(.var "s")])]) "%str_new" [])])]) (.var "v")))))))))

/-- `class Env__sr` の `def __sr_pairs()` -/
def Env__sr.«__sr_pairs» : MethodDef where
  name := "__sr_pairs"
  params := []
  body := (.sendBlock (.const "ENV") "map" [] ["k", "v"] ["k", "v"] (.arr [(.var "k"), (.var "v")]))

/-- `class Env__sr` の `def __sr_op_aref(k)` -/
def Env__sr.«__sr_op_aref» : MethodDef where
  name := "__sr_op_aref"
  params := ["k"]
  body := (.call "__sr_aref" [(.const "ENV"), (.send .self "__sr_name" [(.var "k")])])

/-- `class Env__sr` の `def __sr_op_aset(k, v)` -/
def Env__sr.«__sr_op_aset» : MethodDef where
  name := "__sr_op_aset"
  params := ["k", "v"]
  body := (.send .self "__sr_put" [(.var "k"), (.var "v")])

/-- `class Env__sr` の `def key?(k)` -/
def Env__sr.«key?» : MethodDef where
  name := "key?"
  params := ["k"]
  body := (.send (.const "ENV") "key?" [(.send .self "__sr_name" [(.var "k")])])

/-- `class Env__sr` の `def include?(k)` -/
def Env__sr.«include?» : MethodDef where
  name := "include?"
  params := ["k"]
  body := (.send (.const "ENV") "key?" [(.send .self "__sr_name" [(.var "k")])])

/-- `class Env__sr` の `def delete(k)` -/
def Env__sr.«delete» : MethodDef where
  name := "delete"
  params := ["k"]
  body := (.seq (.assign "n" (.send .self "__sr_name" [(.var "k")])) (.seq (.ite (.send (.const "ENV") "key?" [(.var "n")]) (.ret (.send (.const "ENV") "delete" [(.var "n")])) .nil) (.ite .blockGiven (.yield [(.var "k")]) .nil)))

/-- `class Env__sr` の `def size()` -/
def Env__sr.«size» : MethodDef where
  name := "size"
  params := []
  body := (.send (.const "ENV") "size" [])

/-- `class Env__sr` の `def empty?()` -/
def Env__sr.«empty?» : MethodDef where
  name := "empty?"
  params := []
  body := (.send (.const "ENV") "empty?" [])

/-- `class Env__sr` の `def to_h()` -/
def Env__sr.«to_h» : MethodDef where
  name := "to_h"
  params := []
  body := (.seq (.ite .blockGiven .nil (.ret (.send (.const "ENV") "merge" [(.hash [.nil])]))) (.seq (.assign "ps" (.sendBlock (.send .self "__sr_pairs" []) "map" [] ["x"] ["x"] (.yield [(.call "__sr_aref" [(.var "x"), (.int 0)]), (.call "__sr_aref" [(.var "x"), (.int 1)])]))) (.seq (.sendBlock (.var "ps") "each" [] ["x"] ["x"] (.ite (.andOp (.isA (.var "x") "Array") (.binop .eq (.send (.var "x") "size" []) (.int 2))) .nil (.send .nil "%oom:ENV.to_h with a block that does not return a pair" []))) (.send (.var "ps") "to_h" []))))

/-- `class Env__sr` の `def __sr_op_to_s()` -/
def Env__sr.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := []
  body := (.str "ENV")

/-- `class Env__sr` の `def inspect()` -/
def Env__sr.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send (.const "ENV") "inspect" [])

/-- `class Env__sr` の `def each()` -/
def Env__sr.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.send .nil "%oom:ENV.each without a block" [])) (.seq (.sendBlock (.send .self "__sr_pairs" []) "each" [] ["x"] ["x"] (.yield [(.var "x")])) .self))

/-- `class Env__sr` -/
def «Env__sr» : ClassDef where
  name := "Env__sr"
  members := [.defn Env__sr.«__sr_library», .defn Env__sr.«__sr_string», .defn Env__sr.«__sr_env_unknown», .defn Env__sr.«__sr_name», .defn Env__sr.«__sr_put», .defn Env__sr.«__sr_pairs», .defn Env__sr.«__sr_op_aref», .defn Env__sr.«__sr_op_aset», .defn Env__sr.«key?», .defn Env__sr.«include?», .defn Env__sr.«delete», .defn Env__sr.«size», .defn Env__sr.«empty?», .defn Env__sr.«to_h», .defn Env__sr.«__sr_op_to_s», .defn Env__sr.«inspect», .defn Env__sr.«each»]
  includes := ["Enumerable"]

/-- `def __sr_text(r)` -/
def «__sr_text» : MethodDef where
  name := "__sr_text"
  params := ["r"]
  body := (.seq (.ite (.isA (.var "r") "Env__sr") .nil (.ret (.var "r"))) (.seq (.assign "s" (.send (.var "r") "__sr_op_to_s" [])) (.ite (.isA (.var "s") "String") (.var "s") (.send .nil "%oom:a to_s that does not return a String" []))))

/-- `def __sr_aset(r, a, b)` -/
def «__sr_aset» : MethodDef where
  name := "__sr_aset"
  params := ["r", "a", "b"]
  body := (.seq (.ite (.isA (.var "r") "Env__sr") (.send (.var "r") "__sr_op_aset" [(.var "a"), (.var "b")]) (.send (.var "r") "[]=" [(.var "a"), (.var "b")])) (.var "b"))

/-- `def __sr_aref(r, a)` -/
def «__sr_aref» : MethodDef where
  name := "__sr_aref"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Env__sr") (.send (.var "r") "__sr_op_aref" [(.var "a")]) (.send (.var "r") "[]" [(.var "a")]))

/-- `def fill_env(env, defaults)` -/
def «fill_env» : MethodDef where
  name := "fill_env"
  params := ["env", "defaults"]
  body := (.seq (.sendBlock (.var "defaults") "each" [] ["name", "value"] ["name", "value"] (.ite (.send (.var "env") "key?" [(.var "name")]) .nil (.call "__sr_aset" [(.var "env"), (.var "name"), (.var "value")]))) (.var "env"))

/-- `tests/programs/env_defaults.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数）。 -/
def programWith (input : ProgramInput) : Program := [
  .classDef «Env__sr»,
  .defn «__sr_text»,
  .defn «__sr_aset»,
  .defn «__sr_aref»,
  .expr (.seq (.constSet "ENV" (.hash (envExprs (.str) input.env))) (.constSet "ENV__sr" (.new "Env__sr" []))),
  .defn «fill_env»,
  .expr (.call "__sr_aset" [(.const "ENV__sr"), (.str "MODE"), (.str "fast")]),
  .expr (.call "fill_env" [(.const "ENV__sr"), (.hash [.nil, (.str "MODE"), (.str "slow"), (.str "LEVEL"), (.str "1")])]),
  .expr (.pOut [(.send (.const "ENV__sr") "to_h" [])])]

/-- `tests/programs/env_defaults.rb` を、引数も標準入力も環境変数もなしで起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.EnvDefaults

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnvDefaults.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Env__sr` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_library_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_library».body = Env__sr.«__sr_library» call := by
  simp only [EnvDefaults.Env__sr.«__sr_library», Env__sr.«__sr_library», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_string(x)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_string» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_text" [← dispatch call (← var "x") "inspect" []], ← strLit " into String"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "Numeric" (← var "x")) (do isAM "Symbol" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Hash" (← var "x"))) (do isAM "Range" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " into String"])
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_env_unknown" [← var "x", ← strLit "String"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_string_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_string».body = Env__sr.«__sr_string» call := by
  simp only [EnvDefaults.Env__sr.«__sr_string», Env__sr.«__sr_string», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_env_unknown(x, name)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_env_unknown» (call : Callee) : RubyM Value := do
  raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " into ", ← call "__sr_text" [← var "name"]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_env_unknown_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_env_unknown».body = Env__sr.«__sr_env_unknown» call := by
  simp only [EnvDefaults.Env__sr.«__sr_env_unknown», Env__sr.«__sr_env_unknown», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_name(x)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_name» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← selfVal) "__sr_string" [← var "x"])
  let _ ← if (← dispatch call (← var "s") "include?" [← strLit "\x00"]).truthy then (do
      raiseCM "ArgumentError" (← strLit "bad environment variable name: contains null byte")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do dispatch call (← var "s") "ascii_only?" []) (do binop .eq (← dispatch call (← var "s") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "UTF-8"]))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:an ENV name that is not in UTF-8" []
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_name_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_name».body = Env__sr.«__sr_name» call := by
  simp only [EnvDefaults.Env__sr.«__sr_name», Env__sr.«__sr_name», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_put(k, v)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_put» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "v")).truthy then (do
      let _ ← dispatch call (← constM "ENV") "delete" [← dispatch call (← selfVal) "__sr_name" [← var "k"]]
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← dispatch call (← selfVal) "__sr_string" [← var "k"])
  let _ ← assign "s" (← dispatch call (← selfVal) "__sr_string" [← var "v"])
  let _ ← dispatch call (← selfVal) "__sr_name" [← var "n"]
  let _ ← if (← dispatch call (← var "s") "include?" [← strLit "\x00"]).truthy then (do
      raiseCM "ArgumentError" (← strLit "bad environment variable value: contains null byte")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do dispatch call (← var "n") "empty?" []) (do dispatch call (← var "n") "include?" [← strLit "="])).truthy then (do
      dispatch call .nil "%oom:setenv that fails with Errno::EINVAL" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do dispatch call (← var "s") "ascii_only?" []) (do binop .eq (← dispatch call (← var "s") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "UTF-8"]))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:an ENV value that is not in UTF-8" []
    )
  let _ ← call "__sr_aset" [← constM "ENV", ← dispatch call .nil "%conv" [← strLit "%freeze", ← dispatch call (← interp [← call "__sr_text" [← var "n"]]) "%str_new" []], ← dispatch call .nil "%conv" [← strLit "%freeze", ← dispatch call (← interp [← call "__sr_text" [← var "s"]]) "%str_new" []]]
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_put_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_put».body = Env__sr.«__sr_put» call := by
  simp only [EnvDefaults.Env__sr.«__sr_put», Env__sr.«__sr_put», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_pairs()` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_pairs» (call : Callee) : RubyM Value := do
  sendBlock call (← constM "ENV") "map" [] (blockM ["k", "v"] ["k", "v"] (do
    arrLit [← var "k", ← var "v"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_pairs_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_pairs».body = Env__sr.«__sr_pairs» call := by
  simp only [EnvDefaults.Env__sr.«__sr_pairs», Env__sr.«__sr_pairs», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_op_aref(k)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_op_aref» (call : Callee) : RubyM Value := do
  call "__sr_aref" [← constM "ENV", ← dispatch call (← selfVal) "__sr_name" [← var "k"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_op_aref_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_op_aref».body = Env__sr.«__sr_op_aref» call := by
  simp only [EnvDefaults.Env__sr.«__sr_op_aref», Env__sr.«__sr_op_aref», denote_unfold] <;> rfl

/-- `class Env__sr` の `def __sr_op_aset(k, v)` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_op_aset» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_put" [← var "k", ← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_op_aset_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_op_aset».body = Env__sr.«__sr_op_aset» call := by
  simp only [EnvDefaults.Env__sr.«__sr_op_aset», Env__sr.«__sr_op_aset», denote_unfold] <;> rfl

/-- `class Env__sr` の `def key?(k)` を翻訳した Lean のコード。 -/
def Env__sr.«key?» (call : Callee) : RubyM Value := do
  dispatch call (← constM "ENV") "key?" [← dispatch call (← selfVal) "__sr_name" [← var "k"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«key?_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«key?».body = Env__sr.«key?» call := by
  simp only [EnvDefaults.Env__sr.«key?», Env__sr.«key?», denote_unfold] <;> rfl

/-- `class Env__sr` の `def include?(k)` を翻訳した Lean のコード。 -/
def Env__sr.«include?» (call : Callee) : RubyM Value := do
  dispatch call (← constM "ENV") "key?" [← dispatch call (← selfVal) "__sr_name" [← var "k"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«include?_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«include?».body = Env__sr.«include?» call := by
  simp only [EnvDefaults.Env__sr.«include?», Env__sr.«include?», denote_unfold] <;> rfl

/-- `class Env__sr` の `def delete(k)` を翻訳した Lean のコード。 -/
def Env__sr.«delete» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← selfVal) "__sr_name" [← var "k"])
  let _ ← if (← dispatch call (← constM "ENV") "key?" [← var "n"]).truthy then (do
      returnM (← dispatch call (← constM "ENV") "delete" [← var "n"])
    ) else (do
      pure .nil
    )
  if (← blockGivenM).truthy then
    yieldM [← var "k"]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«delete_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«delete».body = Env__sr.«delete» call := by
  simp only [EnvDefaults.Env__sr.«delete», Env__sr.«delete», denote_unfold] <;> rfl

/-- `class Env__sr` の `def size()` を翻訳した Lean のコード。 -/
def Env__sr.«size» (call : Callee) : RubyM Value := do
  dispatch call (← constM "ENV") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«size_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«size».body = Env__sr.«size» call := by
  simp only [EnvDefaults.Env__sr.«size», Env__sr.«size», denote_unfold] <;> rfl

/-- `class Env__sr` の `def empty?()` を翻訳した Lean のコード。 -/
def Env__sr.«empty?» (call : Callee) : RubyM Value := do
  dispatch call (← constM "ENV") "empty?" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«empty?_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«empty?».body = Env__sr.«empty?» call := by
  simp only [EnvDefaults.Env__sr.«empty?», Env__sr.«empty?», denote_unfold] <;> rfl

/-- `class Env__sr` の `def to_h()` を翻訳した Lean のコード。 -/
def Env__sr.«to_h» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← constM "ENV") "merge" [← hashLit [.nil]])
    )
  let _ ← assign "ps" (← sendBlock call (← dispatch call (← selfVal) "__sr_pairs" []) "map" [] (blockM ["x"] ["x"] (do
    yieldM [← call "__sr_aref" [← var "x", ← lit 0], ← call "__sr_aref" [← var "x", ← lit 1]]
  )))
  let _ ← sendBlock call (← var "ps") "each" [] (blockM ["x"] ["x"] (do
    if (← andM (do isAM "Array" (← var "x")) (do binop .eq (← dispatch call (← var "x") "size" []) (← lit 2))).truthy then
      pure .nil
    else
      dispatch call .nil "%oom:ENV.to_h with a block that does not return a pair" []
  ))
  dispatch call (← var "ps") "to_h" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«to_h_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«to_h».body = Env__sr.«to_h» call := by
  simp only [EnvDefaults.Env__sr.«to_h», Env__sr.«to_h», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Env__sr` の `def __sr_op_to_s()` を翻訳した Lean のコード。 -/
def Env__sr.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  strLit "ENV"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«__sr_op_to_s_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«__sr_op_to_s».body = Env__sr.«__sr_op_to_s» call := by
  simp only [EnvDefaults.Env__sr.«__sr_op_to_s», Env__sr.«__sr_op_to_s», denote_unfold] <;> rfl

/-- `class Env__sr` の `def inspect()` を翻訳した Lean のコード。 -/
def Env__sr.«inspect» (call : Callee) : RubyM Value := do
  dispatch call (← constM "ENV") "inspect" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«inspect_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«inspect».body = Env__sr.«inspect» call := by
  simp only [EnvDefaults.Env__sr.«inspect», Env__sr.«inspect», denote_unfold] <;> rfl

/-- `class Env__sr` の `def each()` を翻訳した Lean のコード。 -/
def Env__sr.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:ENV.each without a block" []
    )
  let _ ← sendBlock call (← dispatch call (← selfVal) "__sr_pairs" []) "each" [] (blockM ["x"] ["x"] (do
    yieldM [← var "x"]
  ))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Env__sr.«each_eq» (call : Callee) : denote call EnvDefaults.Env__sr.«each».body = Env__sr.«each» call := by
  simp only [EnvDefaults.Env__sr.«each», Env__sr.«each», denote_unfold] <;> rfl

/-- `def __sr_text(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_text» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Env__sr" (← var "r")).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "r")
    )
  let _ ← assign "s" (← dispatch call (← var "r") "__sr_op_to_s" [])
  if (← isAM "String" (← var "s")).truthy then
    var "s"
  else
    dispatch call .nil "%oom:a to_s that does not return a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_text_eq» (call : Callee) : denote call EnvDefaults.«__sr_text».body = «__sr_text» call := by
  simp only [EnvDefaults.«__sr_text», «__sr_text», denote_unfold] <;> rfl

/-- `def __sr_aset(r, a, b)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`, `b`）。 -/
def «__sr_aset» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Env__sr" (← var "r")).truthy then (do
      dispatch call (← var "r") "__sr_op_aset" [← var "a", ← var "b"]
    ) else (do
      dispatch call (← var "r") "[]=" [← var "a", ← var "b"]
    )
  var "b"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_aset_eq» (call : Callee) : denote call EnvDefaults.«__sr_aset».body = «__sr_aset» call := by
  simp only [EnvDefaults.«__sr_aset», «__sr_aset», denote_unfold] <;> rfl

/-- `def __sr_aref(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_aref» (call : Callee) : RubyM Value := do
  if (← isAM "Env__sr" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_aref" [← var "a"]
  else
    dispatch call (← var "r") "[]" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_aref_eq» (call : Callee) : denote call EnvDefaults.«__sr_aref».body = «__sr_aref» call := by
  simp only [EnvDefaults.«__sr_aref», «__sr_aref», denote_unfold] <;> rfl

/-- `def fill_env(env, defaults)` を翻訳した Lean のコード（引数はローカル変数 `env`, `defaults`）。 -/
def «fill_env» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "defaults") "each" [] (blockM ["name", "value"] ["name", "value"] (do
    if (← dispatch call (← var "env") "key?" [← var "name"]).truthy then
      pure .nil
    else
      call "__sr_aset" [← var "env", ← var "name", ← var "value"]
  ))
  var "env"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fill_env_eq» (call : Callee) : denote call EnvDefaults.«fill_env».body = «fill_env» call := by
  simp only [EnvDefaults.«fill_env», «fill_env», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnvDefaults.Code
