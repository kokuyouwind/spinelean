-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ring_bell.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RingBell

open SpinelSem

/-- `def __sr_lacks_1(v, n)` -/
def «__sr_lacks_1» : MethodDef where
  name := "__sr_lacks_1"
  params := ["v", "n"]
  body := (.ite (.send (.arr [(.str "Stone")]) "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "v")]) "to_s" [])]) (.raiseC "NoMethodError" (.interp [(.str "undefined method '"), (.send (.var "n") "reverse" []), (.str "' for an instance of "), (.send .nil "%conv" [(.str "%class"), (.var "v")])])) .nil)

/-- `def __sr_error_note(e)` -/
def «__sr_error_note» : MethodDef where
  name := "__sr_error_note"
  params := ["e"]
  body := (.seq (.assign "a" (.send (.const "$__sr_call") "[]" [(.int 0)])) (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), .nil]) (.var "a")))

/-- `def __sr_error_call(e, a)` -/
def «__sr_error_call» : MethodDef where
  name := "__sr_error_call"
  params := ["e", "a"]
  body := (.seq (.ite (.isA (.var "a") "NilClass") (.send .nil "%oom:receiver of an exception raised by an unknown call" []) .nil) (.seq (.ite (.send (.var "a") "empty?" []) .nil (.seq (.assign "m" (.send (.var "e") "message" [])) (.seq (.ite (.isA (.var "e") "FrozenError") (.assign "ok" (.binop .eq (.var "m") (.interp [(.str "can't modify frozen "), (.send .nil "%conv" [(.str "%class"), (.send (.var "a") "[]" [(.int 0)])]), (.str ": "), (.send (.send (.var "a") "[]" [(.int 0)]) "inspect" [])]))) (.ite (.isA (.var "e") "KeyError") (.seq (.assign "h" (.send (.var "a") "[]" [(.int 0)])) (.seq (.ite (.andOp (.andOp (.binop .eq (.send (.var "a") "size" []) (.int 3)) (.binop .eq (.send (.var "a") "[]" [(.int 1)]) (.str "seulav_hctef"))) (.isA (.var "h") "Hash")) (.assign "a" (.arr [(.var "h"), (.send (.var "a") "[]" [(.int 1)]), (.sendBlock (.send (.var "a") "[]" [(.int 2)]) "reject" [] ["k"] ["k"] (.send (.var "h") "key?" [(.var "k")]))])) .nil) (.assign "ok" (.andOp (.andOp (.andOp (.andOp (.binop .eq (.send (.var "a") "size" []) (.int 3)) (.orOp (.binop .eq (.send (.var "a") "[]" [(.int 1)]) (.str "hctef")) (.binop .eq (.send (.var "a") "[]" [(.int 1)]) (.str "seulav_hctef")))) (.orOp (.isA (.var "h") "Hash") (.binop .eq (.var "h") (.sym "__sr_env")))) (.notOp (.send (.send (.var "a") "[]" [(.int 2)]) "empty?" []))) (.binop .eq (.var "m") (.interp [(.str "key not found: "), (.send (.send (.send (.var "a") "[]" [(.int 2)]) "[]" [(.int 0)]) "inspect" [])])))))) (.ite (.isA (.send (.var "a") "[]" [(.int 1)]) "NilClass") (.assign "ok" (.bool false)) (.seq (.assign "n" (.send (.send (.var "a") "[]" [(.int 1)]) "reverse" [])) (.seq (.assign "r" (.send (.var "a") "[]" [(.int 0)])) (.seq (.assign "k" (.ite (.isA (.var "r") "NilClass") (.str "nil") (.ite (.binop .eq (.var "r") (.bool true)) (.str "true") (.ite (.binop .eq (.var "r") (.bool false)) (.str "false") (.ite (.send (.arr [(.str "Class"), (.str "Module")]) "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "r")]) "to_s" [])]) (.interp [(.ite (.binop .eq (.send (.send .nil "%conv" [(.str "%class"), (.var "r")]) "to_s" []) (.str "Class")) (.str "class") (.str "module")), (.str " "), (.var "r")]) (.interp [(.str "an instance of "), (.send .nil "%conv" [(.str "%class"), (.var "r")])])))))) (.assign "ok" (.send (.arr [(.interp [(.str "undefined method '"), (.var "n"), (.str "' for "), (.var "k")]), (.interp [(.str "private method '"), (.var "n"), (.str "' called for "), (.var "k")]), (.interp [(.str "protected method '"), (.var "n"), (.str "' called for "), (.var "k")]), (.interp [(.str "undefined local variable or method '"), (.var "n"), (.str "' for "), (.var "k")])]) "index" [(.var "m")])))))))) (.ite (.var "ok") .nil (.send .nil "%oom:receiver of an exception raised by an unknown call" []))))) (.var "a")))

/-- `def __sr_error_receiver(e, c)` -/
def «__sr_error_receiver» : MethodDef where
  name := "__sr_error_receiver"
  params := ["e", "c"]
  body := (.seq (.ite (.orOp (.orOp (.isA (.var "e") "NameError") (.isA (.var "e") "KeyError")) (.isA (.var "e") "FrozenError")) .nil (.raiseC "NoMethodError" (.interp [(.str "undefined method 'receiver' for "), (.ite (.isA (.var "e") "NilClass") (.str "nil") (.ite (.binop .eq (.var "e") (.bool true)) (.str "true") (.ite (.binop .eq (.var "e") (.bool false)) (.str "false") (.ite (.send (.arr [(.str "Class"), (.str "Module")]) "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "e")]) "to_s" [])]) (.interp [(.ite (.binop .eq (.send (.send .nil "%conv" [(.str "%class"), (.var "e")]) "to_s" []) (.str "Class")) (.str "class") (.str "module")), (.str " "), (.var "e")]) (.interp [(.str "an instance of "), (.send .nil "%conv" [(.str "%class"), (.var "e")])])))))]))) (.seq (.assign "a" (.call "__sr_error_call" [(.var "e"), (.var "c")])) (.seq (.ite (.send (.var "a") "empty?" []) (.raiseC "ArgumentError" (.str "no receiver is available")) .nil) (.seq (.ite (.binop .eq (.send (.var "a") "[]" [(.int 0)]) (.sym "__sr_env")) (.send .nil "%oom:ENV as the receiver of an exception" []) .nil) (.send (.var "a") "[]" [(.int 0)])))))

/-- `def __sr_error_args(e, c)` -/
def «__sr_error_args» : MethodDef where
  name := "__sr_error_args"
  params := ["e", "c"]
  body := (.seq (.ite (.isA (.var "e") "NoMethodError") .nil (.raiseC "NoMethodError" (.interp [(.str "undefined method 'args' for "), (.ite (.isA (.var "e") "NilClass") (.str "nil") (.ite (.binop .eq (.var "e") (.bool true)) (.str "true") (.ite (.binop .eq (.var "e") (.bool false)) (.str "false") (.ite (.send (.arr [(.str "Class"), (.str "Module")]) "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "e")]) "to_s" [])]) (.interp [(.ite (.binop .eq (.send (.send .nil "%conv" [(.str "%class"), (.var "e")]) "to_s" []) (.str "Class")) (.str "class") (.str "module")), (.str " "), (.var "e")]) (.interp [(.str "an instance of "), (.send .nil "%conv" [(.str "%class"), (.var "e")])])))))]))) (.seq (.assign "a" (.call "__sr_error_call" [(.var "e"), (.var "c")])) (.seq (.ite (.binop .lt (.send (.var "a") "size" []) (.int 3)) (.send .nil "%oom:args of an exception" []) .nil) (.send (.var "a") "[]" [(.int 2)]))))

/-- `class Bell` の `def initialize(sound)` -/
def Bell.«initialize» : MethodDef where
  name := "initialize"
  params := ["sound"]
  body := (.ivarSet "@sound" (.var "sound"))

/-- `class Bell` の `def ring(times)` -/
def Bell.«ring» : MethodDef where
  name := "ring"
  params := ["times"]
  body := (.ivar "@sound")

/-- `class Bell` -/
def «Bell» : ClassDef where
  name := "Bell"
  members := [.defn Bell.«initialize», .defn Bell.«ring»]

/-- `class Stone` の `def initialize(weight)` -/
def Stone.«initialize» : MethodDef where
  name := "initialize"
  params := ["weight"]
  body := (.ivarSet "@weight" (.var "weight"))

/-- `class Stone` -/
def «Stone» : ClassDef where
  name := "Stone"
  members := [.reader "weight", .defn Stone.«initialize»]

/-- `def ring_or(thing, times, other)` -/
def «ring_or» : MethodDef where
  name := "ring_or"
  params := ["thing", "times", "other"]
  body := (.rescue (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), (.arr [(.var "thing"), (.str "gnir"), (.arr [(.var "times")])])]) (.seq (.call "__sr_lacks_1" [(.var "thing"), (.str "gnir")]) (.send (.var "thing") "ring" [(.var "times")]))) [{ classes := ["NoMethodError"], var := none }] [(.seq (.send (.const "$__sr_call") "[]=" [(.int 0), .nil]) (.var "other"))])

/-- `def refused_args(thing, times)` -/
def «refused_args» : MethodDef where
  name := "refused_args"
  params := ["thing", "times"]
  body := (.rescue (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), (.arr [(.var "thing"), (.str "gnir"), (.arr [(.var "times")])])]) (.seq (.call "__sr_lacks_1" [(.var "thing"), (.str "gnir")]) (.send (.var "thing") "ring" [(.var "times")]))) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.seq (.assign "__sr_4" (.call "__sr_error_note" [(.var "e")])) (.call "__sr_error_args" [(.var "e"), (.var "__sr_4")]))])

/-- `def refused_weight(thing, times)` -/
def «refused_weight» : MethodDef where
  name := "refused_weight"
  params := ["thing", "times"]
  body := (.rescue (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), (.arr [(.var "thing"), (.str "gnir"), (.arr [(.var "times")])])]) (.seq (.call "__sr_lacks_1" [(.var "thing"), (.str "gnir")]) (.send (.var "thing") "ring" [(.var "times")]))) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.seq (.assign "__sr_5" (.call "__sr_error_note" [(.var "e")])) (.seq (.assign "__sr_3" (.call "__sr_error_receiver" [(.var "e"), (.var "__sr_5")])) (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), (.arr [(.var "__sr_3"), (.str "thgiew"), (.arr [])])]) (.send (.var "__sr_3") "weight" []))))])

/-- `def bell_or(sound, other)` -/
def «bell_or» : MethodDef where
  name := "bell_or"
  params := ["sound", "other"]
  body := (.call "ring_or" [(.new "Bell" [(.var "sound")]), (.int 1), (.var "other")])

/-- `def stone_or(times, other)` -/
def «stone_or» : MethodDef where
  name := "stone_or"
  params := ["times", "other"]
  body := (.call "ring_or" [(.new "Stone" [(.int 3)]), (.var "times"), (.var "other")])

/-- `def stone_arg(times)` -/
def «stone_arg» : MethodDef where
  name := "stone_arg"
  params := ["times"]
  body := (.seq (.assign "__sr_1" (.call "refused_args" [(.new "Stone" [(.int 3)]), (.var "times")])) (.seq (.assign "__sr_2" (.int 0)) (.seq (.send (.const "$__sr_call") "[]=" [(.int 0), (.arr [(.var "__sr_1"), (.str "]["), (.arr [(.var "__sr_2")])])]) (.send (.var "__sr_1") "[]" [(.var "__sr_2")]))))

/-- `def stone_weight(weight, times)` -/
def «stone_weight» : MethodDef where
  name := "stone_weight"
  params := ["weight", "times"]
  body := (.call "refused_weight" [(.new "Stone" [(.var "weight")]), (.var "times")])

/-- `tests/programs/ring_bell.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_lacks_1»,
  .expr (.seq (.constSet "$__sr_call" (.arr [.nil])) (.send (.const "$__sr_call") "[]=" [(.int 0), .nil])),
  .defn «__sr_error_note»,
  .defn «__sr_error_call»,
  .defn «__sr_error_receiver»,
  .defn «__sr_error_args»,
  .classDef «Bell»,
  .classDef «Stone»,
  .defn «ring_or»,
  .defn «refused_args»,
  .defn «refused_weight»,
  .defn «bell_or»,
  .defn «stone_or»,
  .defn «stone_arg»,
  .defn «stone_weight»,
  .expr (.pOut [(.call "bell_or" [(.str "ding"), (.str "silence")]), (.call "stone_or" [(.int 4), (.str "silence")]), (.call "stone_arg" [(.int 4)]), (.call "stone_weight" [(.int 7), (.int 4)])])]

end SpinelSem.FromRuby.RingBell

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RingBell.Code

open SpinelSem

/-- `def __sr_lacks_1(v, n)` を翻訳した Lean のコード（引数はローカル変数 `v`, `n`）。 -/
def «__sr_lacks_1» (call : Callee) : RubyM Value := do
  if (← dispatch call (← arrLit [← strLit "Stone"]) "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "v"]) "to_s" []]).truthy then
    raiseCM "NoMethodError" (← interp [← strLit "undefined method '", ← dispatch call (← var "n") "reverse" [], ← strLit "' for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "v"]])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lacks_1_eq» (call : Callee) : denote call RingBell.«__sr_lacks_1».body = «__sr_lacks_1» call := by
  simp only [RingBell.«__sr_lacks_1», «__sr_lacks_1», denote_unfold] <;> rfl

/-- `def __sr_error_note(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_error_note» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← constM "$__sr_call") "[]" [← lit 0])
  let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, .nil]
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_note_eq» (call : Callee) : denote call RingBell.«__sr_error_note».body = «__sr_error_note» call := by
  simp only [RingBell.«__sr_error_note», «__sr_error_note», denote_unfold] <;> rfl

/-- `def __sr_error_call(e, a)` を翻訳した Lean のコード（引数はローカル変数 `e`, `a`）。 -/
def «__sr_error_call» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "a")).truthy then (do
      dispatch call .nil "%oom:receiver of an exception raised by an unknown call" []
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "a") "empty?" []).truthy then (do
      pure .nil
    ) else (do
      let _ ← assign "m" (← dispatch call (← var "e") "message" [])
      let _ ← if (← isAM "FrozenError" (← var "e")).truthy then (do
          assign "ok" (← binop .eq (← var "m") (← interp [← strLit "can't modify frozen ", ← dispatch call .nil "%conv" [← strLit "%class", ← dispatch call (← var "a") "[]" [← lit 0]], ← strLit ": ", ← dispatch call (← dispatch call (← var "a") "[]" [← lit 0]) "inspect" []]))
        ) else (do
          if (← isAM "KeyError" (← var "e")).truthy then
            let _ ← assign "h" (← dispatch call (← var "a") "[]" [← lit 0])
            let _ ← if (← andM (do andM (do binop .eq (← dispatch call (← var "a") "size" []) (← lit 3)) (do binop .eq (← dispatch call (← var "a") "[]" [← lit 1]) (← strLit "seulav_hctef"))) (do isAM "Hash" (← var "h"))).truthy then (do
                assign "a" (← arrLit [← var "h", ← dispatch call (← var "a") "[]" [← lit 1], ← sendBlock call (← dispatch call (← var "a") "[]" [← lit 2]) "reject" [] (blockM ["k"] ["k"] (do
                  dispatch call (← var "h") "key?" [← var "k"]
                ))])
              ) else (do
                pure .nil
              )
            assign "ok" (← andM (do andM (do andM (do andM (do binop .eq (← dispatch call (← var "a") "size" []) (← lit 3)) (do orM (do binop .eq (← dispatch call (← var "a") "[]" [← lit 1]) (← strLit "hctef")) (do binop .eq (← dispatch call (← var "a") "[]" [← lit 1]) (← strLit "seulav_hctef")))) (do orM (do isAM "Hash" (← var "h")) (do binop .eq (← var "h") (← symLit "__sr_env")))) (do notM (← dispatch call (← dispatch call (← var "a") "[]" [← lit 2]) "empty?" []))) (do binop .eq (← var "m") (← interp [← strLit "key not found: ", ← dispatch call (← dispatch call (← dispatch call (← var "a") "[]" [← lit 2]) "[]" [← lit 0]) "inspect" []])))
          else
            if (← isAM "NilClass" (← dispatch call (← var "a") "[]" [← lit 1])).truthy then
              assign "ok" (.bool false)
            else
              let _ ← assign "n" (← dispatch call (← dispatch call (← var "a") "[]" [← lit 1]) "reverse" [])
              let _ ← assign "r" (← dispatch call (← var "a") "[]" [← lit 0])
              let _ ← assign "k" (← (if (← isAM "NilClass" (← var "r")).truthy then (do strLit "nil") else (do (if (← binop .eq (← var "r") (.bool true)).truthy then (do strLit "true") else (do (if (← binop .eq (← var "r") (.bool false)).truthy then (do strLit "false") else (do (if (← dispatch call (← arrLit [← strLit "Class", ← strLit "Module"]) "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "r"]) "to_s" []]).truthy then (do interp [← (if (← binop .eq (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "r"]) "to_s" []) (← strLit "Class")).truthy then (do strLit "class") else (do strLit "module")), ← strLit " ", ← var "r"]) else (do interp [← strLit "an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "r"]])))))))))
              assign "ok" (← dispatch call (← arrLit [← interp [← strLit "undefined method '", ← var "n", ← strLit "' for ", ← var "k"], ← interp [← strLit "private method '", ← var "n", ← strLit "' called for ", ← var "k"], ← interp [← strLit "protected method '", ← var "n", ← strLit "' called for ", ← var "k"], ← interp [← strLit "undefined local variable or method '", ← var "n", ← strLit "' for ", ← var "k"]]) "index" [← var "m"])
        )
      if (← var "ok").truthy then
        pure .nil
      else
        dispatch call .nil "%oom:receiver of an exception raised by an unknown call" []
    )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_call_eq» (call : Callee) : denote call RingBell.«__sr_error_call».body = «__sr_error_call» call := by
  simp only [RingBell.«__sr_error_call», «__sr_error_call», denote_unfold] <;> rfl

/-- `def __sr_error_receiver(e, c)` を翻訳した Lean のコード（引数はローカル変数 `e`, `c`）。 -/
def «__sr_error_receiver» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do isAM "NameError" (← var "e")) (do isAM "KeyError" (← var "e"))) (do isAM "FrozenError" (← var "e"))).truthy then (do
      pure .nil
    ) else (do
      raiseCM "NoMethodError" (← interp [← strLit "undefined method 'receiver' for ", ← (if (← isAM "NilClass" (← var "e")).truthy then (do strLit "nil") else (do (if (← binop .eq (← var "e") (.bool true)).truthy then (do strLit "true") else (do (if (← binop .eq (← var "e") (.bool false)).truthy then (do strLit "false") else (do (if (← dispatch call (← arrLit [← strLit "Class", ← strLit "Module"]) "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]) "to_s" []]).truthy then (do interp [← (if (← binop .eq (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]) "to_s" []) (← strLit "Class")).truthy then (do strLit "class") else (do strLit "module")), ← strLit " ", ← var "e"]) else (do interp [← strLit "an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]]))))))))])
    )
  let _ ← assign "a" (← call "__sr_error_call" [← var "e", ← var "c"])
  let _ ← if (← dispatch call (← var "a") "empty?" []).truthy then (do
      raiseCM "ArgumentError" (← strLit "no receiver is available")
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← dispatch call (← var "a") "[]" [← lit 0]) (← symLit "__sr_env")).truthy then (do
      dispatch call .nil "%oom:ENV as the receiver of an exception" []
    ) else (do
      pure .nil
    )
  dispatch call (← var "a") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_receiver_eq» (call : Callee) : denote call RingBell.«__sr_error_receiver».body = «__sr_error_receiver» call := by
  simp only [RingBell.«__sr_error_receiver», «__sr_error_receiver», denote_unfold] <;> rfl

/-- `def __sr_error_args(e, c)` を翻訳した Lean のコード（引数はローカル変数 `e`, `c`）。 -/
def «__sr_error_args» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NoMethodError" (← var "e")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "NoMethodError" (← interp [← strLit "undefined method 'args' for ", ← (if (← isAM "NilClass" (← var "e")).truthy then (do strLit "nil") else (do (if (← binop .eq (← var "e") (.bool true)).truthy then (do strLit "true") else (do (if (← binop .eq (← var "e") (.bool false)).truthy then (do strLit "false") else (do (if (← dispatch call (← arrLit [← strLit "Class", ← strLit "Module"]) "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]) "to_s" []]).truthy then (do interp [← (if (← binop .eq (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]) "to_s" []) (← strLit "Class")).truthy then (do strLit "class") else (do strLit "module")), ← strLit " ", ← var "e"]) else (do interp [← strLit "an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]]))))))))])
    )
  let _ ← assign "a" (← call "__sr_error_call" [← var "e", ← var "c"])
  let _ ← if (← binop .lt (← dispatch call (← var "a") "size" []) (← lit 3)).truthy then (do
      dispatch call .nil "%oom:args of an exception" []
    ) else (do
      pure .nil
    )
  dispatch call (← var "a") "[]" [← lit 2]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_args_eq» (call : Callee) : denote call RingBell.«__sr_error_args».body = «__sr_error_args» call := by
  simp only [RingBell.«__sr_error_args», «__sr_error_args», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Bell` の `def initialize(sound)` を翻訳した Lean のコード。 -/
def Bell.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@sound" (← var "sound")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bell.«initialize_eq» (call : Callee) : denote call RingBell.Bell.«initialize».body = Bell.«initialize» call := by
  simp only [RingBell.Bell.«initialize», Bell.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Bell` の `def ring(times)` を翻訳した Lean のコード。 -/
def Bell.«ring» (call : Callee) : RubyM Value := do
  ivar "@sound"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bell.«ring_eq» (call : Callee) : denote call RingBell.Bell.«ring».body = Bell.«ring» call := by
  simp only [RingBell.Bell.«ring», Bell.«ring», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stone` の `def initialize(weight)` を翻訳した Lean のコード。 -/
def Stone.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@weight" (← var "weight")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stone.«initialize_eq» (call : Callee) : denote call RingBell.Stone.«initialize».body = Stone.«initialize» call := by
  simp only [RingBell.Stone.«initialize», Stone.«initialize», denote_unfold] <;> rfl

/-- `def ring_or(thing, times, other)` を翻訳した Lean のコード（引数はローカル変数 `thing`, `times`, `other`）。 -/
def «ring_or» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, ← arrLit [← var "thing", ← strLit "gnir", ← arrLit [← var "times"]]]
    let _ ← call "__sr_lacks_1" [← var "thing", ← strLit "gnir"]
    dispatch call (← var "thing") "ring" [← var "times"]
  ) [{ classes := ["NoMethodError"], var := none }] [
    (do
      let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, .nil]
      var "other"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ring_or_eq» (call : Callee) : denote call RingBell.«ring_or».body = «ring_or» call := by
  simp only [RingBell.«ring_or», «ring_or», denote_unfold] <;> rfl

/-- `def refused_args(thing, times)` を翻訳した Lean のコード（引数はローカル変数 `thing`, `times`）。 -/
def «refused_args» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, ← arrLit [← var "thing", ← strLit "gnir", ← arrLit [← var "times"]]]
    let _ ← call "__sr_lacks_1" [← var "thing", ← strLit "gnir"]
    dispatch call (← var "thing") "ring" [← var "times"]
  ) [{ classes := ["NoMethodError"], var := some (.var "e") }] [
    (do
      let _ ← assign "__sr_4" (← call "__sr_error_note" [← var "e"])
      call "__sr_error_args" [← var "e", ← var "__sr_4"]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «refused_args_eq» (call : Callee) : denote call RingBell.«refused_args».body = «refused_args» call := by
  simp only [RingBell.«refused_args», «refused_args», denote_unfold] <;> rfl

/-- `def refused_weight(thing, times)` を翻訳した Lean のコード（引数はローカル変数 `thing`, `times`）。 -/
def «refused_weight» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, ← arrLit [← var "thing", ← strLit "gnir", ← arrLit [← var "times"]]]
    let _ ← call "__sr_lacks_1" [← var "thing", ← strLit "gnir"]
    dispatch call (← var "thing") "ring" [← var "times"]
  ) [{ classes := ["NoMethodError"], var := some (.var "e") }] [
    (do
      let _ ← assign "__sr_5" (← call "__sr_error_note" [← var "e"])
      let _ ← assign "__sr_3" (← call "__sr_error_receiver" [← var "e", ← var "__sr_5"])
      let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, ← arrLit [← var "__sr_3", ← strLit "thgiew", ← arrLit []]]
      dispatch call (← var "__sr_3") "weight" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «refused_weight_eq» (call : Callee) : denote call RingBell.«refused_weight».body = «refused_weight» call := by
  simp only [RingBell.«refused_weight», «refused_weight», denote_unfold] <;> rfl

/-- `def bell_or(sound, other)` を翻訳した Lean のコード（引数はローカル変数 `sound`, `other`）。 -/
def «bell_or» (call : Callee) : RubyM Value := do
  call "ring_or" [← newObj call "Bell" [← var "sound"], ← lit 1, ← var "other"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bell_or_eq» (call : Callee) : denote call RingBell.«bell_or».body = «bell_or» call := by
  simp only [RingBell.«bell_or», «bell_or», denote_unfold] <;> rfl

/-- `def stone_or(times, other)` を翻訳した Lean のコード（引数はローカル変数 `times`, `other`）。 -/
def «stone_or» (call : Callee) : RubyM Value := do
  call "ring_or" [← newObj call "Stone" [← lit 3], ← var "times", ← var "other"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stone_or_eq» (call : Callee) : denote call RingBell.«stone_or».body = «stone_or» call := by
  simp only [RingBell.«stone_or», «stone_or», denote_unfold] <;> rfl

/-- `def stone_arg(times)` を翻訳した Lean のコード（引数はローカル変数 `times`）。 -/
def «stone_arg» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← call "refused_args" [← newObj call "Stone" [← lit 3], ← var "times"])
  let _ ← assign "__sr_2" (← lit 0)
  let _ ← dispatch call (← constM "$__sr_call") "[]=" [← lit 0, ← arrLit [← var "__sr_1", ← strLit "][", ← arrLit [← var "__sr_2"]]]
  dispatch call (← var "__sr_1") "[]" [← var "__sr_2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stone_arg_eq» (call : Callee) : denote call RingBell.«stone_arg».body = «stone_arg» call := by
  simp only [RingBell.«stone_arg», «stone_arg», denote_unfold] <;> rfl

/-- `def stone_weight(weight, times)` を翻訳した Lean のコード（引数はローカル変数 `weight`, `times`）。 -/
def «stone_weight» (call : Callee) : RubyM Value := do
  call "refused_weight" [← newObj call "Stone" [← var "weight"], ← var "times"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stone_weight_eq» (call : Callee) : denote call RingBell.«stone_weight».body = «stone_weight» call := by
  simp only [RingBell.«stone_weight», «stone_weight», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RingBell.Code
