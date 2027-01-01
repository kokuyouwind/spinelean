-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/exit_hooks.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ExitHooks

open SpinelSem

/-- `def __sr_run_hooks()` -/
def «__sr_run_hooks» : MethodDef where
  name := "__sr_run_hooks"
  params := []
  body := (.seq (.assign "h" (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "pop" [])) (.seq (.ite (.isA (.var "h") "NilClass") .nil (.ensure (.send (.var "h") "call" []) (.call "__sr_run_hooks" []))) .nil))

/-- `def finish(log, name)` -/
def «finish» : MethodDef where
  name := "finish"
  params := ["log", "name"]
  body := (.seq (.assign "__sr_2" (.procLit false [] ["log", "name"] (.seq (.send (.cvar "log") "<<" [(.cvar "name")]) (.puts [(.send (.cvar "log") "join" [(.str " ")])])))) (.seq (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "push" [(.var "__sr_2")]) (.var "__sr_2")))

/-- `tests/programs/exit_hooks.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_1" (.arr [.nil])) (.send (.const "$__sr_1") "[]=" [(.int 0), (.arr [])])),
  .defn «__sr_run_hooks»,
  .expr (.rescue (.cassign "log" (.arr [])) [{ classes := ["Exception"], var := some (.var "%ex1") }] [(.seq (.call "__sr_run_hooks" []) (.raiseV (.send .nil "%conv" [(.str "%msg"), (.var "%ex1")])))]),
  .defn «finish»,
  .expr (.ensure (.seq (.call "finish" [(.cvar "log"), (.send .nil "%conv" [(.str "%str_lit"), (.str "first")])]) (.seq (.call "finish" [(.cvar "log"), (.send .nil "%conv" [(.str "%str_lit"), (.str "second")])]) (.seq (.sendBlock (.int 2) "times" [] ["i"] ["i", "__sr_3"] (.seq (.assign "__sr_3" (.procLit false [] ["log", "i"] (.send (.cvar "log") "<<" [(.send (.interp [(.str "loop"), (.cvar "i")]) "%str_new" [])]))) (.seq (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "push" [(.var "__sr_3")]) (.var "__sr_3")))) (.seq (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "push" [(.procLit false [] ["log"] (.seq (.send (.cvar "log") "<<" [(.str "outer")]) (.seq (.assign "__sr_4" (.procLit false [] ["log"] (.send (.cvar "log") "<<" [(.str "inner")]))) (.seq (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "push" [(.var "__sr_4")]) (.var "__sr_4")))))]) (.seq (.send (.send (.const "$__sr_1") "[]" [(.int 0)]) "push" [(.procLit false [] ["log"] (.puts [(.interp [(.str "end: "), (.send (.cvar "log") "size" [])])]))]) (.seq (.send (.cvar "log") "<<" [(.str "main")]) (.puts [(.str "body done")]))))))) (.call "__sr_run_hooks" []))]

end SpinelSem.FromRuby.ExitHooks

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ExitHooks.Code

open SpinelSem

/-- `def __sr_run_hooks()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «__sr_run_hooks» (call : Callee) : RubyM Value := do
  let _ ← assign "h" (← dispatch call (← dispatch call (← constM "$__sr_1") "[]" [← lit 0]) "pop" [])
  let _ ← if (← isAM "NilClass" (← var "h")).truthy then (do
      pure .nil
    ) else (do
      ensureM (do
        dispatch call (← var "h") "call" []
      ) (do
        call "__sr_run_hooks" []
      )
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_run_hooks_eq» (call : Callee) : denote call ExitHooks.«__sr_run_hooks».body = «__sr_run_hooks» call := by
  simp only [ExitHooks.«__sr_run_hooks», «__sr_run_hooks», denote_unfold] <;> rfl

/-- `def finish(log, name)` を翻訳した Lean のコード（引数はローカル変数 `log`, `name`）。 -/
def «finish» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_2" (← procM false [] ["log", "name"] (.seq (.send (.cvar "log") "<<" [(.cvar "name")]) (.puts [(.send (.cvar "log") "join" [(.str " ")])])))
  let _ ← dispatch call (← dispatch call (← constM "$__sr_1") "[]" [← lit 0]) "push" [← var "__sr_2"]
  var "__sr_2"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «finish_eq» (call : Callee) : denote call ExitHooks.«finish».body = «finish» call := by
  simp only [ExitHooks.«finish», «finish», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ExitHooks.Code
