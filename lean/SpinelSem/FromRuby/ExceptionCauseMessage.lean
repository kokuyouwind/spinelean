-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/exception_cause_message.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ExceptionCauseMessage

open SpinelSem

/-- `def cause_message(m)` -/
def «cause_message» : MethodDef where
  name := "cause_message"
  params := ["m"]
  body := (.seq (.assign "%es1" (.send (.const "$!") "[]" [(.int 0)])) (.rescue (.seq (.assign "%es2" (.send (.const "$!") "[]" [(.int 0)])) (.rescue (.raiseC "ArgumentError" (.var "m")) [{ classes := [], var := some (.var "%ex3") }] [(.seq (.send (.const "$!") "[]=" [(.int 0), (.send .nil "%exc" [(.str "catch"), (.var "%ex3"), (.send (.const "$!") "[]" [(.int 0)])])]) (.seq (.assign "%ej5" (.bool true)) (.ensure (.rescue (.raiseC "TypeError" (.str "wrapped")) [{ classes := ["Exception", "%pass_jump"], var := some (.var "%ey4") }] [(.seq (.assign "%ej5" (.bool false)) (.raiseV (.var "%ey4")))]) (.ite (.var "%ej5") (.send (.const "$!") "[]=" [(.int 0), (.var "%es2")]) .nil))))])) [{ classes := [], var := some (.var "%ex6") }] [(.seq (.send (.const "$!") "[]=" [(.int 0), (.send .nil "%exc" [(.str "catch"), (.var "%ex6"), (.send (.const "$!") "[]" [(.int 0)])])]) (.seq (.assign "e" (.send (.const "$!") "[]" [(.int 0)])) (.seq (.assign "%ej8" (.bool true)) (.ensure (.rescue (.send (.send (.var "e") "cause" []) "message" []) [{ classes := ["Exception", "%pass_jump"], var := some (.var "%ey7") }] [(.seq (.assign "%ej8" (.bool false)) (.raiseV (.var "%ey7")))]) (.ite (.var "%ej8") (.send (.const "$!") "[]=" [(.int 0), (.var "%es1")]) .nil)))))]))

/-- `tests/programs/exception_cause_message.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cause_message»,
  .expr (.seq (.constSet "$!" (.arr [.nil])) (.puts [(.call "cause_message" [(.str "low")])]))]

end SpinelSem.FromRuby.ExceptionCauseMessage

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ExceptionCauseMessage.Code

open SpinelSem

/-- `def cause_message(m)` を翻訳した Lean のコード（引数はローカル変数 `m`）。 -/
def «cause_message» (call : Callee) : RubyM Value := do
  let _ ← assign "%es1" (← dispatch call (← constM "$!") "[]" [← lit 0])
  rescueM (do
    let _ ← assign "%es2" (← dispatch call (← constM "$!") "[]" [← lit 0])
    rescueM (do
      raiseCM "ArgumentError" (← var "m")
    ) [{ classes := [], var := some (.var "%ex3") }] [
      (do
        let _ ← dispatch call (← constM "$!") "[]=" [← lit 0, ← dispatch call .nil "%exc" [← strLit "catch", ← var "%ex3", ← dispatch call (← constM "$!") "[]" [← lit 0]]]
        let _ ← assign "%ej5" (.bool true)
        ensureM (do
          rescueM (do
            raiseCM "TypeError" (← strLit "wrapped")
          ) [{ classes := ["Exception", "%pass_jump"], var := some (.var "%ey4") }] [
            (do
              let _ ← assign "%ej5" (.bool false)
              raiseVM (← var "%ey4")
            )]
        ) (do
          if (← var "%ej5").truthy then
            dispatch call (← constM "$!") "[]=" [← lit 0, ← var "%es2"]
          else
            pure .nil
        )
      )]
  ) [{ classes := [], var := some (.var "%ex6") }] [
    (do
      let _ ← dispatch call (← constM "$!") "[]=" [← lit 0, ← dispatch call .nil "%exc" [← strLit "catch", ← var "%ex6", ← dispatch call (← constM "$!") "[]" [← lit 0]]]
      let _ ← assign "e" (← dispatch call (← constM "$!") "[]" [← lit 0])
      let _ ← assign "%ej8" (.bool true)
      ensureM (do
        rescueM (do
          dispatch call (← dispatch call (← var "e") "cause" []) "message" []
        ) [{ classes := ["Exception", "%pass_jump"], var := some (.var "%ey7") }] [
          (do
            let _ ← assign "%ej8" (.bool false)
            raiseVM (← var "%ey7")
          )]
      ) (do
        if (← var "%ej8").truthy then
          dispatch call (← constM "$!") "[]=" [← lit 0, ← var "%es1"]
        else
          pure .nil
      )
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cause_message_eq» (call : Callee) : denote call ExceptionCauseMessage.«cause_message».body = «cause_message» call := by
  simp only [ExceptionCauseMessage.«cause_message», «cause_message», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ExceptionCauseMessage.Code
