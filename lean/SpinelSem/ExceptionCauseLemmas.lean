import SpinelSem.Eval

/-!
# 例外の `cause` と `$!`、クラスの値

docs/decisions/2026-12-22-exception-cause.md。`harness/ast.rb` は、`cause` を使うプログラムで例外を捕まえたところを
`nil.%exc("catch", e, g)`（g はいまの `$!`）に、`raise C, m, cause: x` を `nil.%exc("raise_cause", C, m, x)` に、`x.class` を
`nil.%class(x)` に読む。

- `evalSend_catch_cause`: 捕まえた例外の `cause` は、捕まえたときの `$!`
- `evalSend_catch_catch`: 2度目に捕まえても `cause` は変わらない（投げ直した例外の `cause` は最初に決まったまま）
- `evalSend_catch_message`・`evalSend_catch_class`: 印は、`message` とクラスを変えない
- `evalSend_catch_result`: 印は、StopIteration の `result` を変えない
- `evalSend_raise_cause`・`evalSend_raise_cause_err`: `raise C, m, cause: x` は x を `cause` に持つ例外で、例外と nil のほかは TypeError
- `evalSend_new_cause`・`evalSend_new_backtrace`: `raise` していない例外の `cause`・`backtrace` は nil
- `evalSend_again`・`evalSend_again_nil`: 引数のない `raise` は `$!` をそのまま投げ、`$!` が nil なら空のメッセージの RuntimeError
- `evalSend_class`・`classVal_inj`: `x.class` は x のクラスの値で、値が等しいのはクラスの名前が同じときだけ
-/

namespace SpinelSem

/-- まだ印のない例外（`raise C, m` が投げたもの）。3つ目の値 r は StopIteration の `result`。 -/
def Unmarked (r : Value) : Prop := excMark? r = none

theorem unmarked_nil : Unmarked .nil := rfl

theorem excMark?_excMark (g r : Value) (b : Bool) : excMark? (excMark g b r) = some (g, b, r) := by
  simp [excMark, excMark?]

theorem evalSend_catch (mode : IntMode) (c m : String) (r g : Value) (h : Unmarked r) :
    evalSend mode .nil "%exc" [.str "catch", .exc c m r, g] = .ok (.exc c m (excMark g true r)) := by
  unfold Unmarked at h
  simp [evalSend, evalSendMore, excOp, excResult, h]

theorem evalSend_excMark_cause (mode : IntMode) (c m : String) (r g : Value) (b : Bool) :
    evalSend mode (.exc c m (excMark g b r)) "cause" [] = .ok g := by
  simp [evalSend, evalSendMore, excSend0, excInfo, excMark?_excMark]

theorem evalSend_catch_cause (mode : IntMode) (c m : String) (r g : Value) (h : Unmarked r) :
    (evalSend mode .nil "%exc" [.str "catch", .exc c m r, g]).bind (fun e => evalSend mode e "cause" []) = .ok g := by
  rw [evalSend_catch mode c m r g h]; exact evalSend_excMark_cause mode c m r g true

theorem evalSend_catch_catch (mode : IntMode) (c m : String) (r g g' : Value) (h : Unmarked r) :
    (evalSend mode .nil "%exc" [.str "catch", .exc c m r, g]).bind
        (fun e => evalSend mode .nil "%exc" [.str "catch", e, g']) =
      evalSend mode .nil "%exc" [.str "catch", .exc c m r, g] := by
  rw [evalSend_catch mode c m r g h]
  simp [Except.bind, evalSend, evalSendMore, excOp, excMark?_excMark]

theorem evalSend_catch_message (mode : IntMode) (c m : String) (r g : Value) (h : Unmarked r) :
    (evalSend mode .nil "%exc" [.str "catch", .exc c m r, g]).bind (fun e => evalSend mode e "message" []) = .ok (.str m) := by
  rw [evalSend_catch mode c m r g h]; simp [evalSend, Except.bind]

theorem evalSend_catch_class (mode : IntMode) (c m : String) (r g : Value) (h : Unmarked r) :
    (evalSend mode .nil "%exc" [.str "catch", .exc c m r, g]).map Value.className = .ok c := by
  rw [evalSend_catch mode c m r g h]; rfl

theorem evalSend_catch_result (mode : IntMode) (m : String) (r g : Value) (h : Unmarked r) :
    (evalSend mode .nil "%exc" [.str "catch", .exc "StopIteration" m r, g]).bind (fun e => evalSend mode e "result" []) =
      .ok r := by
  rw [evalSend_catch mode _ m r g h]
  simp [Except.bind, evalSend, evalSendMore, excResult, excMark?_excMark]

theorem evalSend_raise_cause (mode : IntMode) (c m : String) (x : Value) (h : excCauseOk x = true) :
    evalSend mode .nil "%exc" [.str "raise_cause", .str c, .str m, x] = .error (.exc c m (excMark x true .nil)) := by
  simp [evalSend, evalSendMore, excOp, excMsg?, h]

theorem evalSend_raise_cause_err (mode : IntMode) (c m : String) (x : Value) (h : excCauseOk x = false) :
    evalSend mode .nil "%exc" [.str "raise_cause", .str c, .str m, x] = .error (.exc "TypeError" "exception object expected") := by
  simp [evalSend, evalSendMore, excOp, excMsg?, h]

theorem evalSend_new_cause (mode : IntMode) (c m : String) :
    (evalSend mode .nil "%exc" [.str "new", .str c, .str m]).bind (fun e => evalSend mode e "cause" []) = .ok .nil := by
  simp [evalSend, evalSendMore, excOp, excMsg?, Except.bind, excSend0, excInfo, excMark?_excMark]

theorem evalSend_new_backtrace (mode : IntMode) (c m : String) :
    (evalSend mode .nil "%exc" [.str "new", .str c, .str m]).bind (fun e => evalSend mode e "backtrace" []) = .ok .nil := by
  simp [evalSend, evalSendMore, excOp, excMsg?, Except.bind, excSend0, excInfo, excMark?_excMark]

theorem evalSend_again (mode : IntMode) (c m : String) (r : Value) :
    evalSend mode .nil "%exc" [.str "again", .exc c m r] = .error (.exc c m r) := by
  simp [evalSend, evalSendMore, excOp]

theorem evalSend_again_nil (mode : IntMode) :
    evalSend mode .nil "%exc" [.str "again", .nil] = .error (.exc "RuntimeError" "") := by
  simp [evalSend, evalSendMore, excOp]

theorem evalSend_class (mode : IntMode) (v : Value) (h : v.className ≠ "Enumerator")
    (hp : v.className.startsWith "%" = false) :
    evalSend mode .nil "%class" [v] = .ok (classVal v.className) := by
  simp [evalSend, evalSendMore, classOfE, h, hp]

theorem classVal_inj (c d : String) : classVal c = classVal d ↔ c = d := by simp [classVal]

end SpinelSem
