import SpinelSem.EvalEqns

/-!
# 組み込みの例外クラスの new と、例外のオブジェクトのメソッド

docs/decisions/2026-12-13-exception-methods.md。`harness/ast.rb` は `C.new(m)` を `nil.%exc_new("C", m)` に読む。

- `evalSend_exc_new`・`evalSend_exc_new_nil`: `C.new(m)` は、クラス C・メッセージ m の例外のオブジェクト（m を省けばクラス名）
- `evalSend_exc_exception`・`evalSend_exc_exception_msg`: `e.exception` は e 自身、`e.exception(m)` はメッセージだけを m にした写し
- `evalSend_exc_new_message`: `C.new(m).message` は m
- `objEq_exc_class`・`objEq_exc_msg`: クラスかメッセージが違う例外どうしの `==` は false
-/

namespace SpinelSem

theorem evalSend_exc_new (mode : IntMode) (c m : String) :
    evalSend mode .nil "%exc_new" [.str c, .str m] = .ok (.exc c m .nil) := by
  simp [evalSend, evalSendMore, excMsg?]

theorem evalSend_exc_new_nil (mode : IntMode) (c : String) :
    evalSend mode .nil "%exc_new" [.str c, .nil] = .ok (.exc c c .nil) := by
  simp [evalSend, evalSendMore, excMsg?]

theorem evalSend_exc_exception (mode : IntMode) (c m : String) (r : Value) :
    evalSend mode (.exc c m r) "exception" [] = .ok (.exc c m r) := by
  simp [evalSend, evalSendMore, excSend0]

theorem evalSend_exc_exception_msg (mode : IntMode) (c m m' : String) (r : Value) :
    evalSend mode (.exc c m r) "exception" [.str m'] = .ok (.exc c m' (dropExcId r)) := by
  simp [evalSend, evalSendMore, excSend1, excMsg?]

theorem evalSend_exc_new_message (mode : IntMode) (c m : String) :
    (evalSend mode .nil "%exc_new" [.str c, .str m]).bind (fun e => evalSend mode e "message" []) = .ok (.str m) := by
  rw [evalSend_exc_new]; simp [evalSend, Except.bind]

theorem objEq_exc_class (c d m n : String) (r q : Value) (h : c ≠ d) :
    objEq (.exc c m r) (.exc d n q) = .ok false := by
  simp [objEq, h]

theorem objEq_exc_msg (c m n : String) (r q : Value) (h : m ≠ n) (hc : c ≠ "UncaughtThrowError") :
    objEq (.exc c m r) (.exc c n q) = .ok false := by
  simp [objEq, h, hc]

end SpinelSem
