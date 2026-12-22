import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ExceptionCauseMessage
import SpinelSem.ErrinfoLemmas
import SpinelSem.StrUtf8Lemmas

/-!
# tests/programs/exception_cause_message.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ExceptionCauseMessage.Code.<メソッド名>`）と、
それが評価器と一致すること（`ExceptionCauseMessage.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ExceptionCauseMessage.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ExceptionCauseMessage

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/exception_cause_message.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ExceptionCauseMessage.program =
      { stdout := "low\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby.ExceptionCauseMessage

variable {c : Ctx} {st : St}

/-- 本体: `$!` が g の状態で `m = s` を渡すと、値は s で、ヒープ（`$!` を含む）・出力は元のまま。 -/
theorem cause_message_body (call : Callee) (s : String) (p : Nat) (g : Value) (hE : Errinfo st.heap p g)
    (hm : st.env.lookup "m" = .str s) :
    ∃ st', Code.«cause_message» call c st = (.ok (.str s), st') ∧
      st'.heap = st.heap ∧ st'.out = st.out ∧ st'.frames = st.frames := by
  have h0 : constGet st.heap "$!" = some (.ref "Array" p) := hE.1
  have h1 : arrGet st.heap p = some [g] := hE.2
  have hc : ∀ x, constGet (st.heap.set p (.arr [x])) "$!" = some (.ref "Array" p) := fun x => (hE.set x).1
  have ha : ∀ x, arrGet (st.heap.set p (.arr [x])) p = some [x] := fun x => (hE.set x).2
  have hs := hE.set_self
  have hget : ∀ (x : Value) (e : Env) o f, dispatch call (.ref "Array" p) "[]" [.int 0] c ⟨e, o, st.heap.set p (.arr [x]), f⟩ =
      (.ok x, ⟨e, o, st.heap.set p (.arr [x]), f⟩) := fun x e o f => dispatch_errinfo_get call (ha x)
  have hset : ∀ (x y : Value) (e : Env) o f, dispatch call (.ref "Array" p) "[]=" [.int 0, y] c ⟨e, o, st.heap.set p (.arr [x]), f⟩ =
      (.ok y, ⟨e, o, st.heap.set p (.arr [y]), f⟩) := fun x y e o f => by rw [dispatch_errinfo_set call y (ha x)]; simp
  obtain ⟨env, out, heap, frames⟩ := st
  simp only at *
  have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => by cases h : c.mode <;> simp [lit, liftE, evalLit, h]
  have har := fun h t => rescueSelect_std h "ArgumentError" t
  have hte := fun h t => rescueSelect_std h "TypeError" t
  have hex := fun h t => rescueSelect_exception h "TypeError" ["%pass_jump"] t
  rw [← hs]
  unfold Code.«cause_message»
  simp only [rubym, constM, constO, hc, hget, hset, rescueM, rescueO, ensureM, ensureO, mtargetO, bindO, pickM, assign, hm, hl0,
    har, hte, hex, Env.lookup_set_self, Env.lookup_set_of_ne, raiseCM_str, raiseVM_exc, evalSend_catch_nil, strLit, evalStr_utf8, liftE, dispatch_excMark_cause, dispatch_exc_message,
    ne_eq, String.reduceEq, not_false_eq_true, and_false, false_and, ite_false, Value.truthy, Error.stops, Bool.false_eq_true, reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **`cause_message(s)` は s を返す**: 別の例外に包んで投げ直しても、`cause` は元の例外（メッセージが s の ArgumentError）で、
呼び出しのあとの状態は、`$!` も含めて呼び出しの前と同じ。`$!` がどんな値のときに呼んでもよい。 -/
theorem cause_message_call (k p : Nat) (g : Value) (s : String) (hE : Errinfo st.heap p g) :
    table [«cause_message»] (k + 1) "cause_message" [.str s] c st = (.ok (.str s), st) := by
  obtain ⟨st', hr, hh, ho, hf⟩ := cause_message_body (c := c) (st := { st with env := [("m", .str s)] })
    (table [«cause_message»] k) s p g hE rfl
  rw [table_call (m := «cause_message») (st2 := st') (v := .str s) rfl rfl (by rw [Code.cause_message_eq]; exact hr)]
  simp only at hh ho
  cases st'; cases st; simp_all

end SpinelSem.Specs.ExceptionCauseMessage
