import SpinelSem.ErrinfoLemmas
import SpinelSem.ExcLemmas
import SpinelSem.FromRuby.ExceptionCauseMessage
import SpinelSem.SpecSupport
import SpinelSem.StrUtf8Lemmas

/-!
# tests/programs/exception_cause_message.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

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
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby.ExceptionCauseMessage

variable {c : Ctx} {st : St}

/-- RangeError でない例外を、選んだ節 `i` が変数 `t` に受ける。 -/
theorem rescueO_catch {mode : IntMode} {arms : List RescueArm} {cls msg : String} {r : Value} {s : St}
    {k : Nat → St → Outcome Value} {i : Nat} {t : MTarget} (h : rescueSelect s.heap cls arms = some (i, some t))
    (hc : cls ≠ "RangeError") :
    rescueO mode arms (.error (.exc cls msg r), s) k = bindO (mtargetO t (.exc cls msg r) s) (fun _ s' => k i s') := by
  simp only [rescueO, h, hc, false_and, ite_false]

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
  have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => by cases h : c.mode <;> simp -implicitDefEqProofs [lit, liftE, evalLit, h]
  have har := fun msg r s k t => rescueO_catch (mode := c.mode) (msg := msg) (r := r) (s := s) (k := k)
    (rescueSelect_std s.heap "ArgumentError" (some t)) (by decide)
  have hte := fun msg r s k t => rescueO_catch (mode := c.mode) (msg := msg) (r := r) (s := s) (k := k)
    (rescueSelect_std s.heap "TypeError" (some t)) (by decide)
  have hex := fun msg r s k t => rescueO_catch (mode := c.mode) (msg := msg) (r := r) (s := s) (k := k)
    (rescueSelect_exception s.heap "TypeError" ["%pass_jump"] (some t)) (by decide)
  have hok : ∀ arms v s k, rescueO c.mode arms (.ok v, s) k = (.ok v, s) := fun _ _ _ _ => rfl
  rw [← hs]
  unfold Code.«cause_message»
  simp only [rubym, constM, constO, hc, hget, hset, rescueM, ensureM, ensureO, mtargetO, bindO, pickM, assign, hm, hl0,
    har, hte, hex, hok, Env.lookup_set_self, Env.lookup_set_of_ne, raiseCM_str, raiseVM_exc, evalSend_catch_nil, strLit, evalStr_utf8, liftE, dispatch_excMark_cause, dispatch_exc_message,
    ne_eq, String.reduceEq, not_false_eq_true, and_false, false_and, ite_false, Value.truthy, Error.stops, Bool.false_eq_true, reduceIte,
    show runtimeName "%exc" = false from by decide]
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
