import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SeatCounter
import SpinelSem.HeapLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/seat_counter.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SeatCounter.Code.<メソッド名>`）と、
それが評価器と一致すること（`SeatCounter.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SeatCounter.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SeatCounter

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/seat_counter.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SeatCounter.program =
      { stdout := "2\n2\n-2\n0\n\"seat 7\"\n7\nundefined method 'reserve' for main\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### def で書いた代入のメソッドへの `counter.left -= n`

読む前の書き換え（`harness/source_rewrite.rb` の `OperandPass`、docs/decisions/2026-12-27-definition-forms.md）で、
`counter.left -= n` は、受け手を1度だけ計算して `counter.left` を読み、引いた値を `left=` に渡す形になる。

- `take_call`: `take(counter, n)` は、残り t から n を引いた値を返す（`left=` が返す `:stored` ではない）。
  カウンターの残りは、引いた値と 0 の大きいほうになる。ほかのオブジェクトと出力は変わらない
- `take_never_negative`: 何人を案内しても、残りは 0 より小さくならない
-/

/-- このファイルのメソッド表。 -/
abbrev ms : Methods := SeatCounter.«SeatCounter».toMethods ++ [SeatCounter.«take»]

/-- 0 より小さくしない残り。 -/
def atLeastZero (n : Int) : Int := if n < 0 then 0 else n

/-- `counter.left` は、いまの残りを返す。 -/
theorem left_run (k r : Nat) (t : Int) (c : Ctx) (st : St) (hf : fieldsGet st.heap r = some [("@left", .int t)]) :
    table ms (k + 1) (methodKey "SeatCounter" "left") [.ref "SeatCounter" r] c st = (.ok (.int t), st) := by
  have hr : curRef [("self", .ref "SeatCounter" r)] = some r := rfl
  refine table_call (m := { name := methodKey "SeatCounter" "left", params := [selfKey], body := SeatCounter.SeatCounter.«left».body })
      (st2 := { st with env := [(selfKey, .ref "SeatCounter" r)] }) rfl rfl ?_
  rw [SeatCounter.Code.SeatCounter.«left_eq»]
  simp [SeatCounter.Code.SeatCounter.«left», rubym, ivar, ivarO, hr, selfKey, hf, Env.lookup_cons]

/-- `counter.left = v` が呼ぶメソッドは、v と 0 の大きいほうを残りにして、`:stored` を返す。 -/
theorem set_run (k r : Nat) (t v : Int) (c : Ctx) (st : St) (hf : fieldsGet st.heap r = some [("@left", .int t)]) :
    table ms (k + 1) (methodKey "SeatCounter" "left=") [.ref "SeatCounter" r, .int v] c st =
      (.ok (.sym "stored"), st.setHeap r (.fields [("@left", .int (atLeastZero v))])) := by
  have hr : curRef [("self", .ref "SeatCounter" r), ("value", .int v)] = some r := rfl
  refine table_call (m := { name := methodKey "SeatCounter" "left=", params := [selfKey, "value"], body := SeatCounter.SeatCounter.«left=».body })
      (st2 := { env := [(selfKey, .ref "SeatCounter" r), ("value", .int v)], out := st.out, heap := st.heap.set r (.fields [("@left", .int (atLeastZero v))]), frames := st.frames }) rfl rfl ?_
  rw [SeatCounter.Code.SeatCounter.«left=_eq»]
  by_cases h : v < 0 <;>
    simp [SeatCounter.Code.SeatCounter.«left=», rubym, ivarSet, ivarSetO, hr, selfKey, hf, symLit, Env.lookup_cons, evalBinOp, intBinOp, liftE, h, atLeastZero, Env.ivarUpd, Env.put, St.setHeap]

/-- **`take(counter, n)` は、残り t から n を引いた値を返し、残りをその値と 0 の大きいほうにする**。
ほかのオブジェクト、出力、呼んだ側のローカル変数は変わらない。 -/
theorem take_call (k r : Nat) (t n : Int) (c : Ctx) (st : St) (hf : fieldsGet st.heap r = some [("@left", .int t)]) (hn : Fits c.mode (t - n)) :
    table ms (k + 2) "take" [.ref "SeatCounter" r, .int n] c st =
      (.ok (.int (t - n)), st.setHeap r (.fields [("@left", .int (atLeastZero (t - n)))])) := by
  refine table_call (k := k + 1) (m := SeatCounter.«take»)
    (st2 := { env := [("%asgn1v", .int (t - n)), ("%asgn1r", .ref "SeatCounter" r), ("__sr_1", .ref "SeatCounter" r), ("counter", .ref "SeatCounter" r), ("n", .int n)], out := st.out,
              heap := st.heap.set r (.fields [("@left", .int (atLeastZero (t - n)))]), frames := st.frames }) rfl rfl ?_
  have h1 : ∀ S : St, S.heap = st.heap → dispatch (table ms (k + 1)) (.ref "SeatCounter" r) "left" [] c S = (.ok (.int t), S) := by
    intro S hS
    rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
    exact left_run k r t c S (hS ▸ hf)
  have h2 : ∀ S : St, S.heap = st.heap → dispatch (table ms (k + 1)) (.ref "SeatCounter" r) "left=" [.int (t - n)] c S =
      (.ok (.sym "stored"), S.setHeap r (.fields [("@left", .int (atLeastZero (t - n)))])) := by
    intro S hS
    rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
    exact set_run k r t (t - n) c S (hS ▸ hf)
  rw [SeatCounter.Code.«take_eq»]
  simp [SeatCounter.Code.«take», SeatCounter.«take», rubym, Env.lookup_cons, Env.set, h1, h2, evalBinOp_sub hn, St.setHeap]

/-- **残りは 0 より小さくならない**。 -/
theorem take_never_negative (n : Int) : 0 ≤ atLeastZero n := by
  unfold atLeastZero; split <;> omega

end SpinelSem.Specs.SeatCounter
