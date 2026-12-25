import SpinelSem.SpecSupport
import SpinelSem.SymConstLemmas
import SpinelSem.ErrinfoLemmas
import SpinelSem.FromRuby.DepositTotal

/-!
# tests/programs/deposit_total.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DepositTotal.Code.<メソッド名>`）と、
それが評価器と一致すること（`DepositTotal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DepositTotal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DepositTotal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/deposit_total.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DepositTotal.program =
      { stdout := "130\n80\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-! ### deposit（`@total += n`）

トップレベルの `@total` は、読む前の書き換え（`harness/source_rewrite_main_ivars.rb`、docs/decisions/2026-12-25-method-places.md）で
グローバル変数になり、隠れた定数に入れた要素1つの配列（番地 `a`）の 0 番目で読み書きする。

- `deposit_call`: 残高が t なら、`deposit(n)` は残高を t + n にして、t + n を返す。ほかは何も変えない
- `deposit_refund`: `deposit(n)` の後に `deposit(-n)` を呼ぶと、状態は初めと同じに戻る
-/

/-- **deposit の仕様**（Spinel モードでは t + n が int64 に収まる前提 `hfit`）。 -/
theorem deposit_call (ms : Methods) (hf : ms.find? "deposit" = some DepositTotal.«deposit») (k : Nat) (c : Ctx) (st : St)
    {a : Nat} {t : Int} (n : Int) (hK : constGet st.heap "$__sr_iv_total" = some (.ref "Array" a))
    (ha : arrGet st.heap a = some [.int t]) (hfit : Fits c.mode (t + n)) :
    table ms (k + 1) "deposit" [.int n] c st = (.ok (.int (t + n)), st.setHeap a (.arr [.int (t + n)])) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have hb := table_call (ms := ms) (k := k) (vs := [.int n]) (c := c) (st := st) hf rfl
    (st2 := { st with env := [("n", .int n)], heap := st.heap.set a (.arr [.int (t + n)]) }) (v := .int (t + n)) ?_
  · rw [hb]; cases st; rfl
  rw [DepositTotal.Code.«deposit_eq»]
  have hidx : arrIndexE [.int t] 0 = .ok (.int t) := arrIndexE_of_eq (by simp [arrIndex, normIndex])
  have hK' : constGet ({ st with env := [("n", .int n)] } : St).heap "$__sr_iv_total" = some (.ref "Array" a) := hK
  have hn : var "n" c ({ st with env := [("n", .int n)] } : St) = (.ok (.int n), { st with env := [("n", .int n)] }) := by
    simp [rubym, Env.lookup, List.lookup]
  simp only [DepositTotal.Code.«deposit», DepositTotal.«deposit», List.zip, List.zipWith, RubyM.bind_run, bindO_ok, constM_run hK',
    lit_run h0, dispatch_array, arr_index_run (st := { st with env := [("n", .int n)] }) rfl ha, hidx, hn, binop_int,
    evalBinOp_add hfit, liftE_ok]
  rw [arr_set_run (st := { st with env := [("n", .int n)] }) (zs := [.int (t + n)]) rfl ha (by simp [arrSet, normIndex])]
  rfl

/-- **預けて、同じ額を引き出すと、元に戻る**。 -/
theorem deposit_refund (ms : Methods) (hf : ms.find? "deposit" = some DepositTotal.«deposit») (k : Nat) (c : Ctx) (st : St)
    {a : Nat} {t : Int} (n : Int) (hK : constGet st.heap "$__sr_iv_total" = some (.ref "Array" a))
    (ha : arrGet st.heap a = some [.int t]) (hfit : Fits c.mode (t + n)) (ht : Fits c.mode t) :
    table ms (k + 1) "deposit" [.int (-n)] c (table ms (k + 1) "deposit" [.int n] c st).2 = (.ok (.int t), st) := by
  obtain ⟨hlt, hget⟩ : ∃ h : a < st.heap.length, st.heap[a] = .arr [.int t] := by
    have h := ha
    unfold arrGet at h
    split at h <;> simp_all [List.getElem?_eq_some_iff]
  rw [deposit_call ms hf k c st n hK ha hfit]
  have e : t + n + -n = t := by omega
  rw [deposit_call ms hf k c (st.setHeap a (.arr [.int (t + n)])) (t := t + n) (-n)
    (by simpa [St.setHeap, constGet_set_arr ha] using hK) (by simp [St.setHeap, arrGet_set_self hlt]) (by rw [e]; exact ht), e]
  simp [St.setHeap, ← hget]

end SpinelSem.Specs.DepositTotal
