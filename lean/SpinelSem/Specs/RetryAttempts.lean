import SpinelSem.SpecSupport
import SpinelSem.RetryLemmas
import SpinelSem.FromRuby.RetryAttempts

/-!
# tests/programs/retry_attempts.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RetryAttempts.Code.<メソッド名>`）と、
それが評価器と一致すること（`RetryAttempts.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RetryAttempts.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RetryAttempts

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/retry_attempts.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RetryAttempts.program =
      { stdout := "1\n3\n-1\n1\n5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階41: 上限つきのやり直し（rescue の retry と else）

docs/decisions/2026-12-02-struct-retry.md。`attempts(n, limit)` は、n 回目より前の試みが失敗する `flaky` を、
上限 limit 回までやり直す。

- `flaky_call`: `flaky(t, n)` は t < n なら ArgumentError「not yet」、そうでなければ t を返す（状態は変えない）
- `attempts_call`: 1 ≤ limit なら、`attempts(n, limit)` は n ≤ limit のとき max(n, 1)（何回目で成功したか）、
  そうでなければ -1 を返す（状態は変えない）

前提: 繰り返しの上限（`c.fuel`）が limit より大きい。Spinel モードでは limit が int64 に収まる。
-/

/-- `attempts` を呼ぶ時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := [RetryAttempts.«attempts», RetryAttempts.«flaky»]

theorem flaky_call (t n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "flaky" [.int t, .int n] c st =
      if t < n then (.error (.exc "ArgumentError" "not yet"), st) else (.ok (.int t), st) := by
  by_cases h : t < n
  · rw [table_call_error (m := RetryAttempts.«flaky») (e := .exc "ArgumentError" "not yet")
      (st2 := { st with env := [("k", .int t), ("n", .int n)] }) rfl rfl]
    · simp [h]
    · rw [RetryAttempts.Code.flaky_eq]
      simp [RetryAttempts.Code.flaky, rubym, RetryAttempts.«flaky», h, evalBinOp_lt, raiseCM_str,
        strLit_run (s := "not yet") (by decide)]
  · rw [table_call_pure { st with env := [("k", .int t), ("n", .int n)] } (m := RetryAttempts.«flaky») (v := .int t) rfl rfl]
    · simp [h]
    · rw [RetryAttempts.Code.flaky_eq]
      simp [RetryAttempts.Code.flaky, rubym, RetryAttempts.«flaky», h, evalBinOp_lt]
    · rfl

/-- `attempts` のローカル変数（`tries` が t）。 -/
def triesSt (st : St) (n limit t : Int) : St :=
  { st with env := [("tries", .int t), ("n", .int n), ("limit", .int limit)] }

/-- `begin` の本体（`tries += 1; flaky(tries, n)`）。 -/
abbrev bodyM (call : Callee) : RubyM Value := do
  let _ ← assign "tries" (← binop .add (← var "tries") (← lit 1))
  call "flaky" [← var "tries", ← var "n"]

/-- `rescue ArgumentError` の節の本体（`retry if tries < limit; -1`）。 -/
abbrev handlerM : RubyM Value := do
  let _ ← if (← binop .lt (← var "tries") (← var "limit")).truthy then (do retryM) else (do pure .nil)
  lit (-1)

/-- `rescue ArgumentError` の節は ArgumentError を捕まえる（ヒープの継承の印によらない）。 -/
theorem select_arg (h : Heap) :
    rescueSelect h "ArgumentError" [{ classes := ["ArgumentError"], var := none }] = some (0, none) := by
  have hc : classAncestorsH h "ArgumentError" = classAncestors "ArgumentError" := by
    unfold classAncestorsH
    cases h.length <;> simp [ancestorsH, show isExcClass "ArgumentError" = true by decide]
  simp only [rescueSelect, RescueArm.catches, hc]
  decide

theorem attempts_code (call : Callee) :
    RetryAttempts.Code.«attempts» call = (do
      let _ ← assign "tries" (← lit 0)
      rescueExM (bodyM call) [{ classes := ["ArgumentError"], var := none }] [handlerM] (do var "tries") true) := rfl

/-- やり直しの繰り返し: tries が t（0 ≤ t < limit、それまでの試みはすべて失敗）のところから、上限 i が limit - t 以上あれば、
n ≤ limit なら max(n, t + 1)、そうでなければ -1 で終わる。 -/
theorem attempts_loop (n limit : Int) (k : Nat) (c : Ctx) (st : St) (hlim : Fits c.mode limit) :
    ∀ (i : Nat) (t : Int), 0 ≤ t → t < limit → limit - t ≤ i →
      ∃ x, rescueLoop (bodyM (table methods (k + 1))) [{ classes := ["ArgumentError"], var := none }] [handlerM]
          (do var "tries") true c i (triesSt st n limit t) =
        (.ok (.int (if n ≤ limit then max n (t + 1) else -1)), triesSt st n limit x) := by
  intro i
  induction i with
  | zero => intro t _ h1 h2; omega
  | succ i ih =>
    intro t h0 h1 h2
    have h1' : Fits c.mode 1 := fits_of_nonneg (by omega) (by omega)
    have hm1 : Fits c.mode (-1) := by
      rcases hlim with h | ⟨_, _⟩
      · exact .inl h
      · exact .inr ⟨by simp [int64Min], by simp [int64Max]⟩
    have hadd : Fits c.mode (t + 1) := by
      rcases hlim with h | ⟨_, h⟩
      · exact .inl h
      · exact .inr ⟨by simp [int64Min]; omega, by omega⟩
    have hbody : bodyM (table methods (k + 1)) c (triesSt st n limit t) =
        if t + 1 < n then (.error (.exc "ArgumentError" "not yet"), triesSt st n limit (t + 1))
        else (.ok (.int (t + 1)), triesSt st n limit (t + 1)) := by
      simp only [bodyM, rubym, var_run, lit_run h1', binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, triesSt, Env.lookup, List.lookup, beq_self_eq_true,
        evalBinOp_add hadd, assign_run, Env.set]
      simp [flaky_call, Env.lookup]
    by_cases hn : t + 1 < n
    · simp only [hn, ite_true] at hbody
      by_cases hl : t + 1 < limit
      · -- 失敗して、まだ上限に届いていないので retry
        have hh : pickM [handlerM] 0 c (triesSt st n limit (t + 1)) = (.error .retry, triesSt st n limit (t + 1)) := by
          simp [pickM, handlerM, rubym, var_run, triesSt, Env.lookup, List.lookup, evalBinOp_lt, hl, retryM_run]
        rw [rescueLoop_retry hbody (select_arg _) (by simp) hh]
        obtain ⟨x, hx⟩ := ih (t + 1) (by omega) hl (by omega)
        refine ⟨x, hx.trans ?_⟩
        have : max n (t + 1 + 1) = max n (t + 1) := by omega
        rw [this]
      · -- 失敗して上限に届いたので -1（このとき n > limit）
        have hh : pickM [handlerM] 0 c (triesSt st n limit (t + 1)) = (.ok (.int (-1)), triesSt st n limit (t + 1)) := by
          simp [pickM, handlerM, rubym, var_run, triesSt, Env.lookup, List.lookup, evalBinOp_lt, hl, lit_run hm1]
        refine ⟨t + 1, ?_⟩
        rw [rescueLoop_caught hbody (select_arg _) (by simp) hh (by simp)]
        have : ¬ n ≤ limit := by omega
        simp [this]
    · -- 成功したので else の節（tries の値）
      simp only [hn, ite_false] at hbody
      refine ⟨t + 1, ?_⟩
      rw [rescueLoop_ok hbody]
      simp only [ite_true, rubym, var_run, triesSt, Env.lookup, List.lookup, beq_self_eq_true]
      have : n ≤ limit := by omega
      have hmx : max n (t + 1) = t + 1 := by omega
      simp [this, hmx]

/-- **`attempts(n, limit)` の仕様**: 1 ≤ limit なら、n ≤ limit のとき max(n, 1) 回目で成功してその回数を返し、
そうでなければ -1 を返す（状態は変えない）。 -/
theorem attempts_call (n limit : Int) (hl : 1 ≤ limit) (k : Nat) (c : Ctx) (hlim : Fits c.mode limit)
    (hfuel : limit < c.fuel) (st : St) :
    table methods (k + 2) "attempts" [.int n, .int limit] c st =
      (.ok (.int (if n ≤ limit then max n 1 else -1)), st) := by
  obtain ⟨x, hx⟩ := attempts_loop n limit k c st hlim c.fuel 0 (by omega) (by omega) (by omega)
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  refine table_call_pure (triesSt st n limit x) (m := RetryAttempts.«attempts») rfl rfl ?_ rfl rfl
  rw [RetryAttempts.Code.attempts_eq, attempts_code]
  have hs : (⟨Env.set (RetryAttempts.«attempts».params.zip [.int n, .int limit]) "tries" (.int 0), st.out, st.heap,
      st.frames⟩ : St) = triesSt st n limit 0 := by
    simp [triesSt, Env.set, RetryAttempts.«attempts»]
  simp only [rubym, lit_run h0, assign_run, rescueExM_run]
  rw [hs]
  simpa using hx

end SpinelSem.Specs.RetryAttempts
