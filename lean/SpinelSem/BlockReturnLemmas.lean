import SpinelSem.ReturnLemmas
import SpinelSem.ProcLemmas
import SpinelSem.HeapLemmas

namespace SpinelSem

/-!
# ブロックの中の return・proc の break・Integer の桁数つきの丸めの仕様の証明のための補題

docs/decisions/2026-12-01-block-return.md。

- `yield` で呼ばれたブロックの本体が `return v` で止まると、`yieldBlkO` が `retOut d v`（`d` はブロックの中の `frames` の長さ）にして
  返す（`yieldBlkO_ret`）。ブロックを渡した呼び出し（`callBlockO`）は、`d` が自分の直前の `frames` の長さなら `return v` に戻す
  （`callBlockO_retOut`）。そこから先は`return` と同じで、ブロックを書いたメソッドの呼び出しが値 v にする
- proc の本体の `break v` は `brkProc a v`（`a` は Proc の番地）。`&blk` を受け取るメソッドにブロックを書いた呼び出し（`homeO`）が
  値 v にする（`homeO_brkProc`）
- `Integer#floor(-k)` などは、`1 ≤ k ≤ 18` で結果が範囲に収まれば `intRoundTo` の値（`intRoundN_neg`）
-/

/-! ## yield で呼ばれるブロックの return -/

theorem retOut_ne_next (d : Nat) (w : Value) : ∀ v, Error.retOut d w ≠ .next v := fun _ h => by cases h
theorem retOut_ne_brk (d : Nat) (w : Value) : ∀ v, Error.retOut d w ≠ .brk v := fun _ h => by cases h
theorem retOut_ne_ret (d : Nat) (w : Value) : ∀ v, Error.retOut d w ≠ .ret v := fun _ h => by cases h

@[simp] theorem handleO_retOut (d : Nat) (v : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.retOut d v), s) k kb = (.error (.retOut d v), s) := rfl

/-- `yield` で呼ばれたブロックの本体が `return v` で止まると、`retOut`（ブロックの中の `frames` の長さ）にして返す。
例外や `break` と同じに、ブロックの中だけの変数を戻し、呼び出し元の変数を `frames` に書き戻す（途中の呼び出しの `ensure` が
それぞれの変数で動くため。docs/decisions/2026-12-07-unwind-restore.md）。 -/
theorem yieldBlkO_ret {ps ls : List String} {run : St → Outcome Value} {ws : List Value} {st : St} {E : Env}
    {F : List Env} (h : st.frames = E :: F) {v : Value} {s : St}
    (hr : run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F } = (.error (.ret v), s)) :
    yieldBlkO ps ls run ws st =
      (.error (.retOut F.length v), { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }) := by
  rw [yieldBlkO_cons h, hr, retToO_ret, handleO_retOut]; rfl

/-- ブロックの `return v` で戻る: メソッドが `retOut d v`（`d` はこの呼び出しの直前の `frames` の長さ）で止まると、
呼び出しは `return v` で止まる（ブロックを書いたメソッドから戻る）。積んだ呼び出し元の変数は戻す（`popFrameSt`）。 -/
theorem callBlockO_retOut {inv : St → Outcome Value} {st s : St} {v : Value}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.retOut st.frames.length v), s)) :
    callBlockO inv st = (.error (.ret v), popFrameSt st s) := by
  simp [callBlockO, h]

/-! ## `&blk` を受け取るメソッドに書いたブロックの break -/

/-- ブロックを書いた呼び出しは、そのブロック（番地 `a` の Proc）の `break v` を値 v にし、ローカル変数と `frames` を呼び出しの前に戻す。 -/
theorem homeO_brkProc (c : String) (a : Nat) (st s : St) (v : Value) :
    homeO true (.ref c a) st (.error (.brkProc a v), s) = (.ok v, { s with env := st.env, frames := st.frames }) := by
  simp [homeO]

/-- ブロックを書いた呼び出しは、正常な戻りをそのまま返す。 -/
theorem homeO_ok (lit : Bool) (pv : Value) (st s : St) (v : Value) : homeO lit pv st (.ok v, s) = (.ok v, s) := by
  cases lit <;> cases pv <;> rfl

/-- `callProcM` は、呼び出しの結果に `homeO` を当てる。 -/
theorem callProcM_run (call : Callee) (f : String) (vs : List Value) (pv : Value) (lit : Bool) (c : Ctx) (st : St) :
    callProcM call f vs pv lit c st = homeO lit pv st (call (procArgName f) (pv :: vs) c st) := rfl

/-- proc（lambda でない）の呼び出し: 本体が `break v` で止まると、`brkProc`（Proc の番地）で止まる。
ローカル変数と `frames` は呼び出しの前に戻す（docs/decisions/2026-12-07-unwind-restore.md）。 -/
theorem table_proc_call_brk {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {c : Ctx} {st st2 : St} {v : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc false ps body env))
    (hb : denote (table ms k) body c { st with env := bindParams env ps (yieldArgs ps ws st.heap) } = (.error (.brk v), st2))
    (hp : body.hasProcRet = false := by no_proc_ret) :
    table ms (k + 1) procCallName (.ref "Proc" p :: ws) c st =
      (.error (.brkProc p v), { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcO, hh, hb, hp]

/-- `&blk` を受け取るメソッドの本体が（`return` でない失敗で）止まると、呼び出しも同じ失敗で止まる（Ruby の例外ならローカル変数を戻す）。 -/
theorem table_procArg_call_error {ms : Methods} {k : Nat} {g b : String} {m : MethodDef} {pv : Value} {ws : List Value}
    {c : Ctx} {st st2 : St} {e : Error}
    (hf : ms.find? (procArgName g) = none) (hbt : blockTarget? ms (procArgName g) = none)
    (hpt : procArgTarget? ms (procArgName g) = some g) (hg : ms.find? g = some m) (hbp : m.blockParam = some b)
    (hok : procArgOk pv = true) (hl : m.params.length = ws.length)
    (hb : denote (table ms k) m.body c { st with env := (b, pv) :: m.params.zip ws } = (.error e, st2))
    (he : ∀ v, e ≠ .ret v := by intro _ h; cases h)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) (procArgName g) (pv :: ws) c st =
      (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2) := by
  rw [table_succ]
  cases e <;> simp_all [invokeO, invokeProcArgO, catchRetO]

/-! ## Integer の桁数つきの丸め -/

/-- `Integer#floor(-k)`・`ceil(-k)`・`round(-k)`・`truncate(-k)`（`1 ≤ k ≤ 18`）は、結果がモードの範囲に収まれば
`10^k` の倍数への丸め `intRoundTo r n k`。 -/
theorem intRoundN_neg {mode : IntMode} {r : FloatRound} {n : Int} {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 18)
    (hf : Fits mode (intRoundTo r n k)) : intRoundN mode r n (-(k : Int)) = .ok (.int (intRoundTo r n k)) := by
  have hk : (-(-(k : Int))).toNat = k := by omega
  unfold intRoundN
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hk]
  cases mode with
  | cruby => rfl
  | spinel =>
    rcases hf with hf | ⟨hlo, hhi⟩
    · cases hf
    · have h5 : inInt64 (intRoundTo r n k) = true := by
        simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
      rw [ite_eq_left ⟨by omega, h5⟩]

/-- 100 での切り捨て（`fdiv` は正の除数では `/` と同じ）。 -/
theorem fdiv_pow10_two (a : Int) : a.fdiv (10 ^ 2) = a / 100 := by
  rw [Int.fdiv_eq_ediv]; simp

/-- 100 の倍数への切り上げと切り捨ての差は、100 の倍数なら 0、そうでなければ 100。 -/
theorem ceil_sub_floor_two (n : Int) : intCeilPow10 n 2 - intFloorPow10 n 2 = if n % 100 = 0 then 0 else 100 := by
  simp only [intCeilPow10, intFloorPow10, fdiv_pow10_two]
  split <;> omega

end SpinelSem
