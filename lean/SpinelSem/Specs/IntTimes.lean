import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntTimes
import SpinelSem.BlockRunLemmas

/-!
# tests/programs/int_times.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntTimes.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntTimes.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntTimes.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntTimes

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_times.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntTimes.program =
      { stdout := "0\n1\n2\n0\n-2\n0\n20\n40\n5\n400\n6\nnil\n[10, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Ruby の `int_times` と意味論の組み込みの `times`（実証「Integer#times の裏づけ」）

`int_times(n) { |i| ... }` は CRuby 4.0.4 の numeric.rb の `Integer#times` を写したもの（`tests/programs/int_times.rb`）。
意味論は組み込みの `n.times { ... }` を Lean で直接定めている（`blockSendO` の `times`。`blockLoop` と `timesNext`）。
ここでは、二つがどんなブロックでも同じ結果になることを示す（出力・`break`・`next`・ブロックの中の `return`・例外・fuel 切れを含む）。

- `int_times_call`（値の段階）: 受け手の値が Integer `n` なら、`int_times` を呼んだ結果は組み込みの `times` の結果と等しい
  （メソッド本体の fuel が `n + 12` 以上、組み込みの繰り返しの上限が `n + 1` 以上のとき。等式そのもの）
- `int_times_eq_times`（式の段階）: 受け手の式が Integer に評価されるなら、十分大きなすべての fuel で
  `eval (int_times(e) { |ps| body })` = `eval (e.times { |ps| body })`
- `int_times_eq_times_tame`: ブロックの本体が `tame` の範囲なら、`BlockRunOk` の前提なしで同じことが言える

前提: ブロックの引数は 0 個か 1 個（組み込みの `times` は 2 個以上を意味論の対象外にする）、Spinel モードでは `n ≤ int64Max`
（`i + 1` があふれない）、ブロックの本体が `BlockRunOk`（`lean/SpinelSem/BlockRunLemmas.lean`）。

系（ブロックが受け手の変数を書き換えても回数は呼んだときの値）: 組み込みの `times` は `timesNext n` で回り、`timesNext` は状態を見ない
（`timesNext_indep`）。`int_times` は引数 `n` に値を写してから回るので、`n.times { n = 10 }` のように受け手の変数を
書き換えても回数は変わらない。Spinel の組み込みの `times` は受け手を読み直す（reports/2026-11-30-times-receiver-reevaluated.md）。
-/

open SpinelSem.BlockRun

def tenv (n : Int) (k : Nat) : Env := [("i", .int k), (blockMarker, .bool true), ("n", .int n)]

def lift (n : Int) (bs : St) (k : Nat) : St := { bs with env := tenv n k, frames := bs.env :: bs.frames }

/-- 失敗のうち、ループやブロックの呼び出しが受け止めないもの。 -/
def Plain (F : List Env) (e : Error) : Prop :=
  (∀ v, e ≠ .brk v) ∧ (∀ v, e ≠ .ret v) ∧ (∀ v, e ≠ .next v) ∧ (∀ v, e ≠ .brkOut F.length v) ∧
    (∀ v, e ≠ .retOut F.length v) ∧ (∀ c m r, e ≠ .exc c m r)

def StepRel (F : List Env) (n : Int) (k : Nat) (ry bx : Outcome Value) : Prop :=
  (∃ v s, bx = (.ok v, s) ∧ ry = (.ok v, lift n s k) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.brk v), s) ∧ ry = (.error (.brkOut F.length v), lift n s k) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.ret v), s) ∧ ry = (.error (.retOut F.length v), s)) ∨
  (∃ e s, bx = (.error e, s) ∧ ry = (.error e, s) ∧ Plain F e) ∨
  (∃ c m r s, bx = (.error (.exc c m r), s) ∧ ry = (.error (.exc c m r), lift n s k) ∧ s.frames = F)

theorem step {F : List Env} {run : St → Outcome Value} (hrun : BlockRunOk F run) {ps ls : List String}
    (hps : ps.length ≤ 1) (n : Int) (k : Nat) (bs : St) (hF : bs.frames = F) :
    StepRel F n k (yieldBlkO ps ls run [.int k] (lift n bs k)) (blockO ps ls run [.int k] bs) := by
  have hin : { lift n bs k with env := bindParams bs.env ps (yieldArgs ps [.int k] (lift n bs k).heap), frames := bs.frames } =
      { bs with env := bindParams bs.env ps [.int k] } := by cases bs; rfl
  have hc : ps.length ≤ 1 ∧ [Value.int k].length ≤ 1 ∨ ps.length = 2 ∧ [Value.int k].length = 2 := Or.inl ⟨hps, by simp⟩
  obtain ⟨hok, hnx, hbk, hbo, hro⟩ := hrun { bs with env := bindParams bs.env ps [.int k] } hF
  subst hF
  simp only [yieldBlkO, lift, blockO, ite_eq_left hc]
  simp only [lift] at hin
  rw [hin]
  rcases hr : run { bs with env := bindParams bs.env ps [.int k] } with ⟨e | v, s⟩
  · cases e with
    | next v =>
      refine Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hnx v s hr⟩
      cases s; rfl
    | brk v =>
      refine Or.inr (Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hbk v s hr⟩)
      cases s; rfl
    | ret v => exact Or.inr (Or.inr (Or.inl ⟨v, s, rfl, rfl⟩))
    | brkOut d v =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨.brkOut d v, s, rfl, rfl, ?_⟩)))
      have := hbo d v s hr
      refine ⟨by simp, by simp, by simp, ?_, by simp, by simp⟩
      intro w h; cases h; exact this rfl
    | retOut d v =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨.retOut d v, s, rfl, rfl, ?_⟩)))
      have := hro d v s hr
      refine ⟨by simp, by simp, by simp, by simp, ?_, by simp⟩
      intro w h; cases h; exact this rfl
    | exc c m r =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨c, m, r, { s with env := restoreVars bs.env ls s.env, frames := bs.frames },
        rfl, ?_, rfl⟩)))
      cases s; rfl
    | _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, s, rfl, rfl, by simp [Plain]⟩)))
  · refine Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hok v s hr⟩
    cases s; rfl


section Loop
variable {mode : IntMode} {ms : Methods}

abbrev cnd : Expr := .binop .lt (.var "i") (.var "n")
abbrev bdy : Expr := .seq (.yield [(.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1)))

def LoopRel (F : List Env) (n : Int) (ry : Outcome Value) (bx : Outcome (List Value)) : Prop :=
  (∃ vs s j, bx = (.ok vs, s) ∧ ry = (.ok .nil, lift n s j) ∧ s.frames = F) ∨
  (∃ v s j, bx = (.error (.brk v), s) ∧ ry = (.error (.brkOut F.length v), lift n s j) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.ret v), s) ∧ ry = (.error (.retOut F.length v), s)) ∨
  (∃ e s, bx = (.error e, s) ∧ ry = (.error e, s) ∧ Plain F e) ∨
  (∃ c m r s j, bx = (.error (.exc c m r), s) ∧ ry = (.error (.exc c m r), lift n s j) ∧ s.frames = F)

theorem LoopRel.cons {F : List Env} {n : Int} {ry : Outcome Value} {bx : Outcome (List Value)} (h : LoopRel F n ry bx)
    (v : Value) : LoopRel F n ry (bindO bx (fun vs s => (.ok (v :: vs), s))) := by
  rcases h with ⟨vs, s, j, rfl, rfl, hF⟩ | ⟨w, s, j, rfl, rfl, hF⟩ | ⟨w, s, rfl, rfl⟩ | ⟨e, s, rfl, rfl, hp⟩ |
    ⟨c, m, r, s, j, rfl, rfl, hF⟩
  · exact Or.inl ⟨v :: vs, s, j, rfl, rfl, hF⟩
  · exact Or.inr (Or.inl ⟨w, s, j, rfl, rfl, hF⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, s, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, m, r, s, j, rfl, rfl, hF⟩)))

@[simp] theorem lift_env (n : Int) (bs : St) (k : Nat) : (lift n bs k).env = tenv n k := rfl

theorem tenv_i (n : Int) (k : Nat) : (tenv n k).lookup "i" = .int k := by simp [tenv, Env.lookup, blockMarker]
theorem tenv_n (n : Int) (k : Nat) : (tenv n k).lookup "n" = .int n := by simp [tenv, Env.lookup, List.lookup, blockMarker]
theorem tenv_marker (n : Int) (k : Nat) : List.lookup blockMarker (tenv n k) = some (.bool true) := by
  simp [tenv, List.lookup, blockMarker]
theorem tenv_set (n : Int) (k : Nat) : (tenv n k).set "i" (.int (k + 1)) = tenv n (k + 1) := by
  simp [tenv, Env.set, blockMarker]

theorem lift_set (n : Int) (s : St) (k : Nat) :
    { lift n s k with env := (lift n s k).env.set "i" (.int ((k + 1 : Nat) : Int)) } = lift n s (k + 1) := by
  simp only [lift_env]; rfl

theorem add_one_ok {n : Int} (hn : mode = .spinel → n ≤ int64Max) {k : Nat} (hk : (k : Int) < n) :
    evalBinOp mode .add (.int k) (.int 1) = .ok (.int ((k + 1 : Nat) : Int)) := by
  cases mode with
  | cruby => simp [evalBinOp, intBinOp, IntMode.check]
  | spinel =>
    have := hn rfl
    simp only [int64Max] at this
    simp only [evalBinOp, intBinOp, IntMode.check]
    rw [ite_eq_left]
    · simp
    · simp only [inInt64, int64Min, int64Max, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

theorem evalLit_one : evalLit mode 1 = .ok (.int 1) := by cases mode <;> rfl

theorem loop {F : List Env} {run : St → Outcome Value} (hrun : BlockRunOk F run) {ps ls : List String}
    (hps : ps.length ≤ 1) {n : Int} (hn : mode = .spinel → n ≤ int64Max) :
    ∀ (d k : Nat) (bs : St) (H B : Nat), n ≤ (k : Int) + d → d + 8 ≤ H → d + 1 ≤ B → bs.frames = F →
      LoopRel F n (eval mode ms H (.whileLoop cnd bdy) (lift n bs k) (some (yieldBlkO ps ls run)))
        (blockLoop (blockO ps ls run) (timesNext n) k B bs) := by
  intro d
  induction d with
  | zero =>
    intro k bs H B hk hH hB hF
    obtain ⟨H, rfl⟩ : ∃ H', H = H' + 7 + 1 := ⟨H - 8, by omega⟩
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hnk : ¬ ((k : Int) < n) := by omega
    simp only [eval_while, eval_binop, binopO, eval_var_succ, bindO_ok]
    simp only [lift, tenv_i, tenv_n, evalBinOp, intBinOp, liftE, bindO_ok, Value.truthy, hnk,
      ite_false, blockLoop, timesNext]
    exact Or.inl ⟨[], bs, k, rfl, rfl, hF⟩
  | succ d ih =>
    intro k bs H B hk hH hB hF
    obtain ⟨H, rfl⟩ : ∃ H', H = H' + 7 + 1 := ⟨H - 8, by omega⟩
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    by_cases hnk : (k : Int) < n
    · obtain ⟨d', hd⟩ : ∃ d', d = d' := ⟨d, rfl⟩
      have hstep := step (ls := ls) hrun hps n k bs hF
      have hc : eval mode ms (H + 7) cnd (lift n bs k) (some (yieldBlkO ps ls run)) =
          (.ok (.bool true), lift n bs k) := by
        simp only [cnd, eval_binop, binopO, eval_var_succ, bindO_ok, lift_env, tenv_i, tenv_n, evalBinOp, intBinOp, liftE,
          decide_eq_true hnk]
      have hy : eval mode ms (H + 6) (.yield [.var "i"]) (lift n bs k) (some (yieldBlkO ps ls run)) =
          yieldBlkO ps ls run [.int k] (lift n bs k) := by
        simp only [eval_yield, evalArgs_cons, eval_var_succ, evalArgs_nil_succ, bindO_ok, lift_env, tenv_i, yieldO,
          tenv_marker]
      have ha : ∀ s : St, eval mode ms (H + 6) (.assign "i" (.binop .add (.var "i") (.int 1))) (lift n s k)
          (some (yieldBlkO ps ls run)) = (.ok (.int ((k + 1 : Nat) : Int)), lift n s (k + 1)) := by
        intro s
        simp only [eval_assign, eval_binop, binopO, eval_var_succ, eval_int_succ, bindO_ok, lift_env, tenv_i, evalLit_one, liftE,
          add_one_ok hn hnk]
        rw [← lift_set]; rfl
      rw [eval_while, hc, bindO_ok]
      simp only [Value.truthy, ite_true]
      rw [bdy, eval_seq, hy]
      simp only [blockLoop, timesNext, ite_eq_left hnk]
      rcases hstep with ⟨v, s, hb, hr, hsF⟩ | ⟨v, s, hb, hr, hsF⟩ | ⟨v, s, hb, hr⟩ | ⟨e, s, hb, hr, hp⟩ |
        ⟨c, m, r, s, hb, hr, hsF⟩
      · rw [hr, hb, bindO_ok, bindO_ok, ha, handleO_ok]
        exact (ih (k + 1) s (H + 7) B (by push_cast; omega) (by omega) (by omega) hsF).cons v
      · rw [hr, hb, bindO_error, bindO_error, handleO_brkOut]
        exact Or.inr (Or.inl ⟨v, s, k, rfl, rfl, hsF⟩)
      · rw [hr, hb, bindO_error, bindO_error]
        rw [handleO_plain (by simp) (by simp)]
        exact Or.inr (Or.inr (Or.inl ⟨v, s, rfl, rfl⟩))
      · rw [hr, hb, bindO_error, bindO_error, handleO_plain hp.2.2.1 hp.1]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hp⟩)))
      · rw [hr, hb, bindO_error, bindO_error, handleO_exc]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, m, r, s, k, rfl, rfl, hsF⟩)))
    · simp only [eval_while, eval_binop, binopO, eval_var_succ, bindO_ok]
      simp only [lift, tenv_i, tenv_n, evalBinOp, intBinOp, liftE, bindO_ok, Value.truthy, hnk,
        ite_false, blockLoop, timesNext]
      exact Or.inl ⟨[], bs, k, rfl, rfl, hF⟩

theorem callBlockO_plain {inv : St → Outcome Value} {st s : St} {e : Error} (hp : Plain st.frames e)
    (h : inv { st with frames := st.env :: st.frames } = (.error e, s)) : callBlockO inv st = (.error e, s) := by
  obtain ⟨_, _, _, h4, h5, h6⟩ := hp
  simp only [callBlockO, h]
  cases e with
  | brkOut d v =>
    have : d ≠ st.frames.length := fun hd => h4 v (by rw [hd])
    simp [this]
  | retOut d v =>
    have : d ≠ st.frames.length := fun hd => h5 v (by rw [hd])
    simp [this]
  | exc c m r => exact absurd rfl (h6 c m r)
  | _ => rfl

/-- **Ruby で書いた `int_times` と意味論の組み込みの `times` は同じ結果**（値の段階）。 -/
theorem int_times_call {F : List Env} {run : St → Outcome Value} {ps ls : List String} {n : Int} {st : St} {G B : Nat}
    (hf : Methods.find? ms (blockName "int_times") = none)
    (ht : blockTarget? ms (blockName "int_times") = some "int_times")
    (hd : Methods.find? ms "int_times" = some IntTimes.«int_times»)
    (hF : st.frames = F) (hrun : BlockRunOk F run) (hps : ps.length ≤ 1) (hn : mode = .spinel → n ≤ int64Max)
    (hG : n.toNat + 12 ≤ G) (hB : n.toNat + 1 ≤ B) :
    callBlockO (invokeO mode ms (fun m s' => eval mode ms G m.body s' (some (yieldBlkO ps ls run)))
        (blockName "int_times") [.int n]) st =
      blockSendO mode (blockO ps ls run) B (.int n) "times" [] st := by
  obtain ⟨G, rfl⟩ : ∃ G', G = G' + 12 := ⟨G - 12, by omega⟩
  have hL := loop (ms := ms) (ls := ls) hrun hps hn n.toNat 0 st (G + 10) B (by omega) (by omega) hB hF
  have h0 : ({ st with frames := st.env :: st.frames, env := [(blockMarker, .bool true), ("n", .int n)] } : St).env.set "i"
      (.int 0) = (lift n st 0).env := by simp [lift, tenv, Env.set, blockMarker]
  have hbody : ∀ s0 : St, s0 = { st with frames := st.env :: st.frames, env := [(blockMarker, .bool true), ("n", .int n)] } →
      eval mode ms (G + 12) IntTimes.«int_times».body s0 (some (yieldBlkO ps ls run)) =
      bindO (eval mode ms (G + 10) (.whileLoop cnd bdy) (lift n st 0) (some (yieldBlkO ps ls run)))
        (fun _ st1 => eval mode ms (G + 10) (.var "n") st1 (some (yieldBlkO ps ls run))) := by
    intro s0 hs0
    simp only [IntTimes.«int_times»]
    rw [eval_seq, eval_assign, eval_int_succ]
    have : evalLit mode 0 = .ok (.int 0) := by cases mode <;> rfl
    simp only [this, liftE, bindO_ok]
    rw [eval_seq]
    congr 2
    subst hs0
    rw [h0]; rfl
  simp only [blockSendO, callBlockO, invokeO, hf, ht, invokeBlockO, hd]
  have hpar : IntTimes.«int_times».params = ["n"] := rfl
  have hpr : IntTimes.«int_times».body.hasProcRet = false := rfl
  simp only [hpar, List.length_cons, List.length_nil, ite_true, List.zip_cons_cons, List.zip_nil_right, hpr,
    withHomeO_false]
  rw [hbody]
  case a => rfl
  subst hF
  rcases hL with ⟨vs, s, j, hb, hr, hsF⟩ | ⟨v, s, j, hb, hr, hsF⟩ | ⟨v, s, hb, hr⟩ | ⟨e, s, hb, hr, hp⟩ |
    ⟨c, m, r, s, j, hb, hr, hsF⟩
  · rw [hb, hr, bindO_ok, eval_var_succ]
    simp only [tenv_n, catchRetO_ok, catchBrkO_ok, popFrameO, lift]
  · rw [hb, hr, bindO_error, catchRetO_brkOut]
    simp only [catchBrkO_brk, popFrameO, lift, ite_true]
  · rw [hb, hr, bindO_error, catchRetO_plain (by simp), catchBrkO_plain (by simp)]
    simp
  · rw [hb, hr, bindO_error, catchRetO_plain hp.2.1, catchBrkO_plain hp.1]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    cases e <;> simp_all
  · rw [hb, hr, bindO_error]
    simp only [catchRetO_exc, catchBrkO_exc, excFix_exc, popFrameSt, lift, List.headD_cons]
    cases s; simp_all

/-- **式の段階**: 受け手の式 `e` が Integer `n` に評価されるなら、`int_times(e) { |ps| body }` と組み込みの
`e.times { |ps| body }` は、十分大きなすべての fuel で同じ結果（出力・`break`・`next`・`return`・例外を含む）。 -/
theorem int_times_eq_times {e body : Expr} {ps ls : List String} {st st1 : St} {blk : Option Blk} {n : Int}
    (hf : Methods.find? ms (blockName "int_times") = none)
    (ht : blockTarget? ms (blockName "int_times") = some "int_times")
    (hd : Methods.find? ms "int_times" = some IntTimes.«int_times»)
    (hps : ps.length ≤ 1) (hn : mode = .spinel → n ≤ int64Max)
    (he : ∃ N, ∀ G, N ≤ G → eval mode ms G e st blk = (.ok (.int n), st1))
    (hrun : ∀ G, BlockRunOk st1.frames (fun s => eval mode ms G body s blk)) :
    ∃ N, ∀ G, N ≤ G →
      eval mode ms G (.callBlock "int_times" [e] ps ls body) st blk =
        eval mode ms G (.sendBlock e "times" [] ps ls body) st blk := by
  obtain ⟨N, hN⟩ := he
  refine ⟨N + n.toNat + 14, fun G hG => ?_⟩
  obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 + 1 := ⟨G - 2, by omega⟩
  rw [eval_callBlock, evalArgs_cons, hN G (by omega), bindO_ok]
  obtain ⟨G0, hG0⟩ : ∃ G0, G = G0 + 1 := ⟨G - 1, by omega⟩
  rw [hG0, evalArgs_nil_succ, bindO_ok, bindO_ok, ← hG0, eval_sendBlock, hN (G + 1) (by omega), bindO_ok,
    evalArgs_nil_succ, bindO_ok]
  exact int_times_call hf ht hd rfl (hrun (G + 1)) hps hn (by omega) (by omega)

end Loop

/-- 組み込みの `times` の次の値は状態によらない（系「回数は呼んだときの値」の根拠）。 -/
theorem timesNext_indep (n : Int) (i : Nat) (st st' : St) : timesNext n i st = timesNext n i st' := rfl

/-- **`int_times_eq_times` の、受け手が変数でブロックの本体が `tame` の範囲の形**: 前提はメソッド表と引数の数と
（Spinel モードの）受け手の範囲だけ。 -/
theorem int_times_eq_times_tame {mode : IntMode} {ms : Methods} {x : String} {body : Expr} {ps ls : List String} {st : St}
    {blk : Option Blk} {n : Int}
    (hf : Methods.find? ms (blockName "int_times") = none)
    (ht : blockTarget? ms (blockName "int_times") = some "int_times")
    (hd : Methods.find? ms "int_times" = some IntTimes.«int_times»)
    (hps : ps.length ≤ 1) (hn : mode = .spinel → n ≤ int64Max) (hx : st.env.lookup x = .int n) (hb : tame body = true) :
    ∃ N, ∀ G, N ≤ G →
      eval mode ms G (.callBlock "int_times" [.var x] ps ls body) st blk =
        eval mode ms G (.sendBlock (.var x) "times" [] ps ls body) st blk :=
  int_times_eq_times hf ht hd hps hn ⟨1, fun G hG => by
      obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
      rw [eval_var_succ, hx]⟩
    (fun G => blockRunOk_of_tame hb G blk _)

/-- `tests/programs/int_times.rb` のメソッド表は `int_times_eq_times` のメソッド表の前提を満たす。 -/
theorem program_methods :
    Methods.find? [IntTimes.«int_times», IntTimes.«first_square_over»] (blockName "int_times") = none ∧
    blockTarget? [IntTimes.«int_times», IntTimes.«first_square_over»] (blockName "int_times") = some "int_times" ∧
    Methods.find? [IntTimes.«int_times», IntTimes.«first_square_over»] "int_times" = some IntTimes.«int_times» := by
  exact ⟨rfl, rfl, rfl⟩

end SpinelSem.Specs.IntTimes
