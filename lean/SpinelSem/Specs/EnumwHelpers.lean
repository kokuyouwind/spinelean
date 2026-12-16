import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumwHelpers
import SpinelSem.BlockRunLemmas
import SpinelSem.Specs.IntTimes
import SpinelSem.YieldLemmas
import SpinelSem.HeapLemmas
import SpinelSem.EnumLemmas

/-!
# tests/programs/enumw_helpers.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumwHelpers.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumwHelpers.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumwHelpers.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumwHelpers

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumw_helpers.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumwHelpers.program =
      { stdout := "[6, 2, 8, 2, 10]\n[3, 4, 5]\n[1, 1]\n[30, 10, 10, 50]\n[4, 2, 5, 2, 6]\n14\nnil\n86\n1: 3\n2: 1\n3: 4\n4: 1\n5: 5\n31415\n400\n[4, 2, 5, 2, 6]\n1\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Spinel の Enumerator を1つずつ回す helper（`builtins/enumerator.rb`）

Spinel は、`break` するブロックを Enumerator に渡す `enum.m(args) { ... }` を `__enumw_m(enum, args) { ... }` に書き換えて
コンパイルする。helper は `recv.each { |x| ... yield ... }` で回すふつうのトップレベルのメソッドなので、
受け手が配列のとき、書き換える前の組み込みのメソッドと同じ結果になることを示す（ロードマップの実証「Enumerator の helper」）。

- `each_entry_call`（値の段階）・`each_entry_eq_each`（式の段階）・`each_entry_eq_each_tame`:
  **どんなブロックでも** `__enumw_each_entry(xs) { |ps| body }` は組み込みの `xs.each { |ps| body }` と同じ結果
  （値・出力・ヒープ・`break`・`next`・ブロックの中の `return`・例外を含む。ブロックの引数の数は問わない。ブロックが配列を書き換えてもよい）。
  helper は配列を1つも作らないので、状態までちょうど一致する。式の段階の主張は「helper の呼び出しが fuel 切れでない結果になる
  十分大きな fuel で」の形（helper の中の `each` は呼び出しの式より 2 少ない fuel で回るため、fuel 切れの境目だけが違う）
- `map_call`・`select_call`・`reject_call`: 状態を変えず関数 `g` のようにふるまうブロックなら、`__enumw_map` は値 `ys.map g`、
  `__enumw_select`・`__enumw_reject` はブロックの値が真・偽の要素の新しい配列をヒープの末尾に置いて返す
- `map_eq_builtin`・`select_eq_builtin`・`reject_eq_builtin`: そのとき組み込みの `map`・`select`・`reject` と結果がちょうど一致する
  （helper は空の配列を先に作って足していき、組み込みは最後に作るが、ブロックがヒープを伸ばさなければ番地も中身も同じ）

`Plain`・`Unw` は `Specs/IntTimes.lean`（`int_times` と組み込みの `times` が同じ結果になる証明）のものを使う。
-/

open SpinelSem.BlockRun
open SpinelSem.Specs.IntTimes (Plain Unw Unw.ne_brk Unw.ne_next retToO_plain)

/-- `__enumw_each_entry(recv)` の本体の中の変数（ブロックの印と、配列の番地 `b` の `recv`）。 -/
def hEnv (b : Nat) : Env := [(blockMarker, .bool true), ("recv", .ref "Array" b)]

/-- 組み込みの `each` のブロックが状態 `bs` で動くときの、helper の中の対応する状態（呼び出し元の変数を `frames` に積む）。 -/
def lift (b : Nat) (bs : St) : St := { bs with env := hEnv b, frames := bs.env :: bs.frames }

theorem yieldArgs_one (ps : List String) (x : Value) (h : Heap)
    (hc : ps.length ≤ 1 ∧ [x].length ≤ 1 ∨ ps.length = 2 ∧ [x].length = 2) : yieldArgs ps [x] h = [x] := by
  have hp : ¬ 2 ≤ ps.length := by simp at hc; omega
  unfold yieldArgs; split <;> simp_all <;> intro h <;> omega

theorem blockO_one (ps ls : List String) (run : St → Outcome Value) (x : Value) (bs : St) :
    blockO ps ls run [x] bs =
      excO (fun st' => { st' with env := restoreVars bs.env ls st'.env })
        (handleO (run { bs with env := bindParams bs.env ps (yieldArgs ps [x] bs.heap) })
          (fun v st' => (.ok v, { st' with env := restoreVars bs.env ls st'.env }))
          (fun v st' => (.error (.brk v), { st' with env := restoreVars bs.env ls st'.env }))) := by
  unfold blockO
  split
  · rename_i hc; rw [yieldArgs_one ps x bs.heap hc]
  · rfl

theorem restore_x (b : Nat) (x : Value) : restoreVars (hEnv b) ["x"] ((hEnv b).set "x" x) = hEnv b := by
  simp [restoreVars, hEnv, Env.set, List.lookup, blockMarker]

/-- 1回分の対応: helper の中のブロック（`|x| yield x`）と、組み込みの `each` に渡したブロックの結果。 -/
def StepRel (F : List Env) (b : Nat) (ry bx : Outcome Value) : Prop :=
  (∃ v s, bx = (.ok v, s) ∧ ry = (.ok v, lift b s) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.brk v), s) ∧ ry = (.error (.brkOut F.length v), lift b s) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.ret v), s) ∧ ry = (.error (.retOut F.length v), lift b s)) ∨
  (∃ e s, bx = (.error e, s) ∧ ry = (.error e, s) ∧ Plain e) ∨
  (∃ e s, bx = (.error e, s) ∧ ry = (.error e, lift b s) ∧ Unw F e)

section Loop
variable {mode : IntMode} {ms : Methods}

/-- helper の中のブロック `{ |x| yield x }`（fuel `G`）。 -/
abbrev innerBlk (G : Nat) (ps ls : List String) (run : St → Outcome Value) : Blk :=
  blockO ["x"] ["x"] (fun s => eval mode ms G (.yield [.var "x"]) s (some (yieldBlkO ps ls run)))

theorem step {F : List Env} {run : St → Outcome Value} (hrun : BlockRunOk F run) {ps ls : List String}
    (b G : Nat) (x : Value) (bs : St) (hF : bs.frames = F) :
    StepRel F b (innerBlk (mode := mode) (ms := ms) (G + 3) ps ls run [x] (lift b bs)) (blockO ps ls run [x] bs) := by
  obtain ⟨hok, hnx, hbk, hbo, hro, -⟩ :=
    hrun { bs with env := bindParams bs.env ps (yieldArgs ps [x] bs.heap) } hF
  subst hF
  rw [blockO_one]
  simp only [innerBlk, blockO, show (["x"] : List String).length ≤ 1 ∧ [x].length ≤ 1 ∨
      (["x"] : List String).length = 2 ∧ [x].length = 2 from .inl ⟨by simp, by simp⟩, ite_true]
  rw [eval_yield]
  simp only [evalArgs_cons, eval_var_succ, evalArgs_nil_succ, bindO_ok, lift, bindParams, List.headD]
  have hx : ((hEnv b).set "x" x).lookup "x" = x := by simp [Env.lookup, Env.set]
  have hm : List.lookup blockMarker ((hEnv b).set "x" x) = some (.bool true) := by
    simp [Env.set, hEnv, List.lookup, blockMarker]
  simp only [hx, yieldO, hm, yieldBlkO]
  generalize hr : run { bs with env := bindParams bs.env ps (yieldArgs ps [x] bs.heap) } = r at hok hnx hbk hbo hro
  have hu : ∀ e s, Unw bs.frames e → r = (.error e, s) → StepRel bs.frames b
      (excO (fun st' => { st' with env := restoreVars (hEnv b) ["x"] st'.env })
        (handleO (excO (fun s => { s with env := (hEnv b).set "x" x, frames := restoreVars bs.env ls s.env :: s.frames })
          (handleO (retToO (Error.retOut bs.frames.length) r)
            (fun v s => (.ok v, { s with env := (hEnv b).set "x" x, frames := restoreVars bs.env ls s.env :: s.frames }))
            fun v s => (.error (.brkOut bs.frames.length v), s)))
          (fun v st' => (.ok v, { st' with env := restoreVars (hEnv b) ["x"] st'.env }))
          fun v st' => (.error (.brk v), { st' with env := restoreVars (hEnv b) ["x"] st'.env })))
      (excO (fun st' => { st' with env := restoreVars bs.env ls st'.env })
        (handleO r (fun v st' => (.ok v, { st' with env := restoreVars bs.env ls st'.env }))
          fun v st' => (.error (.brk v), { st' with env := restoreVars bs.env ls st'.env }))) := by
    intro e s hu hr; subst hr
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, { s with env := restoreVars bs.env ls s.env }, ?_, ?_, hu⟩)))
    · rw [handleO_plain hu.ne_next hu.ne_brk, excO_error, excFix_eq_ite, ite_eq_left_of_eq_true _ _ (by simp [hu.1])]
    · rw [retToO_plain hu.2.1, handleO_plain hu.ne_next hu.ne_brk, excO_error, excFix_eq_ite, ite_eq_left_of_eq_true _ _ (by simp [hu.1]),
        handleO_plain hu.ne_next hu.ne_brk, excO_error, excFix_eq_ite, ite_eq_left_of_eq_true _ _ (by simp [hu.1])]
      simp [lift, restore_x]
  rcases r with ⟨e | v, s⟩
  · cases e with
    | next v =>
      refine Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hnx v s rfl⟩
      simp [lift, restore_x]
    | brk v =>
      refine Or.inr (Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hbk v s rfl⟩)
      simp [lift, restore_x, excFix_eq_ite, Error.unwinds]
    | ret v =>
      refine Or.inr (Or.inr (Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, ?_, ?_⟩))
      · rfl
      · simp only [retToO_ret]
        rw [handleO_plain (by simp) (by simp), excO_error, handleO_plain (by simp) (by simp), excO_error]
        simp [lift, restore_x, excFix_eq_ite, Error.unwinds]
    | brkOut d v =>
      have := hbo d v s rfl
      exact hu _ s ⟨rfl, by simp, fun w h => by cases h; exact this rfl, by simp⟩ rfl
    | retOut d v =>
      have := hro d v s rfl
      exact hu _ s ⟨rfl, by simp, by simp, fun w h => by cases h; exact this rfl⟩ rfl
    | exc c m r => exact hu _ s ⟨rfl, by simp, by simp, by simp⟩ rfl
    | brkProc a v => exact hu _ s ⟨rfl, by simp, by simp, by simp⟩ rfl
    | retProc a v => exact hu _ s ⟨rfl, by simp, by simp, by simp⟩ rfl
    | retHome a v => exact hu _ s ⟨rfl, by simp, by simp, by simp⟩ rfl
    | _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, s, rfl, rfl, by simp [Plain, Error.unwinds]⟩)))
  · refine Or.inl ⟨v, { s with env := restoreVars bs.env ls s.env }, rfl, ?_, hok v s rfl⟩
    simp [lift, restore_x]

/-- 繰り返し全体の対応（`blockLoop` の結果）。最後の場合は、繰り返しの上限に達して fuel が尽きたとき。 -/
def LoopRel (F : List Env) (b : Nat) (rx bx : Outcome (List Value)) : Prop :=
  (∃ vs s, bx = (.ok vs, s) ∧ rx = (.ok vs, lift b s) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.brk v), s) ∧ rx = (.error (.brkOut F.length v), lift b s) ∧ s.frames = F) ∨
  (∃ v s, bx = (.error (.ret v), s) ∧ rx = (.error (.retOut F.length v), lift b s)) ∨
  (∃ e s, bx = (.error e, s) ∧ rx = (.error e, s) ∧ Plain e) ∨
  (∃ e s, bx = (.error e, s) ∧ rx = (.error e, lift b s) ∧ Unw F e) ∨
  (∃ s, bx = (.error .outOfFuel, s) ∧ rx = (.error .outOfFuel, lift b s))

theorem LoopRel.cons {F : List Env} {b : Nat} {rx bx : Outcome (List Value)} (h : LoopRel F b rx bx) (v : Value) :
    LoopRel F b (bindO rx (fun vs s => (.ok (v :: vs), s))) (bindO bx (fun vs s => (.ok (v :: vs), s))) := by
  rcases h with ⟨vs, s, rfl, rfl, hF⟩ | ⟨w, s, rfl, rfl, hF⟩ | ⟨w, s, rfl, rfl⟩ | ⟨e, s, rfl, rfl, hp⟩ |
    ⟨e, s, rfl, rfl, hu⟩ | ⟨s, rfl, rfl⟩
  · exact Or.inl ⟨v :: vs, s, rfl, rfl, hF⟩
  · exact Or.inr (Or.inl ⟨w, s, rfl, rfl, hF⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, s, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hu⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl, rfl⟩))))

theorem arrNext_lift (b a i : Nat) (bs : St) : arrNext a i (lift b bs) = arrNext a i bs := rfl

theorem loop {F : List Env} {run : St → Outcome Value} (hrun : BlockRunOk F run) {ps ls : List String} (b G : Nat) :
    ∀ (n i : Nat) (bs : St), bs.frames = F →
      LoopRel F b (blockLoop (innerBlk (mode := mode) (ms := ms) (G + 3) ps ls run) (arrNext b) i n (lift b bs))
        (blockLoop (blockO ps ls run) (arrNext b) i n bs) := by
  intro n
  induction n with
  | zero => intro i bs hF; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bs, rfl, rfl⟩))))
  | succ n ih =>
    intro i bs hF
    simp only [blockLoop, arrNext_lift]
    cases arrNext b i bs with
    | none => exact Or.inl ⟨[], bs, rfl, rfl, hF⟩
    | some x =>
      simp only
      rcases step (mode := mode) (ms := ms) hrun b G x bs hF with ⟨v, s, hb, hr, hsF⟩ | ⟨v, s, hb, hr, hsF⟩ |
        ⟨v, s, hb, hr⟩ | ⟨e, s, hb, hr, hp⟩ | ⟨e, s, hb, hr, hu⟩
      · rw [hb, hr, bindO_ok, bindO_ok]
        exact (ih (i + 1) s hsF).cons v
      · rw [hb, hr, bindO_error, bindO_error]
        exact Or.inr (Or.inl ⟨v, s, rfl, rfl, hsF⟩)
      · rw [hb, hr, bindO_error, bindO_error]
        exact Or.inr (Or.inr (Or.inl ⟨v, s, rfl, rfl⟩))
      · rw [hb, hr, bindO_error, bindO_error]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hp⟩)))
      · rw [hb, hr, bindO_error, bindO_error]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, rfl, rfl, hu⟩))))

/-- 同じ結果か、どちらも fuel が尽きたか。 -/
def SameOrFuel (o1 o2 : Outcome Value) : Prop := o1 = o2 ∨ (o1.1 = .error .outOfFuel ∧ o2.1 = .error .outOfFuel)

theorem each_entry_call {F : List Env} {run : St → Outcome Value} {ps ls : List String} {b : Nat} {st : St} {G : Nat}
    (hf : Methods.find? ms (blockName "__enumw_each_entry") = none)
    (ht : blockTarget? ms (blockName "__enumw_each_entry") = some "__enumw_each_entry")
    (hd : Methods.find? ms "__enumw_each_entry" = some EnumwHelpers.«__enumw_each_entry»)
    (hF : st.frames = F) (hrun : BlockRunOk F run) :
    SameOrFuel
      (callBlockO (invokeO mode ms (fun m s' => eval mode ms (G + 5) m.body s' (some (yieldBlkO ps ls run)))
        (blockName "__enumw_each_entry") [.ref "Array" b]) st)
      (blockSendO mode (blockO ps ls run) (G + 3) (.ref "Array" b) "each" [] st) := by
  have hL := loop (mode := mode) (ms := ms) hrun (ps := ps) (ls := ls) b G (G + 3) 0 st hF
  have hbody : ∀ s0 : St, s0 = { st with frames := st.env :: st.frames, env := hEnv b } →
      eval mode ms (G + 5) EnumwHelpers.«__enumw_each_entry».body s0 (some (yieldBlkO ps ls run)) =
      bindO (catchBrkO (blockLoop (innerBlk (mode := mode) (ms := ms) (G + 3) ps ls run) (arrNext b) 0 (G + 3) (lift b st))
          (fun _ st' => (.ok (.ref "Array" b), st')))
        (fun _ st1 => eval mode ms (G + 4) (.var "recv") st1 (some (yieldBlkO ps ls run))) := by
    intro s0 hs0
    subst hs0
    simp only [EnumwHelpers.«__enumw_each_entry»]
    rw [eval_seq, eval_sendBlock, eval_var_succ, bindO_ok, evalArgs_nil_succ, bindO_ok]
    have hl : (hEnv b).lookup "recv" = .ref "Array" b := by simp [hEnv, Env.lookup, List.lookup, blockMarker]
    simp only [hl, pairBlockName_ref (ps := ["x"]) (c := "Array") b "each" (by simp)]
    rfl
  have hrs : EnumwHelpers.«__enumw_each_entry».rest = none := rfl
  simp only [callBlockO, invokeO, hf, ht, invokeBlockO, hd, hrs]
  have hpar : EnumwHelpers.«__enumw_each_entry».params = ["recv"] := rfl
  have hpr : EnumwHelpers.«__enumw_each_entry».body.hasProcRet = false := rfl
  simp only [hpar, List.length_cons, List.length_nil, ite_true, List.zip_cons_cons, List.zip_nil_right, hpr,
    withHomeO_false]
  rw [hbody]
  case a => rfl
  subst hF
  simp only [blockSendO]
  rcases hL with ⟨vs, s, hb, hr, hsF⟩ | ⟨v, s, hb, hr, hsF⟩ | ⟨v, s, hb, hr⟩ | ⟨e, s, hb, hr, hp⟩ |
    ⟨e, s, hb, hr, hu⟩ | ⟨s, hb, hr⟩
  · left
    rw [hb, hr, catchBrkO_ok, catchBrkO_ok, bindO_ok, eval_var_succ]
    simp [lift, hEnv, Env.lookup, List.lookup, blockMarker, popFrameO]
  · left
    rw [hb, hr]
    simp [lift, popFrameO, catchBrkO]
  · left
    rw [hb, hr]
    simp [catchBrkO, catchRetO, popFrameSt, lift]
  · left
    rw [hb, hr]
    obtain ⟨h1, h2, h3⟩ := hp
    cases e <;> simp_all [catchBrkO, catchRetO, Error.unwinds]
  · left
    rw [hb, hr]
    obtain ⟨h1, h2, h3, h4⟩ := hu
    cases e <;> simp_all [catchBrkO, catchRetO, Error.unwinds, popFrameSt, lift]
  · right
    rw [hb, hr]
    simp [catchBrkO, catchRetO, excFix]

/-- 繰り返しの上限を増やしても、fuel が尽きなかった繰り返しの結果は変わらない。 -/
theorem blockLoop_mono {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} :
    ∀ (n i : Nat) (st : St) (m : Nat), n ≤ m → (blockLoop blk next i n st).1 ≠ .error .outOfFuel →
      blockLoop blk next i m st = blockLoop blk next i n st := by
  intro n
  induction n with
  | zero => intro i st m _ h; exact absurd rfl h
  | succ n ih =>
    intro i st m hm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [blockLoop] at h ⊢
    rcases hnx : next i st with _ | x
    · rfl
    · simp only [hnx] at h ⊢
      rcases hb : blk [x] st with ⟨e | v, s1⟩
      · rfl
      · rw [hb, bindO_ok] at h
        rw [bindO_ok, bindO_ok]
        have hi : (blockLoop blk next (i + 1) n s1).1 ≠ .error .outOfFuel := by
          intro h'
          rcases hl : blockLoop blk next (i + 1) n s1 with ⟨e | vs, s2⟩
          · rw [hl] at h h'; exact h h'
          · rw [hl] at h'; cases h'
        rw [ih (i + 1) s1 m (by omega) hi]

theorem blockSendO_each_mono {blk : List Value → St → Outcome Value} {b n m : Nat} {st : St} (hm : n ≤ m)
    (h : (blockSendO mode blk n (.ref "Array" b) "each" [] st).1 ≠ .error .outOfFuel) :
    blockSendO mode blk m (.ref "Array" b) "each" [] st = blockSendO mode blk n (.ref "Array" b) "each" [] st := by
  simp only [blockSendO] at h ⊢
  have hl : (blockLoop blk (arrNext b) 0 n st).1 ≠ .error .outOfFuel := by
    intro h'
    rcases hx : blockLoop blk (arrNext b) 0 n st with ⟨e | vs, s⟩
    · rw [hx] at h h'; simp at h'; subst h'; exact h rfl
    · rw [hx] at h'; cases h'
  rw [blockLoop_mono n 0 st m hm hl]

/-- **式の段階**: 受け手の式 `e` が配列に評価されるなら、`__enumw_each_entry(e) { |ps| body }` が fuel 切れでない結果になる
十分大きなすべての fuel で、その結果は組み込みの `e.each { |ps| body }` と同じ（値・出力・ヒープ・`break`・`next`・`return`・
例外を含む。ブロックの引数の数は問わない）。 -/
theorem each_entry_eq_each {e body : Expr} {ps ls : List String} {st st1 : St} {blk : Option Blk} {b : Nat}
    (hf : Methods.find? ms (blockName "__enumw_each_entry") = none)
    (ht : blockTarget? ms (blockName "__enumw_each_entry") = some "__enumw_each_entry")
    (hd : Methods.find? ms "__enumw_each_entry" = some EnumwHelpers.«__enumw_each_entry»)
    (he : ∃ N, ∀ G, N ≤ G → eval mode ms G e st blk = (.ok (.ref "Array" b), st1))
    (hrun : ∀ G, BlockRunOk st1.frames (fun s => eval mode ms G body s blk)) :
    ∃ N, ∀ G, N ≤ G → (eval mode ms G (.callBlock "__enumw_each_entry" [e] ps ls body) st blk).1 ≠ .error .outOfFuel →
      eval mode ms G (.callBlock "__enumw_each_entry" [e] ps ls body) st blk =
        eval mode ms G (.sendBlock e "each" [] ps ls body) st blk := by
  obtain ⟨N, hN⟩ := he
  refine ⟨N + 6, fun G hG hne => ?_⟩
  obtain ⟨G, rfl⟩ : ∃ G', G = G' + 6 := ⟨G - 6, by omega⟩
  have hA : evalArgs mode ms (G + 5) [e] st blk = (.ok [.ref "Array" b], st1) := by
    rw [evalArgs_cons, hN (G + 4) (by omega), bindO_ok, evalArgs_nil_succ, bindO_ok]
  have hB : eval mode ms (G + 6) (.sendBlock e "each" [] ps ls body) st blk =
      blockSendO mode (blockO ps ls (fun s => eval mode ms (G + 5) body s blk)) (G + 5) (.ref "Array" b) "each" [] st1 := by
    rw [eval_sendBlock, hN (G + 5) (by omega), bindO_ok, evalArgs_nil_succ, bindO_ok,
      pairBlockName_ref (ps := ps) (c := "Array") b "each" (by simp)]
    rfl
  rw [eval_callBlock, hA, bindO_ok] at hne ⊢
  rw [hB]
  rcases each_entry_call (mode := mode) (ms := ms) (G := G) (ps := ps) (ls := ls) (b := b) hf ht hd rfl (hrun (G + 5))
    with h | ⟨h1, -⟩
  · rw [h] at hne ⊢
    exact (blockSendO_each_mono (by omega) hne).symm
  · exact absurd h1 hne

/-- **`each_entry_eq_each` の、受け手が変数でブロックの本体が `tame` の範囲の形**: 前提はメソッド表と、変数が配列を指すことだけ。 -/
theorem each_entry_eq_each_tame {x : String} {body : Expr} {ps ls : List String} {st : St} {blk : Option Blk} {b : Nat}
    (hf : Methods.find? ms (blockName "__enumw_each_entry") = none)
    (ht : blockTarget? ms (blockName "__enumw_each_entry") = some "__enumw_each_entry")
    (hd : Methods.find? ms "__enumw_each_entry" = some EnumwHelpers.«__enumw_each_entry»)
    (hx : st.env.lookup x = .ref "Array" b) (hb : tame body = true) :
    ∃ N, ∀ G, N ≤ G → (eval mode ms G (.callBlock "__enumw_each_entry" [.var x] ps ls body) st blk).1 ≠ .error .outOfFuel →
      eval mode ms G (.callBlock "__enumw_each_entry" [.var x] ps ls body) st blk =
        eval mode ms G (.sendBlock (.var x) "each" [] ps ls body) st blk :=
  each_entry_eq_each hf ht hd ⟨1, fun G hG => by
      obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
      rw [eval_var_succ, hx]⟩
    (fun G => blockRunOk_of_tame hb G blk _)

end Loop

/-! ## 状態を変えないブロックでの `__enumw_map` -/

theorem map_take_succ (g : Value → Value) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).map g = (ys.take i).map g ++ [g ys[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append]; rfl

theorem map_call (ms : Methods) (hn : ms.find? (blockName "__enumw_map") = none)
    (ht : blockTarget? ms (blockName "__enumw_map") = some "__enumw_map")
    (hf : ms.find? "__enumw_map" = some EnumwHelpers.«__enumw_map») (b k : Nat) (ys : List Value) (g : Value → Value)
    (c : Ctx) (y : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s)) :
    table ms (k + 1) (blockName "__enumw_map") [.ref "Array" b] { c with blk := some y } st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ys.map g)] }) := by
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hcf] at hfuel
  clear hc'
  have hbl := arrGet_lt ha
  let H := st.heap.length
  let S : Nat → St := fun i =>
    { env := [("acc", .ref "Array" H), (blockMarker, .bool true), ("recv", .ref "Array" b)], out := st.out,
      heap := st.heap ++ [.arr ((ys.take i).map g)], frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["x"] ["x"] (do dispatch (table ms k) (← var "acc") "<<" [← yieldM [← var "x"]])).run ws c' s
  have hstep : ∀ i (hi : i < ys.length) (s : St), s = S i → ∃ v s',
      blk [ys[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    have hm : List.lookup blockMarker (((S i).env).set "x" ys[i]) = some (.bool true) := by
      simp [S, Env.set, List.lookup, blockMarker]
    refine ⟨.ref "Array" H, S (i + 1), ?_, rfl⟩
    simp only [blk, blockM, Block.run, blockO]
    simp only [bindParams, List.headD, RubyM.bind_run, var_run]
    have hacc : ((S i).env.set "x" ys[i]).lookup "acc" = .ref "Array" H := by
      simp [S, Env.set, Env.lookup, List.lookup]
    simp only [show (["x"] : List String).length ≤ 1 ∧ [ys[i]].length ≤ 1 ∨
      (["x"] : List String).length = 2 ∧ [ys[i]].length = 2 from .inl ⟨by simp, by simp⟩, ite_true, bindO_ok, hacc,
      Env.lookup_set_self]
    rw [yieldM_run hcb hm, hy ys[i] (List.getElem_mem hi) { (S i) with env := (S i).env.set "x" ys[i] } rfl, bindO_ok, dispatch_array]
    have hH : arrGet (S i).heap H = some ((ys.take i).map g) := by simp [S, H, arrGet]
    have hH' : arrGet ({ (S i) with env := (S i).env.set "x" ys[i] } : St).heap H = some ((ys.take i).map g) := hH
    simp only [arraySendO, hH']
    simp [S, H, St.setHeap, restoreVars, Env.set, List.lookup, blockMarker]
    rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do dispatch (table ms k) (← var "acc") "<<" [← yieldM [← var "x"]])) c' (S 0) =
      (.ok (.ref "Array" b), S ys.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ys) (bound := c'.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; simp only [S]; rw [arrGet_append hbl]; exact ha) hstep hfuel rfl
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) EnumwHelpers.«__enumw_map».body c'
      { st with env := (blockMarker, .bool true) :: EnumwHelpers.«__enumw_map».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S ys.length) := by
    rw [EnumwHelpers.Code.«__enumw_map_eq»]
    have hp : EnumwHelpers.«__enumw_map».params = ["recv"] := rfl
    simp only [EnumwHelpers.Code.«__enumw_map», hp, RubyM.bind_run, arrLit, allocO, bindO_ok, assign_run]
    have hs0 : ({ env := Env.set ((blockMarker, Value.bool true) :: ["recv"].zip [Value.ref "Array" b]) "acc" (.ref "Array" st.heap.length), out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } : St) = S 0 := by
      simp [S, Env.set, H, blockMarker]
    have hv : var "recv" c' (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup, List.lookup, blockMarker]
    rw [hs0, hv, bindO_ok, hE, bindO_ok]
    simp [var_run, S, Env.lookup, List.lookup]
  rw [table_block_call hn ht hf rfl hbody]
  simp [S, H, List.take_length]

/-- 組み込みの `Array#map`（状態を変えないブロック）: 値の配列をヒープの末尾に置いて返す。 -/
theorem map_arr_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    {g : Value → Value} {st : St} {n : Nat} (ha : arrGet st.heap b = some ys)
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (hn : ys.length < n) :
    blockSendO mode blk n (.ref "Array" b) "map" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ys.map g)] }) := by
  have h := blockLoop_arr_pure ha hb n 0 (by omega)
  simp only [List.drop_zero] at h
  simp [blockSendO, h, allocO]

/-! ## 状態を変えないブロックでの `__enumw_select`・`__enumw_reject` -/

theorem filter_take_succ (p : Value → Bool) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).filter p = (ys.take i).filter p ++ (if p ys[i] then [ys[i]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : p ys[i] <;> simp [h]

theorem select_call (ms : Methods) (hn : ms.find? (blockName "__enumw_select") = none)
    (ht : blockTarget? ms (blockName "__enumw_select") = some "__enumw_select")
    (hf : ms.find? "__enumw_select" = some EnumwHelpers.«__enumw_select») (b k : Nat) (ys : List Value)
    (g : Value → Value) (c : Ctx) (y : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s)) :
    table ms (k + 1) (blockName "__enumw_select") [.ref "Array" b] { c with blk := some y } st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (ys.filter (fun x => (g x).truthy))] }) := by
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hcf] at hfuel
  clear hc'
  have hbl := arrGet_lt ha
  let H := st.heap.length
  let p : Value → Bool := fun x => (g x).truthy
  let S : Nat → St := fun i =>
    { env := [("acc", .ref "Array" H), (blockMarker, .bool true), ("recv", .ref "Array" b)], out := st.out,
      heap := st.heap ++ [.arr ((ys.take i).filter p)], frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then dispatch (table ms k) (← var "acc") "<<" [← var "x"] else pure .nil)).run ws c' s
  have hstep : ∀ i (hi : i < ys.length) (s : St), s = S i → ∃ v s',
      blk [ys[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    have hm : List.lookup blockMarker (((S i).env).set "x" ys[i]) = some (.bool true) := by
      simp [S, Env.set, List.lookup, blockMarker]
    have hacc : ((S i).env.set "x" ys[i]).lookup "acc" = .ref "Array" H := by
      simp [S, Env.set, Env.lookup, List.lookup]
    simp only [blk, blockM, Block.run, blockO]
    simp only [bindParams, List.headD, RubyM.bind_run, var_run]
    simp only [show (["x"] : List String).length ≤ 1 ∧ [ys[i]].length ≤ 1 ∨
      (["x"] : List String).length = 2 ∧ [ys[i]].length = 2 from .inl ⟨by simp, by simp⟩, ite_true, bindO_ok,
      Env.lookup_set_self]
    rw [yieldM_run hcb hm, hy ys[i] (List.getElem_mem hi) { (S i) with env := (S i).env.set "x" ys[i] } rfl, bindO_ok]
    by_cases hp : (g ys[i]).truthy = true
    · refine ⟨.ref "Array" H, S (i + 1), ?_, rfl⟩
      simp only [hp, ite_true, RubyM.bind_run, var_run, hacc, bindO_ok, Env.lookup_set_self, dispatch_array]
      have hH' : arrGet ({ (S i) with env := (S i).env.set "x" ys[i] } : St).heap H = some ((ys.take i).filter p) := by
        simp [S, H, arrGet]
      simp only [arraySendO, hH']
      simp [S, H, St.setHeap, restoreVars, Env.set, List.lookup, blockMarker, filter_take_succ p ys hi, p, hp]
    · refine ⟨.nil, S (i + 1), ?_, rfl⟩
      simp only [hp, Bool.false_eq_true, ite_false]
      simp [S, H, restoreVars, Env.set, List.lookup, blockMarker, filter_take_succ p ys hi, p, hp]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do
        if (← yieldM [← var "x"]).truthy then dispatch (table ms k) (← var "acc") "<<" [← var "x"] else pure .nil)) c' (S 0) =
      (.ok (.ref "Array" b), S ys.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ys) (bound := c'.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; simp only [S]; rw [arrGet_append hbl]; exact ha) hstep hfuel rfl
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) EnumwHelpers.«__enumw_select».body c'
      { st with env := (blockMarker, .bool true) :: EnumwHelpers.«__enumw_select».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S ys.length) := by
    rw [EnumwHelpers.Code.«__enumw_select_eq»]
    have hp : EnumwHelpers.«__enumw_select».params = ["recv"] := rfl
    simp only [EnumwHelpers.Code.«__enumw_select», hp, RubyM.bind_run, arrLit, allocO, bindO_ok, assign_run]
    have hs0 : ({ env := Env.set ((blockMarker, Value.bool true) :: ["recv"].zip [Value.ref "Array" b]) "acc" (.ref "Array" st.heap.length), out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } : St) = S 0 := by
      simp [S, Env.set, H, blockMarker]
    have hv : var "recv" c' (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup, List.lookup, blockMarker]
    rw [hs0, hv, bindO_ok, hE, bindO_ok]
    simp [var_run, S, Env.lookup, List.lookup]
  rw [table_block_call hn ht hf rfl hbody]
  simp [S, H, List.take_length, p]

theorem reject_call (ms : Methods) (hn : ms.find? (blockName "__enumw_reject") = none)
    (ht : blockTarget? ms (blockName "__enumw_reject") = some "__enumw_reject")
    (hf : ms.find? "__enumw_reject" = some EnumwHelpers.«__enumw_reject») (b k : Nat) (ys : List Value)
    (g : Value → Value) (c : Ctx) (y : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s)) :
    table ms (k + 1) (blockName "__enumw_reject") [.ref "Array" b] { c with blk := some y } st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (ys.filter (fun x => !(g x).truthy))] }) := by
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hcf] at hfuel
  clear hc'
  have hbl := arrGet_lt ha
  let H := st.heap.length
  let p : Value → Bool := fun x => !(g x).truthy
  let S : Nat → St := fun i =>
    { env := [("acc", .ref "Array" H), (blockMarker, .bool true), ("recv", .ref "Array" b)], out := st.out,
      heap := st.heap ++ [.arr ((ys.take i).filter p)], frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then pure .nil else dispatch (table ms k) (← var "acc") "<<" [← var "x"])).run ws c' s
  have hstep : ∀ i (hi : i < ys.length) (s : St), s = S i → ∃ v s',
      blk [ys[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    have hm : List.lookup blockMarker (((S i).env).set "x" ys[i]) = some (.bool true) := by
      simp [S, Env.set, List.lookup, blockMarker]
    have hacc : ((S i).env.set "x" ys[i]).lookup "acc" = .ref "Array" H := by
      simp [S, Env.set, Env.lookup, List.lookup]
    simp only [blk, blockM, Block.run, blockO]
    simp only [bindParams, List.headD, RubyM.bind_run, var_run]
    simp only [show (["x"] : List String).length ≤ 1 ∧ [ys[i]].length ≤ 1 ∨
      (["x"] : List String).length = 2 ∧ [ys[i]].length = 2 from .inl ⟨by simp, by simp⟩, ite_true, bindO_ok,
      Env.lookup_set_self]
    rw [yieldM_run hcb hm, hy ys[i] (List.getElem_mem hi) { (S i) with env := (S i).env.set "x" ys[i] } rfl, bindO_ok]
    by_cases hp : (g ys[i]).truthy = false
    · refine ⟨.ref "Array" H, S (i + 1), ?_, rfl⟩
      simp only [hp, Bool.false_eq_true, ite_false, RubyM.bind_run, var_run, hacc, bindO_ok, Env.lookup_set_self, dispatch_array]
      have hH' : arrGet ({ (S i) with env := (S i).env.set "x" ys[i] } : St).heap H = some ((ys.take i).filter p) := by
        simp [S, H, arrGet]
      simp only [arraySendO, hH']
      simp [S, H, St.setHeap, restoreVars, Env.set, List.lookup, blockMarker, filter_take_succ p ys hi, p, hp]
    · refine ⟨.nil, S (i + 1), ?_, rfl⟩
      simp only [Bool.not_eq_false] at hp
      simp only [hp, ite_true]
      simp [S, H, restoreVars, Env.set, List.lookup, blockMarker, filter_take_succ p ys hi, p, hp]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do
        if (← yieldM [← var "x"]).truthy then pure .nil else dispatch (table ms k) (← var "acc") "<<" [← var "x"])) c' (S 0) =
      (.ok (.ref "Array" b), S ys.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ys) (bound := c'.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; simp only [S]; rw [arrGet_append hbl]; exact ha) hstep hfuel rfl
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) EnumwHelpers.«__enumw_reject».body c'
      { st with env := (blockMarker, .bool true) :: EnumwHelpers.«__enumw_reject».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S ys.length) := by
    rw [EnumwHelpers.Code.«__enumw_reject_eq»]
    have hp : EnumwHelpers.«__enumw_reject».params = ["recv"] := rfl
    simp only [EnumwHelpers.Code.«__enumw_reject», hp, RubyM.bind_run, arrLit, allocO, bindO_ok, assign_run]
    have hs0 : ({ env := Env.set ((blockMarker, Value.bool true) :: ["recv"].zip [Value.ref "Array" b]) "acc" (.ref "Array" st.heap.length), out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } : St) = S 0 := by
      simp [S, Env.set, H, blockMarker]
    have hv : var "recv" c' (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup, List.lookup, blockMarker]
    rw [hs0, hv, bindO_ok, hE, bindO_ok]
    simp [var_run, S, Env.lookup, List.lookup]
  rw [table_block_call hn ht hf rfl hbody]
  simp [S, H, List.take_length, p]

/-! ## 組み込みのメソッドと同じ結果 -/

/-- **`__enumw_map` と組み込みの `Array#map`**: 同じ関数 `g` のようにふるまうブロックなら、どちらも値 `ys.map g` の新しい配列を
ヒープの末尾に置いて返し、ほかの状態は変えない（結果がちょうど一致する）。 -/
theorem map_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enumw_map") = none)
    (ht : blockTarget? ms (blockName "__enumw_map") = some "__enumw_map")
    (hf : ms.find? "__enumw_map" = some EnumwHelpers.«__enumw_map») (b k n : Nat) (ys : List Value) (g : Value → Value)
    (c : Ctx) (y blk : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel) (hn' : ys.length < n)
    (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s))
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) :
    table ms (k + 1) (blockName "__enumw_map") [.ref "Array" b] { c with blk := some y } st =
      blockSendO c.mode blk n (.ref "Array" b) "map" [] st := by
  rw [map_call ms hn ht hf b k ys g c y st ha hfuel hy, map_arr_pure ha hb hn']

/-- **`__enumw_select` と組み込みの `Array#select`**（`map_eq_builtin` と同じ形）。 -/
theorem select_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enumw_select") = none)
    (ht : blockTarget? ms (blockName "__enumw_select") = some "__enumw_select")
    (hf : ms.find? "__enumw_select" = some EnumwHelpers.«__enumw_select») (b k n : Nat) (ys : List Value)
    (g : Value → Value) (c : Ctx) (y blk : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hn' : ys.length < n) (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s))
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) :
    table ms (k + 1) (blockName "__enumw_select") [.ref "Array" b] { c with blk := some y } st =
      blockSendO c.mode blk n (.ref "Array" b) "select" [] st := by
  rw [select_call ms hn ht hf b k ys g c y st ha hfuel hy, select_arr_pure ha hb hn']

/-- **`__enumw_reject` と組み込みの `Array#reject`**（`map_eq_builtin` と同じ形）。 -/
theorem reject_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enumw_reject") = none)
    (ht : blockTarget? ms (blockName "__enumw_reject") = some "__enumw_reject")
    (hf : ms.find? "__enumw_reject" = some EnumwHelpers.«__enumw_reject») (b k n : Nat) (ys : List Value)
    (g : Value → Value) (c : Ctx) (y blk : Blk) (st : St) (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hn' : ys.length < n) (hy : ∀ x ∈ ys, ∀ s : St, s.frames = st.frames → y [x] s = (.ok (g x), s))
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) :
    table ms (k + 1) (blockName "__enumw_reject") [.ref "Array" b] { c with blk := some y } st =
      blockSendO c.mode blk n (.ref "Array" b) "reject" [] st := by
  rw [reject_call ms hn ht hf b k ys g c y st ha hfuel hy, reject_arr_pure ha hb hn']

/-- `tests/programs/enumw_helpers.rb` で定義するメソッドの表（トップレベルの `def` を書いた順に並べたもの）。 -/
def helperMs : Methods :=
  [EnumwHelpers.«__enumw_map», EnumwHelpers.«__enumw_select», EnumwHelpers.«__enumw_reject»,
    EnumwHelpers.«__enumw_filter_map», EnumwHelpers.«__enumw_each_with_object», EnumwHelpers.«__enumw_inject0»,
    EnumwHelpers.«__enumw_inject1», EnumwHelpers.«__enumw_with_index», EnumwHelpers.«__enumw_each_entry»]

/-- この表は、上の定理のメソッド表の前提を満たす。 -/
theorem helperMs_ok :
    (helperMs.find? (blockName "__enumw_each_entry") = none ∧
      blockTarget? helperMs (blockName "__enumw_each_entry") = some "__enumw_each_entry" ∧
      helperMs.find? "__enumw_each_entry" = some EnumwHelpers.«__enumw_each_entry») ∧
    (helperMs.find? (blockName "__enumw_map") = none ∧
      blockTarget? helperMs (blockName "__enumw_map") = some "__enumw_map" ∧
      helperMs.find? "__enumw_map" = some EnumwHelpers.«__enumw_map») ∧
    (helperMs.find? (blockName "__enumw_select") = none ∧
      blockTarget? helperMs (blockName "__enumw_select") = some "__enumw_select" ∧
      helperMs.find? "__enumw_select" = some EnumwHelpers.«__enumw_select») ∧
    (helperMs.find? (blockName "__enumw_reject") = none ∧
      blockTarget? helperMs (blockName "__enumw_reject") = some "__enumw_reject" ∧
      helperMs.find? "__enumw_reject" = some EnumwHelpers.«__enumw_reject») :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end SpinelSem.Specs.EnumwHelpers
