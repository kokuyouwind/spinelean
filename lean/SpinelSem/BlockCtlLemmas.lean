import SpinelSem.YieldLemmas

/-!
# block_given?・next・break の仕様の証明の補題

- `break v` を含むブロックを `yield` で呼ぶと、`yieldBlkO` が `brkOut d v`（`d` はブロックの中の `frames` の長さ）にして返す
  （`yieldBlkO_brk`）。ブロックを渡した呼び出し（`callBlockO`）は、`d` が自分の直前の `frames` の長さなら値 v で戻る（`callBlockO_brkOut`）
- `next v` は、ブロックの本体を値 v で終える（`yieldBlkO_next`）
- while の不変条件の補題を、本体が例外（や `brkOut`）で止まる場合に広げた（`whileLoop_of_inv'`）
- ブロックを渡した呼び出しが例外で止まると、呼び出しも同じ例外で止まる（`table_block_call_error`）

docs/decisions/2026-11-30-block-control.md
-/

namespace SpinelSem

/-- `next` と `break` 以外の失敗は、`handleO` をそのまま通り抜ける。 -/
theorem handleO_error_other {e : Error} (hn : ∀ v, e ≠ .next v) (hb : ∀ v, e ≠ .brk v) (s : St)
    (k kb : Value → St → Outcome Value) : handleO (.error e, s) k kb = (.error e, s) := by
  cases e with
  | next v => exact absurd rfl (hn v)
  | brk v => exact absurd rfl (hb v)
  | _ => rfl

theorem blockGivenM_run (c : Ctx) (st : St) :
    blockGivenM c st = (.ok (.bool (List.lookup blockMarker st.env).isSome), st) := rfl

theorem nextM_run (v : Value) (c : Ctx) (st : St) : nextM v c st = (.error (.next v), st) := rfl

theorem breakM_run (v : Value) (c : Ctx) (st : St) : breakM v c st = (.error (.brk v), st) := rfl

/-- トップレベルのメソッドへのブロックつきの呼び出しは、呼び出し元の変数を積んで、メソッドを `blockName` の名前で呼ぶ。 -/
theorem callBlockM_run (call : Callee) (f : String) (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    callBlockM call f vs blk c st =
      callBlockO (call (blockName f) vs { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := rfl

/-- ブロックの `break v` で戻る: メソッドが `brkOut d v`（`d` はこの呼び出しの直前の `frames` の長さ）で止まり、
`frames` の先頭が `E` なら、呼び出しは値 v を返し、ローカル変数は `E`（ブロックが書き換えた呼び出し元の変数）になる。 -/
theorem callBlockO_brkOut {inv : St → Outcome Value} {st s : St} {v : Value} {E : Env} {F : List Env}
    (h : inv { st with frames := st.env :: st.frames } = (.error (.brkOut st.frames.length v), s)) (hs : s.frames = E :: F) :
    callBlockO inv st = (.ok v, { s with env := E, frames := F }) := by
  simp [callBlockO, popFrameO, h, hs]

/-- `yield` で呼ばれたブロックの本体が `break v` で止まると、`brkOut`（ブロックの中の `frames` の長さ）にして返す。
ブロックの中だけの変数は戻し、呼び出し元の変数を `frames` に書き戻す。 -/
theorem yieldBlkO_brk {ps ls : List String} {run : St → Outcome Value} {ws : List Value} {st : St} {E : Env}
    {F : List Env} (h : st.frames = E :: F) {v : Value} {s : St}
    (hr : run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F } = (.error (.brk v), s)) :
    yieldBlkO ps ls run ws st =
      (.error (.brkOut F.length v), { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }) := by
  rw [yieldBlkO_cons h, hr, retToO_brk, handleO_brk]; rfl

/-- `yield` で呼ばれたブロックの本体が正常に終わるか `next v` で終わると、値 v を返す。 -/
theorem yieldBlkO_ok {ps ls : List String} {run : St → Outcome Value} {ws : List Value} {st : St} {E : Env}
    {F : List Env} (h : st.frames = E :: F) {v : Value} {s : St}
    (hr : run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F } = (.ok v, s) ∨
      run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F } = (.error (.next v), s)) :
    yieldBlkO ps ls run ws st =
      (.ok v, { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }) := by
  rcases hr with hr | hr <;> rw [yieldBlkO_cons h, hr] <;> rfl

/-- ブロックを渡してメソッド `g` を呼ぶ: 本体が例外（や `brkOut`）で止まると、呼び出しも同じもので止まる（状態もそのまま。
Ruby の例外で抜けたときにローカル変数を戻すのは、`callBlockO`）。
`return` でないこと（`he`。具体的な例外なら自動で示す）を前提に足した。 -/
theorem table_block_call_error {ms : Methods} {k : Nat} {g : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {e : Error} (hn : ms.find? (blockName g) = none) (ht : blockTarget? ms (blockName g) = some g)
    (hf : ms.find? g = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := (blockMarker, .bool true) :: m.params.zip vs } = (.error e, st2))
    (he : ∀ v, e ≠ .ret v := by intro _ h; cases h)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) (blockName g) vs c st = (.error e, st2) := by
  rw [table_succ]
  cases e <;> simp_all [invokeO, invokeBlockO, catchRetO]

/-- **while の不変条件**（本体が途中で止まる場合を含む形）: 不変条件 `P` のもとで、条件の計算が成功し、真なら本体が
成功して `P` を保ち `μ` が減るか、`next`・`break` 以外の失敗で止まって `Q` が成り立ち、偽なら `Q` が成り立つ。
このとき上限 `i` が `μ` より大きければ、while の結果は `Q` を満たす。 -/
theorem whileLoop_of_inv' {cond body : RubyM Value} {c : Ctx} (P : St → Prop) (Q : Outcome Value → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true → (∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ e s2, body c s1 = (.error e, s2) ∧ (∀ v, e ≠ .next v) ∧ (∀ v, e ≠ .brk v) ∧ Q (.error e, s2))) ∧
      (vc.truthy = false → Q (.ok .nil, s1))) :
    ∀ i s, P s → μ s < i → Q (whileLoop cond body c i s)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    obtain ⟨vc, s1, hc, ht, hf⟩ := hstep s hp
    rw [whileLoop_succ, hc, bindO_ok]
    cases hv : vc.truthy
    · simpa using hf hv
    · rcases ht hv with ⟨v, s2, hb, hp2, hμ2⟩ | ⟨e, s2, hb, hn, hbk, hq⟩
      · simp only [ite_true, hb, handleO_ok]
        exact whileLoop_of_inv' P Q μ hstep i s2 hp2 (by omega)
      · simp only [ite_true, hb, handleO_error_other hn hbk]
        exact hq

/-- `whileM` 版（上限は文脈の fuel）。 -/
theorem whileM_of_inv' {cond body : RubyM Value} {c : Ctx} (P : St → Prop) (Q : Outcome Value → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true → (∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ e s2, body c s1 = (.error e, s2) ∧ (∀ v, e ≠ .next v) ∧ (∀ v, e ≠ .brk v) ∧ Q (.error e, s2))) ∧
      (vc.truthy = false → Q (.ok .nil, s1)))
    {s : St} (hp : P s) (hμ : μ s < c.fuel) : Q (whileM cond body c s) :=
  whileLoop_of_inv' P Q μ hstep c.fuel s hp hμ

/-- 範囲に収まる数より小さい自然数も範囲に収まる。 -/
theorem fits_nat_le {m : IntMode} {n : Int} (h : Fits m n) {x : Nat} (hx : (x : Int) ≤ n) : Fits m x := by
  rcases h with h | ⟨_, h1⟩
  · exact .inl h
  · exact .inr ⟨by simp [int64Min], by omega⟩

theorem brkOut_ne_next (d : Nat) (w : Value) : ∀ v, Error.brkOut d w ≠ .next v := fun _ h => by cases h
theorem brkOut_ne_brk (d : Nat) (w : Value) : ∀ v, Error.brkOut d w ≠ .brk v := fun _ h => by cases h
theorem brkOut_ne_ret (d : Nat) (w : Value) : ∀ v, Error.brkOut d w ≠ .ret v := fun _ h => by cases h

end SpinelSem
