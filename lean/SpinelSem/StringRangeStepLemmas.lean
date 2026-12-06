import SpinelSem.StringRangeLemmas

/-!
# 段階119: String の Range の整数の幅の `step`

docs/decisions/2026-12-06-string-range-step.md。String の Range の `step(k) { ... }` は、CRuby の `range_step` の String の枝と同じく、
`rb_str_upto_each` の要素（`StrWalk`）を数え `c` で数え、0 になった要素だけをブロックに渡す（`strStepO`・`walkEveryLoop`）。

- `pickEvery k d ss`: 並び `ss` の先頭から `d` 個飛ばし、そこから `k` 個ごとに取った並び
- `pickEvery_length`・`getElem_pickEvery`: 個数は `(ss.length + k - 1 - d) / k`、`j` 番目は `ss[d + j * k]`
- `walkEveryLoop_inv`・`strStepO_inv`: `each` の並び `ss` から `k` 個ごとに取った並びの `j` 番目でブロックが不変条件を進めれば、
  `step(k)` は受け手を返して `I (pickEvery k 0 ss).length` で終わる
-/

namespace SpinelSem

/-- 並び `ss` の先頭から `d` 個飛ばし、そこから `k` 個ごとに取った並び（`step_i_iter` の数えが `d + 1` のときに渡す要素）。 -/
def pickEvery (k : Nat) : Nat → List String → List String
  | _, [] => []
  | 0, s :: ss => s :: pickEvery k (k - 1) ss
  | d + 1, _ :: ss => pickEvery k d ss

@[simp] theorem pickEvery_nil (k d : Nat) : pickEvery k d [] = [] := by cases d <;> rfl

/-- **取る個数**: `d < k` なら `(ss.length + k - 1 - d) / k`（`d = 0` なら `ss.length` を `k` で割って切り上げた数）。 -/
theorem pickEvery_length (k : Nat) (hk : 1 ≤ k) : ∀ (ss : List String) (d : Nat), d < k →
    (pickEvery k d ss).length = (ss.length + k - 1 - d) / k
  | [], d, hd => by
    simp only [pickEvery_nil, List.length_nil]
    rw [Nat.div_eq_of_lt (by omega)]
  | s :: ss, 0, _ => by
    simp only [pickEvery, List.length_cons]
    rw [pickEvery_length k hk ss (k - 1) (by omega), show ss.length + 1 + k - 1 - 0 = ss.length + k - 1 - (k - 1) + k by omega,
      Nat.add_div_right _ (by omega)]
  | s :: ss, d + 1, hd => by
    simp only [pickEvery, List.length_cons]
    rw [pickEvery_length k hk ss d (by omega), show ss.length + 1 + k - 1 - (d + 1) = ss.length + k - 1 - d by omega]

/-- 取る個数はもとの並びの長さを越えない。 -/
theorem pickEvery_length_le (k : Nat) : ∀ (ss : List String) (d : Nat), (pickEvery k d ss).length ≤ ss.length
  | [], d => by simp
  | s :: ss, 0 => by simpa [pickEvery] using pickEvery_length_le k ss (k - 1)
  | s :: ss, d + 1 => by simpa [pickEvery] using Nat.le_succ_of_le (pickEvery_length_le k ss d)

/-- **`j` 番目に取る要素**: `d < k` なら `ss[d + j * k]`。 -/
theorem getElem_pickEvery (k : Nat) (hk : 1 ≤ k) : ∀ (ss : List String) (d : Nat) (j : Nat) (hd : d < k)
    (hj : j < (pickEvery k d ss).length),
    ∃ h : d + j * k < ss.length, (pickEvery k d ss)[j] = ss[d + j * k]
  | [], d, j, _, hj => by simp at hj
  | s :: ss, 0, 0, _, _ => ⟨by simp, by simp [pickEvery]⟩
  | s :: ss, 0, j + 1, _, hj => by
    simp only [pickEvery, List.length_cons] at hj
    obtain ⟨h, he⟩ := getElem_pickEvery k hk ss (k - 1) j (by omega) (by omega)
    have hm : (j + 1) * k = j * k + k := Nat.succ_mul j k
    refine ⟨by simp; omega, ?_⟩
    simp only [pickEvery, List.getElem_cons_succ, he]
    simp [show 0 + (j + 1) * k = (k - 1 + j * k) + 1 by omega]
  | s :: ss, d + 1, j, hd, hj => by
    simp only [pickEvery] at hj
    obtain ⟨h, he⟩ := getElem_pickEvery k hk ss d j (by omega) hj
    refine ⟨by simp; omega, ?_⟩
    simp only [pickEvery, he]
    simp [show d + 1 + j * k = (d + j * k) + 1 by omega]

/-- **整数の幅の `step` の繰り返しの不変条件**: 状態 `w` が渡す文字列の並びを `ss` とする。数えが `d + 1` のとき、`ss` から
`pickEvery k d` で取った並びの `j` 番目でブロックが不変条件 `I (i + j)` を進めれば、繰り返しは成功して `I (i + 取った個数)` で終わる。 -/
theorem walkEveryLoop_inv {blk : List Value → St → Outcome Value} (k : Nat) (hk : 1 ≤ k) (I : Nat → St → Prop) :
    ∀ (n : Nat) (w : StrWalk) (ss : List String) (d i : Nat) (st : St), w.vals n = some ss →
      (∀ j (hj : j < (pickEvery k d ss).length) s, I (i + j) s →
        ∃ v s', blk [.str (pickEvery k d ss)[j]] s = (.ok v, s') ∧ I (i + j + 1) s') →
      I i st → ∃ vs s', walkEveryLoop blk k w ((d : Int) + 1) n st = (.ok vs, s') ∧ I (i + (pickEvery k d ss).length) s'
  | 0, _, _, _, _, _, h, _, _ => by simp [StrWalk.vals] at h
  | n + 1, w, ss, d, i, st, h, hstep, h0 => by
    simp only [StrWalk.vals] at h
    cases hw : w.step with
    | error e => simp [hw] at h
    | ok o =>
      cases o with
      | none =>
        simp only [hw, Option.some.injEq] at h
        subst h
        exact ⟨[], st, by simp [walkEveryLoop, hw], by simpa using h0⟩
      | some p =>
        obtain ⟨s, w'⟩ := p
        simp only [hw, Option.map_eq_some_iff] at h
        obtain ⟨ss', hv, rfl⟩ := h
        cases d with
        | zero =>
          obtain ⟨v, s1, hb, h1⟩ := hstep 0 (by simp [pickEvery]) st (by simpa using h0)
          have hstep' : ∀ j (hj : j < (pickEvery k (k - 1) ss').length) s', I (i + 1 + j) s' →
              ∃ v s'', blk [.str (pickEvery k (k - 1) ss')[j]] s' = (.ok v, s'') ∧ I (i + 1 + j + 1) s'' := by
            intro j hj s' hI
            have := hstep (j + 1) (by simp [pickEvery]; omega) s' (by rw [show i + (j + 1) = i + 1 + j by omega]; exact hI)
            simpa [pickEvery, show i + (j + 1) + 1 = i + 1 + j + 1 by omega] using this
          obtain ⟨vs, s2, hl, h2⟩ := walkEveryLoop_inv k hk I n w' ss' (k - 1) (i + 1) s1 hv hstep' (by simpa using h1)
          have hkk : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
          rw [hkk] at hl
          refine ⟨v :: vs, s2, ?_, ?_⟩
          · simp only [pickEvery, List.getElem_cons_zero] at hb
            simp [walkEveryLoop, hw, hb, hl, bindO_ok]
          · simpa [pickEvery, show i + (ss'.length + 1) = i + 1 + ss'.length by omega, Nat.add_assoc, Nat.add_comm 1] using h2
        | succ d =>
          have hstep' : ∀ j (hj : j < (pickEvery k d ss').length) s', I (i + j) s' →
              ∃ v s'', blk [.str (pickEvery k d ss')[j]] s' = (.ok v, s'') ∧ I (i + j + 1) s'' := by
            simpa [pickEvery] using hstep
          obtain ⟨vs, s2, hl, h2⟩ := walkEveryLoop_inv k hk I n w' ss' d i st hv hstep' h0
          have hc : ((d + 1 : Nat) : Int) + 1 - 1 = (d : Int) + 1 := by omega
          refine ⟨vs, s2, ?_, by simpa [pickEvery] using h2⟩
          simp only [walkEveryLoop, hw, hc, hl]
          split
          · omega
          · rfl

/-- **String の Range の整数の幅 `k` の `step` の不変条件**: 最初の状態が `w` で、`each` が渡す文字列の並びが `ss` なら、
`ss` から `k` 個ごとに取った並び（`pickEvery k 0 ss`）の `j` 番目でブロックが成功し不変条件を進めるとき、受け手を返して
`I (pickEvery k 0 ss).length` で終わる。 -/
theorem strStepO_inv {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {b : String} {e : Option String}
    {x : Bool} {k : Nat} {st : St} {w : StrWalk} {ss : List String} (I : Nat → St → Prop) (hk : 1 ≤ k)
    (hfix : fixnumOk k = true) (hw : strWalkInit b e x = .ok w) (hv : w.vals bound = some ss)
    (hstep : ∀ j (hj : j < (pickEvery k 0 ss).length) s, I j s →
      ∃ v s', blk [.str (pickEvery k 0 ss)[j]] s = (.ok v, s') ∧ I (j + 1) s')
    (h0 : I 0 st) : ∃ s', strStepO blk bound recv b e x k st = (.ok recv, s') ∧ I (pickEvery k 0 ss).length s' := by
  obtain ⟨vs, s', hl, hI⟩ := walkEveryLoop_inv k hk I bound w ss 0 0 st hv (by simpa using hstep) h0
  refine ⟨s', ?_, by simpa using hI⟩
  have hl' : walkEveryLoop blk k w 1 bound st = (.ok vs, s') := by simpa using hl
  simp [strStepO, hfix, hw, hl', catchBrkO]

/-- 幅が1なら、すべての要素を取る。 -/
theorem pickEvery_one : ∀ ss : List String, pickEvery 1 0 ss = ss
  | [] => rfl
  | s :: ss => by simp [pickEvery, pickEvery_one ss]

/-! ## 呼び出しの形 -/

/-- String の Range の整数の幅の `step` は `strStepO` で回す。 -/
theorem blockSendO_srange_step (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a b : String) (x : Bool)
    (k : Int) (st : St) : blockSendO mode blk bound (.frange (.str a) (.str b) x) "step" [.int k] st =
      strStepO blk bound (.frange (.str a) (.str b) x) a (some b) x k st := rfl

/-- String の Range の `step` は Enumerable の本体に渡さない（カーネルが名前の表を `rfl` でたどると再帰が深すぎるので `simp` で示す）。 -/
theorem frangeBlockFallback_str_step (a : String) (hi : RangeEnd) : frangeBlockFallback (.str a) hi "step" = false := by
  simp [frangeBlockFallback, enumFallback, builtinEnumBlockNames, rangeIterBlockNames, chunkWhileName, sliceWhenName, chunkName]

/-- String の Range の整数の幅の `step { ... }` の呼び出しは `strStepO`。 -/
theorem sendBlock_srange_step (call : Callee) (a b : String) (x : Bool) (k : Int) (blk : Block) :
    sendBlock call (.frange (.str a) (.str b) x) "step" [.int k] blk c st =
      strStepO (fun ws s => blk.run ws c s) c.fuel (.frange (.str a) (.str b) x) a (some b) x k st := by
  rw [sendBlock_frange (hb := frangeBlockFallback_str_step a _), blockSendO_srange_step]

end SpinelSem
