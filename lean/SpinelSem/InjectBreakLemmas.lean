import SpinelSem.LogicLemmas

/-!
# `inject`・`reduce` のブロックを `break` で抜ける形

docs/decisions/2026-12-12-inject-break.md。`injectO_pure` はブロックが値を返すだけの形だった。
ここではブロックが状態を変えずに、値を返すか `break v` で抜けるかのどちらかになる形を述べる。

- `injBrk`: 途中の値の左からの畳み込みで、ブロックが `break v` で抜けたら `v` で止まるもの（`Except` の `error` が `break`）
- `injBrk_append`: 列をつなげたときの畳み込み
- `injectO_brk`: そのような `inject`（初期値 `init`。なければ none）は、`break` の値か、最後の途中の値（空で初期値がなければ nil）を返し、
  状態を変えない。`injectO_pure` はブロックが `break` しない場合（`g` がいつも `ok`）にあたる
- `injectO_brkS`（docs/decisions/2026-12-12-inject-break-state.md）: ブロックが状態を変えてよい形。状態は「`j` 個の要素を調べ終えた」
  約束 `I j` で述べ、`inject` のあとは `I (injBrkCnt g init ys)`（`break` した要素まで数えた数）を満たす。`injectO_brk` はその系
- `injectO_brkSI`（docs/decisions/2026-12-12-inject-break-read-state.md）: ブロックの値が外の状態を読む形。値は何番目の要素かで
  変わるので、ブロックの値を番号つきの `g i m x` にした（畳み込みは `injBrkI`、数は `injBrkCntI`）。`injectO_brkS` はその系
-/

namespace SpinelSem

/-- `inject` の途中の値の左からの畳み込み。ブロックの値は `g m x` で、`.ok v` なら次の途中の値、`.error v` なら `break v`。
初期値がなければ最初の要素から始める。 -/
def injBrk (g : Value → Value → Except Value Value) : Option Value → List Value → Except Value (Option Value)
  | acc, [] => .ok acc
  | none, x :: xs => injBrk g (some x) xs
  | some m, x :: xs =>
    match g m x with
    | .error v => .error v
    | .ok v => injBrk g (some v) xs

/-- `injBrk` の結果を `inject` の値にする（`break v` なら `v`、終わりまで回れば途中の値、空で初期値がなければ nil）。 -/
def injBrkVal (r : Except Value (Option Value)) : Value :=
  match r with
  | .ok a => a.getD .nil
  | .error v => v

theorem injBrk_append (g : Value → Value → Except Value Value) :
    ∀ (acc : Option Value) (l r : List Value), injBrk g acc (l ++ r) = (injBrk g acc l).bind (fun a => injBrk g a r)
  | _, [], _ => rfl
  | none, x :: l, r => injBrk_append g (some x) l r
  | some m, x :: l, r => by
    simp only [List.cons_append, injBrk]
    cases g m x with
    | error v => rfl
    | ok v => exact injBrk_append g (some v) l r

/-- `injBrk` が調べる要素の数（`break` した要素まで数える。終わりまで回れば列の長さ）。 -/
def injBrkCnt (g : Value → Value → Except Value Value) : Option Value → List Value → Nat
  | _, [] => 0
  | none, x :: xs => injBrkCnt g (some x) xs + 1
  | some m, x :: xs =>
    match g m x with
    | .error _ => 1
    | .ok v => injBrkCnt g (some v) xs + 1

/-! ## ブロックの値が番号で変わる形（`injBrkI`）

ブロックの値が、ブロックが書き換える外の変数を読むとき、値は要素と途中の値だけでは決まらず、何番目の要素かで変わる。
`injBrkI g i` は `i` 番目から始まる列の畳み込みで、`j` 番目の要素では `g j` を使う。`injBrk g` は `g` が番号によらない場合。 -/

/-- 番号つきの `injBrk`。列の先頭は `i` 番目の要素で、`j` 番目の要素では `g j m x` を使う。 -/
def injBrkI (g : Nat → Value → Value → Except Value Value) : Nat → Option Value → List Value → Except Value (Option Value)
  | _, acc, [] => .ok acc
  | i, none, x :: xs => injBrkI g (i + 1) (some x) xs
  | i, some m, x :: xs =>
    match g i m x with
    | .error v => .error v
    | .ok v => injBrkI g (i + 1) (some v) xs

/-- 番号つきの `injBrkCnt`。 -/
def injBrkCntI (g : Nat → Value → Value → Except Value Value) : Nat → Option Value → List Value → Nat
  | _, _, [] => 0
  | i, none, x :: xs => injBrkCntI g (i + 1) (some x) xs + 1
  | i, some m, x :: xs =>
    match g i m x with
    | .error _ => 1
    | .ok v => injBrkCntI g (i + 1) (some v) xs + 1

theorem injBrkI_append (g : Nat → Value → Value → Except Value Value) :
    ∀ (i : Nat) (acc : Option Value) (l r : List Value),
      injBrkI g i acc (l ++ r) = (injBrkI g i acc l).bind (fun a => injBrkI g (i + l.length) a r)
  | _, _, [], _ => rfl
  | i, none, x :: l, r => by
    simp only [List.cons_append, injBrkI, List.length_cons]
    rw [injBrkI_append g (i + 1) (some x) l r, Nat.add_assoc, Nat.add_comm 1]
  | i, some m, x :: l, r => by
    simp only [List.cons_append, injBrkI, List.length_cons]
    cases g i m x with
    | error v => rfl
    | ok v =>
      show injBrkI g (i + 1) (some v) (l ++ r) = _
      rw [injBrkI_append g (i + 1) (some v) l r, Nat.add_assoc, Nat.add_comm 1]

theorem injBrkI_ok_none (g : Nat → Value → Value → Except Value Value) :
    ∀ (i : Nat) (acc : Option Value) (l : List Value), injBrkI g i acc l = .ok none → acc = none ∧ l = []
  | _, acc, [], h => by simp only [injBrkI, Except.ok.injEq] at h; exact ⟨h, rfl⟩
  | i, none, x :: l, h => absurd (injBrkI_ok_none g (i + 1) (some x) l h).1 (by simp)
  | i, some m, x :: l, h => by
    simp only [injBrkI] at h
    split at h
    · cases h
    · exact absurd (injBrkI_ok_none g _ _ l h).1 (by simp)

/-- 番号によらない `g` では `injBrkI` は `injBrk` に一致する。 -/
theorem injBrkI_const (g : Value → Value → Except Value Value) :
    ∀ (i : Nat) (acc : Option Value) (l : List Value), injBrkI (fun _ => g) i acc l = injBrk g acc l
  | _, _, [] => rfl
  | i, none, x :: l => injBrkI_const g (i + 1) (some x) l
  | i, some m, x :: l => by
    simp only [injBrkI, injBrk]
    cases g m x with
    | error v => rfl
    | ok v => exact injBrkI_const g (i + 1) (some v) l

theorem injBrkCntI_const (g : Value → Value → Except Value Value) :
    ∀ (i : Nat) (acc : Option Value) (l : List Value), injBrkCntI (fun _ => g) i acc l = injBrkCnt g acc l
  | _, _, [] => rfl
  | i, none, x :: l => by simp only [injBrkCntI, injBrkCnt, injBrkCntI_const g (i + 1) (some x) l]
  | i, some m, x :: l => by
    simp only [injBrkCntI, injBrkCnt]
    cases g m x with
    | error v => rfl
    | ok v => simp only [injBrkCntI_const g (i + 1) (some v) l]

/-- **ブロックの値が番号で変わる `inject` の繰り返し**（`i` 回目から）。`injLoop_brkS` と同じ約束で、ブロックの値は
`i` 番目の要素では `g i m ys[i]`。 -/
theorem injLoop_brkSI {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Nat → Value → Value → Except Value Value} {init : Option Value} {I : Nat → St → Prop}
    (hn : ∀ i s, I i s → next i s = ys[i]?)
    (hskip : init = none → ∀ s, I 0 s → I 1 s)
    (hb : ∀ i (hi : i < ys.length) m s, I i s → injBrkI g 0 init (ys.take i) = .ok (some m) →
      ∃ s', blk [m, ys[i]] s = ((g i m ys[i]).mapError .brk, s') ∧ I (i + 1) s') :
    ∀ n i acc s, ys.length - i < n → i ≤ ys.length → injBrkI g 0 init (ys.take i) = .ok acc → I i s →
      ∃ s', injLoop blk next i n acc s =
        (match injBrkI g i acc (ys.drop i) with
         | .ok a => .ok (a.getD .nil)
         | .error v => .error (.brk v), s') ∧ I (i + injBrkCntI g i acc (ys.drop i)) s'
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, i, acc, s, h, hi, hA, hI => by
    by_cases hlt : i < ys.length
    · have hx : next i s = some ys[i] := by rw [hn i s hI]; simp [hlt]
      have htake : ys.take (i + 1) = ys.take i ++ [ys[i]] := List.take_succ_eq_append_getElem hlt
      have htl : (ys.take i).length = i := by simp; omega
      rw [List.drop_eq_getElem_cons hlt]
      cases acc with
      | none =>
        obtain ⟨hinit, hnil⟩ := injBrkI_ok_none g 0 init _ hA
        have hi0 : i = 0 := by
          rcases List.take_eq_nil_iff.mp hnil with h0 | h0
          · exact h0
          · subst h0; simp at hlt
        subst hi0
        have hA' : injBrkI g 0 init (ys.take (0 + 1)) = .ok (some ys[0]) := by
          rw [htake, injBrkI_append, hA]; rfl
        obtain ⟨s', hs', hI'⟩ := injLoop_brkSI hn hskip hb n (0 + 1) _ s (by omega) (by omega) hA' (hskip hinit s hI)
        refine ⟨s', ?_, ?_⟩
        · simp only [injLoop, hx, injBrkI]; exact hs'
        · simp only [injBrkCntI]; simpa only [Nat.zero_add, Nat.add_comm] using hI'
      | some m =>
        obtain ⟨s1, hblk, hI1⟩ := hb i hlt m s hI hA
        simp only [injLoop, hx, hblk, injBrkI, injBrkCntI]
        cases hg : g i m ys[i] with
        | error v => exact ⟨s1, rfl, hI1⟩
        | ok v =>
          have hA' : injBrkI g 0 init (ys.take (i + 1)) = .ok (some v) := by
            rw [htake, injBrkI_append, hA]; simp [injBrkI, htl, hg, Except.bind]
          obtain ⟨s', hs', hI'⟩ := injLoop_brkSI hn hskip hb n (i + 1) _ s1 (by omega) (by omega) hA' hI1
          refine ⟨s', ?_, ?_⟩
          · simp only [Except.mapError, bindO_ok]; exact hs'
          · simpa only [Nat.add_assoc, Nat.add_comm 1] using hI'
    · have hl : i = ys.length := by omega
      subst hl
      have hx : next ys.length s = none := by rw [hn _ s hI]; simp
      exact ⟨s, by simp [injLoop, hx, injBrkI], by simpa [injBrkCntI] using hI⟩

/-- **ブロックの値が番号で変わる `inject`**: `injLoop_brkSI` の約束のもとで、`inject`（初期値 `init`。なければ none）は
`injBrkVal (injBrkI g 0 init ys)` を返し、そのあとの状態は `I (injBrkCntI g 0 init ys)` を満たす。 -/
theorem injectO_brkSI {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Nat → Value → Value → Except Value Value} {init : Option Value} {I : Nat → St → Prop} {st : St} {bound : Nat}
    (hn : ∀ i s, I i s → next i s = ys[i]?)
    (hskip : init = none → ∀ s, I 0 s → I 1 s)
    (hb : ∀ i (hi : i < ys.length) m s, I i s → injBrkI g 0 init (ys.take i) = .ok (some m) →
      ∃ s', blk [m, ys[i]] s = ((g i m ys[i]).mapError .brk, s') ∧ I (i + 1) s')
    (hbound : ys.length < bound) (hI : I 0 st) :
    ∃ s', injectO blk next bound init st = (.ok (injBrkVal (injBrkI g 0 init ys)), s') ∧ I (injBrkCntI g 0 init ys) s' := by
  have h0 : injBrkI g 0 init (ys.take 0) = .ok init := by cases init <;> rfl
  obtain ⟨s', h, hI'⟩ := injLoop_brkSI hn hskip hb bound 0 init st (by omega) (by omega) h0 hI
  simp only [List.drop_zero, Nat.zero_add] at h hI'
  refine ⟨s', ?_, hI'⟩
  simp only [injectO, h]
  cases injBrkI g 0 init ys <;> rfl

/-- **状態を変えてよいブロックの `inject` の繰り返し**（`i` 回目から）。`I j s` は「`j` 個の要素を調べ終えた状態」の約束。
ブロックは、`i` 回目の前の途中の値が `m` で状態が `I i` を満たすとき、`m` と `i` 番目の要素で `g` の値を返すか（`.ok`）
`break` で抜け（`.error`）、そのあとの状態は `I (i + 1)` を満たす。初期値がないときの最初の要素はブロックに渡さないので、
`hskip` で `I 0` から `I 1` に進める。 -/
theorem injLoop_brkS {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {I : Nat → St → Prop}
    (hn : ∀ i s, I i s → next i s = ys[i]?)
    (hskip : init = none → ∀ s, I 0 s → I 1 s)
    (hb : ∀ i (hi : i < ys.length) m s, I i s → injBrk g init (ys.take i) = .ok (some m) →
      ∃ s', blk [m, ys[i]] s = ((g m ys[i]).mapError .brk, s') ∧ I (i + 1) s') :
    ∀ n i acc s, ys.length - i < n → i ≤ ys.length → injBrk g init (ys.take i) = .ok acc → I i s →
      ∃ s', injLoop blk next i n acc s =
        (match injBrk g acc (ys.drop i) with
         | .ok a => .ok (a.getD .nil)
         | .error v => .error (.brk v), s') ∧ I (i + injBrkCnt g acc (ys.drop i)) s'
  := by
  intro n i acc s h hi hA hI
  have := injLoop_brkSI (g := fun _ => g) hn hskip
    (fun i hi m s hs hm => hb i hi m s hs (by rwa [injBrkI_const] at hm)) n i acc s h hi (by rwa [injBrkI_const]) hI
  simpa only [injBrkI_const, injBrkCntI_const] using this

/-- **状態を変えてよいブロックの `inject`**: `injLoop_brkS` の約束のもとで、`inject`（初期値 `init`。なければ none）は
`injBrkVal (injBrk g init ys)` を返し、そのあとの状態は `I (injBrkCnt g init ys)` を満たす。 -/
theorem injectO_brkS {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {I : Nat → St → Prop} {st : St} {bound : Nat}
    (hn : ∀ i s, I i s → next i s = ys[i]?)
    (hskip : init = none → ∀ s, I 0 s → I 1 s)
    (hb : ∀ i (hi : i < ys.length) m s, I i s → injBrk g init (ys.take i) = .ok (some m) →
      ∃ s', blk [m, ys[i]] s = ((g m ys[i]).mapError .brk, s') ∧ I (i + 1) s')
    (hbound : ys.length < bound) (hI : I 0 st) :
    ∃ s', injectO blk next bound init st = (.ok (injBrkVal (injBrk g init ys)), s') ∧ I (injBrkCnt g init ys) s' := by
  have := injectO_brkSI (g := fun _ => g) (st := st) (bound := bound) hn hskip
    (fun i hi m s hs hm => hb i hi m s hs (by rwa [injBrkI_const] at hm)) hbound hI
  simpa only [injBrkI_const, injBrkCntI_const] using this

/-- 状態を変えないブロックの `inject` の繰り返し（`i` 回目から）。ブロックは、`i` 回目の前の途中の値が `m` のとき、
`m` と `i` 番目の要素で `g` の値を返すか（`.ok`）、`break` で抜ける（`.error`）。`injLoop_brkS` の系。 -/
theorem injLoop_brk {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {st : St}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injBrk g init (ys.take i) = .ok (some m) →
      blk [m, ys[i]] st = ((g m ys[i]).mapError .brk, st)) :
    ∀ n i acc, ys.length - i < n → i ≤ ys.length → injBrk g init (ys.take i) = .ok acc →
      injLoop blk next i n acc st =
        (match injBrk g acc (ys.drop i) with
         | .ok a => .ok (a.getD .nil)
         | .error v => .error (.brk v), st) := by
  intro n i acc h hi hA
  obtain ⟨s', hs', rfl⟩ := injLoop_brkS (I := fun _ s => s = st) (fun i s hs => hs ▸ hn i) (fun _ _ h => h)
    (fun i hi m s hs hm => ⟨st, by subst hs; exact hb i hi m hm, rfl⟩) n i acc st h hi hA rfl
  exact hs'

/-- **ブロックが `break` で抜けてよい `inject`**: 状態を変えないブロックが、途中の値 `m` と要素 `x` で `g m x` の値を返すか
（`.ok`）`break` で抜ける（`.error`）とき、`inject`（初期値 `init`。なければ none）は `injBrkVal (injBrk g init ys)` を返し、
状態を変えない。`injectO_brkS` の系。 -/
theorem injectO_brk {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {st : St} {bound : Nat}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injBrk g init (ys.take i) = .ok (some m) →
      blk [m, ys[i]] st = ((g m ys[i]).mapError .brk, st))
    (hbound : ys.length < bound) :
    injectO blk next bound init st = (.ok (injBrkVal (injBrk g init ys)), st) := by
  obtain ⟨s', hs', rfl⟩ := injectO_brkS (I := fun _ s => s = st) (fun i s hs => hs ▸ hn i) (fun _ _ h => h)
    (fun i hi m s hs hm => ⟨st, by subst hs; exact hb i hi m hm, rfl⟩) hbound rfl
  exact hs'

end SpinelSem
