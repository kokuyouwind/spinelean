import SpinelSem.FoldLemmas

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

/-- `injBrk` が途中の値なしで終わるのは、初期値がなく列が空のときだけ。 -/
theorem injBrk_ok_none (g : Value → Value → Except Value Value) :
    ∀ (acc : Option Value) (l : List Value), injBrk g acc l = .ok none → acc = none ∧ l = []
  | acc, [], h => by simp only [injBrk, Except.ok.injEq] at h; exact ⟨h, rfl⟩
  | none, x :: l, h => absurd (injBrk_ok_none g (some x) l h).1 (by simp)
  | some m, x :: l, h => by
    simp only [injBrk] at h
    split at h
    · cases h
    · exact absurd (injBrk_ok_none g _ l h).1 (by simp)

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
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, i, acc, s, h, hi, hA, hI => by
    by_cases hlt : i < ys.length
    · have hx : next i s = some ys[i] := by rw [hn i s hI]; simp [hlt]
      have htake : ys.take (i + 1) = ys.take i ++ [ys[i]] := List.take_succ_eq_append_getElem hlt
      rw [List.drop_eq_getElem_cons hlt]
      cases acc with
      | none =>
        obtain ⟨hinit, hnil⟩ := injBrk_ok_none g init _ hA
        have hi0 : i = 0 := by
          rcases List.take_eq_nil_iff.mp hnil with h0 | h0
          · exact h0
          · subst h0; simp at hlt
        subst hi0
        have hA' : injBrk g init (ys.take (0 + 1)) = .ok (some ys[0]) := by
          rw [htake, injBrk_append, hA]; rfl
        obtain ⟨s', hs', hI'⟩ := injLoop_brkS hn hskip hb n (0 + 1) _ s (by omega) (by omega) hA' (hskip hinit s hI)
        refine ⟨s', ?_, ?_⟩
        · simp only [injLoop, hx, injBrk]; exact hs'
        · simp only [injBrkCnt]; simpa only [Nat.zero_add, Nat.add_comm] using hI'
      | some m =>
        obtain ⟨s1, hblk, hI1⟩ := hb i hlt m s hI hA
        simp only [injLoop, hx, hblk, injBrk, injBrkCnt]
        cases hg : g m ys[i] with
        | error v => exact ⟨s1, rfl, hI1⟩
        | ok v =>
          have hA' : injBrk g init (ys.take (i + 1)) = .ok (some v) := by
            rw [htake, injBrk_append, hA]; simp [injBrk, hg, Except.bind]
          obtain ⟨s', hs', hI'⟩ := injLoop_brkS hn hskip hb n (i + 1) _ s1 (by omega) (by omega) hA' hI1
          refine ⟨s', ?_, ?_⟩
          · simp only [Except.mapError, bindO_ok]; exact hs'
          · simpa only [Nat.add_assoc, Nat.add_comm 1] using hI'
    · have hl : i = ys.length := by omega
      subst hl
      have hx : next ys.length s = none := by rw [hn _ s hI]; simp
      exact ⟨s, by simp [injLoop, hx, injBrk], by simpa [injBrkCnt] using hI⟩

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
  have h0 : injBrk g init (ys.take 0) = .ok init := by cases init <;> rfl
  obtain ⟨s', h, hI'⟩ := injLoop_brkS hn hskip hb bound 0 init st (by omega) (by omega) h0 hI
  simp only [List.drop_zero, Nat.zero_add] at h hI'
  refine ⟨s', ?_, hI'⟩
  simp only [injectO, h]
  cases injBrk g init ys <;> rfl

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
