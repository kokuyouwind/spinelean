import SpinelSem.FoldLemmas

/-!
# `inject`・`reduce` のブロックを `break` で抜ける形

docs/decisions/2026-12-12-inject-break.md。`injectO_pure` はブロックが値を返すだけの形だった。
ここではブロックが状態を変えずに、値を返すか `break v` で抜けるかのどちらかになる形を述べる。

- `injBrk`: 途中の値の左からの畳み込みで、ブロックが `break v` で抜けたら `v` で止まるもの（`Except` の `error` が `break`）
- `injBrk_append`: 列をつなげたときの畳み込み
- `injectO_brk`: そのような `inject`（初期値 `init`。なければ none）は、`break` の値か、最後の途中の値（空で初期値がなければ nil）を返し、
  状態を変えない。`injectO_pure` はブロックが `break` しない場合（`g` がいつも `ok`）にあたる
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

/-- 状態を変えないブロックの `inject` の繰り返し（`i` 回目から）。ブロックは、`i` 回目の前の途中の値が `m` のとき、
`m` と `i` 番目の要素で `g` の値を返すか（`.ok`）、`break` で抜ける（`.error`）。 -/
theorem injLoop_brk {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {st : St}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injBrk g init (ys.take i) = .ok (some m) →
      blk [m, ys[i]] st = ((g m ys[i]).mapError .brk, st)) :
    ∀ n i acc, ys.length - i < n → i ≤ ys.length → injBrk g init (ys.take i) = .ok acc →
      injLoop blk next i n acc st =
        (match injBrk g acc (ys.drop i) with
         | .ok a => .ok (a.getD .nil)
         | .error v => .error (.brk v), st)
  | 0, _, _, h, _, _ => by omega
  | n + 1, i, acc, h, hi, hA => by
    by_cases hlt : i < ys.length
    · have hx : next i st = some ys[i] := by rw [hn]; simp [hlt]
      have htake : ys.take (i + 1) = ys.take i ++ [ys[i]] := List.take_succ_eq_append_getElem hlt
      rw [List.drop_eq_getElem_cons hlt]
      cases acc with
      | none =>
        have hA' : injBrk g init (ys.take (i + 1)) = .ok (some ys[i]) := by
          rw [htake, injBrk_append, hA]; rfl
        simp only [injLoop, hx, injBrk]
        exact injLoop_brk hn hb n (i + 1) _ (by omega) (by omega) hA'
      | some m =>
        simp only [injLoop, hx, hb i hlt m hA, injBrk]
        cases hg : g m ys[i] with
        | error v => rfl
        | ok v =>
          have hA' : injBrk g init (ys.take (i + 1)) = .ok (some v) := by
            rw [htake, injBrk_append, hA]; simp [injBrk, hg, Except.bind]
          simp only [Except.mapError, bindO_ok]
          exact injLoop_brk hn hb n (i + 1) _ (by omega) (by omega) hA'
    · have hl : i = ys.length := by omega
      subst hl
      have hx : next ys.length st = none := by rw [hn]; simp
      simp [injLoop, hx, injBrk]

/-- **ブロックが `break` で抜けてよい `inject`**: 状態を変えないブロックが、途中の値 `m` と要素 `x` で `g m x` の値を返すか
（`.ok`）`break` で抜ける（`.error`）とき、`inject`（初期値 `init`。なければ none）は `injBrkVal (injBrk g init ys)` を返し、
状態を変えない。 -/
theorem injectO_brk {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Except Value Value} {init : Option Value} {st : St} {bound : Nat}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injBrk g init (ys.take i) = .ok (some m) →
      blk [m, ys[i]] st = ((g m ys[i]).mapError .brk, st))
    (hbound : ys.length < bound) :
    injectO blk next bound init st = (.ok (injBrkVal (injBrk g init ys)), st) := by
  have h0 : injBrk g init (ys.take 0) = .ok init := by cases init <;> rfl
  have h := injLoop_brk hn hb bound 0 init (by omega) (by omega) h0
  simp only [List.drop_zero] at h
  simp only [injectO, h]
  cases injBrk g init ys <;> rfl

end SpinelSem
