import SpinelSem.SliceWiRevEachLemmas
import SpinelSem.AseqSelfLemmas

/-!
# ArithmeticSequence を一番内側にした `each_slice`・`each_cons` の `with_index(o).reverse_each`

docs/decisions/2026-12-08-aseq-slice-cons-wi-rev.md。`1.step(10, 3).each_slice(2).with_index(1).reverse_each { |s, i| ... }` と
`(lo..up).step(s).each_cons(k)…` の形。ブロックなしの `step` が作る ArithmeticSequence（`%aseq_y` を覚えた Enumerator。中身は内部の配列
`[r, a, b, s, x]`）を、Enumerator の `each_slice(n)`・`each_cons(n)` で包み、その `with_index(o)` を `reverse_each` で回す。

- `aseq_enum_chunkStopsE_upd`: `aseq_enum_chunkStopsE` の、呼ぶときの状態の前提を「呼び出しの前のヒープ `h` から、Enumerator と
  内部の配列を書き換えずに来た」に置き換えた形（`each_slice` などの中で、呼ぶときのヒープの長さだけを前提にする補題へ渡す）
- `aseq_each_slice_stopsEW`・`aseq_each_cons_stopsEW`: ArithmeticSequence の Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }`
  （ブロックが Enumerator と内部の配列のほかの番地を書き換えてよい形）
- `aseq_slice_wi_reverse_each_stopsE`・`aseq_cons_wi_reverse_each_stopsE`: その Enumerator の `with_index(o)` を `reverse_each` で回す
  （`revChainS_slice_wi_reverse_each_stopsE` などの、一番内側が ArithmeticSequence の場合）
-/

namespace SpinelSem

/-- **ArithmeticSequence の `%each_pack`（呼ぶときの状態を、もとのヒープからの書き換えで言う形）**: `aseq_enum_chunkStopsE` の、
呼ぶときの状態の前提 `AseqRecv` を、呼び出しの前のヒープ `h` で言った形。呼ぶときのヒープは `h` から `W` の番地だけを書き換えたものなので、
Enumerator `d` を書き換えない（`¬ W d`）なら `AseqRecv` は崩れない。状態の前提 `P` は何でもよい。 -/
theorem aseq_enum_chunkStopsE_upd {W : Nat → Prop} {P : St → Prop} {ms : Methods} {k d w : Nat} {r : Value} {a' b s : Int}
    {x : Bool} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w) (hdW : ¬ W d)
    (hR : AseqRecv h d w) (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
      { c with blk := some y } st) P h (stepVals a' b x s).length (seqR (stepVals a' b x s)) := by
  intro y st J Q _ hst
  obtain ⟨fs, hf, h1, h2⟩ := hR
  exact aseq_enum_chunkStopsE hms0 hms1 hwW hw hr hs hfuel y st J Q ⟨fs, hst.fieldsGet hdW hf, h1, h2⟩ hst

/-- **ArithmeticSequence の Enumerator の `each_slice(n) { ... }`（例外で抜けてよい形・区切りの配列が新しいことつき）**: 番地 `d` の
Enumerator が内部の配列 `[r, a', b, s, x]`（番地 `w`）の `%aseq_y` を覚えていれば、`d` の `each_slice(n)`（`0 < n < 2^62`）は
`stepVals a' b x s` を `n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい配列を順に渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい。ブロックは Enumerator `d` と内部の配列 `w` のほかの番地 `W` を書き換えてよい。 -/
theorem aseq_each_slice_stopsEW {W : Nat → Prop} {ms : Methods} {k d w n : Nat} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hsl : NoDef ms "Enumerator#each_slice&") (hay : NoDef ms "Array#%aseq_y&")
    (hwW : ¬ W w) (hdW : ¬ W d) (hR : AseqRecv h d w) (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 5) (blockName "Enumerator#each_slice") [.ref "Enumerator" d, .int n]
      { c with blk := some y } st) (fun _ => True) h (sliceLen (stepVals a' b x s).length n)
      (fun i H v => eachSliceR (stepVals a' b x s) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  have hwl := arrGet_lt hw
  have hdl : d < h.length := by obtain ⟨fs, hf, -⟩ := hR; exact fieldsGet_lt hf
  exact enumr_each_slice_stopsGEF (W := W) (Win := fun _ j => W j ∨ h.length ≤ j)
    (Rin := fun _ => seqR (stepVals a' b x s)) (k := k + 2) hsl hn hn'
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ hq => .inr hq) (fun _ _ _ _ _ hH _ hj => .inr (by omega))
    (fun _ _ _ _ h => h)
    (fun _ => aseq_enum_chunkStopsE_upd (hms _ (by decide)) hay (fun hw' => hw'.elim hwW (by omega))
      (fun hd' => hd'.elim hdW (by omega)) hR hw hr hs hfuel)

/-- **ArithmeticSequence の Enumerator の `each_cons(n) { ... }`（例外で抜けてよい形・窓の配列が新しいことつき）**:
`aseq_each_slice_stopsEW` の `each_cons` 版。`stepVals a' b x s` の長さ `n` の窓を、呼び出しの前のヒープ `h` より後ろの新しい配列にして
順に渡す。ブロックが書き換えてよい番地 `W` は `h` の中にあること。 -/
theorem aseq_each_cons_stopsEW {W : Nat → Prop} {ms : Methods} {k d w n : Nat} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hcs : NoDef ms "Enumerator#each_cons&") (hay : NoDef ms "Array#%aseq_y&")
    (hwW : ¬ W w) (hdW : ¬ W d) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hR : AseqRecv h d w)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 5) (blockName "Enumerator#each_cons") [.ref "Enumerator" d, .int n]
      { c with blk := some y } st) (fun _ => True) h ((stepVals a' b x s).length + 1 - n)
      (fun i H v => eachConsR (stepVals a' b x s) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  have hwl := arrGet_lt hw
  have hdl : d < h.length := by obtain ⟨fs, hf, -⟩ := hR; exact fieldsGet_lt hf
  exact enumr_each_cons_stopsGEF (W := W) (Win := fun _ j => W j ∨ h.length ≤ j)
    (Rin := fun _ => seqR (stepVals a' b x s)) (k := k + 2) hcs hn hn' hfuel hWt
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ hq => .inr hq) (fun _ _ _ _ _ hH _ hj => .inr (by omega))
    (fun _ _ _ _ h => h)
    (fun _ => aseq_enum_chunkStopsE_upd (hms _ (by decide)) hay (fun hw' => hw'.elim hwW (by omega))
      (fun hd' => hd'.elim hdW (by omega)) hR hw hr hs hfuel)

/-- **ArithmeticSequence の `each_slice(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `d` の Enumerator の `each_slice(n)`
（`0 < n < 2^62`）を覚え、`d` が内部の配列 `[r, a', b', s, x]`（番地 `w`）の `%aseq_y` を覚えていれば（`a'.step(b', s)` などが作る
ArithmeticSequence）、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列
`[x, o + (S - 1 - i)]` を渡す（`S` は区切りの数 `sliceLen n' n`、`n'` は `stepVals a' b' x s` の長さ。`x` は番地 `L + 1` 以上の配列で、
中身は `sliceAt (stepVals a' b' x s) n (S - 1 - i)`）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい
番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem aseq_slice_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b d w L n : Nat} {o : Int} {r : Value}
    {a' b' s : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hsl : NoDef ms "Enumerator#each_slice&") (hay : NoDef ms "Array#%aseq_y&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" d)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hR : AseqRecv h d w) (hw : arrGet h w = some [r, .int a', .int b', .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b' x) (hs : s ≠ 0) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : (stepVals a' b' x s).length < c.fuel)
    (hmode : c.mode = .cruby ∨ (stepVals a' b' x s).length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ sliceLen (stepVals a' b' x s).length n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 9) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (sliceLen (stepVals a' b' x s).length n)
      (revR (sliceLen (stepVals a' b' x s).length n) (wiR (eachSliceRF (stepVals a' b' x s) n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hwl := arrGet_lt hw
  have hdl : d < h.length := by obtain ⟨fs, hf, -⟩ := hR; exact fieldsGet_lt hf
  have hSL : sliceLen (stepVals a' b' x s).length n ≤ (stepVals a' b' x s).length := sliceLen_le hn
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 4) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hRH : AseqRecv H d w := by
      obtain ⟨fsd, hfd, h1, h2⟩ := hR
      exact ⟨fsd, hu.fieldsGet (hlt hdl) hfd, h1, h2⟩
    have hin := aseq_each_slice_stopsEW (W := fun j => W j ∨ j = L) (k := k) hms hsl hay (hlt hwl) (hlt hdl) hRH
      (hu.arrGet (hlt hwl) hw) hr hs hn hn' hfuel
    rw [hH] at hin
    exact enumr_slice_enumr_chunkStopsE (k := k + 2) (hms _ (by decide)) (hlt hbl) (hu.fieldsGet (hlt hbl) hf) hrecv hmeth
      harg hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

/-- **ArithmeticSequence の `each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
`aseq_slice_wi_reverse_each_stopsE` の `each_cons` 版。`i` 回目に組 `[x, o + (S - 1 - i)]` を渡す（`S` は窓の数 `n' + 1 - n`、`x` は
番地 `L + 1` 以上の配列で、中身は `stepVals a' b' x s` の `S - 1 - i` 番目からの長さ `n` の窓）。 -/
theorem aseq_cons_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b d w L n : Nat} {o : Int} {r : Value}
    {a' b' s : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hcs : NoDef ms "Enumerator#each_cons&") (hay : NoDef ms "Array#%aseq_y&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" d)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hR : AseqRecv h d w) (hw : arrGet h w = some [r, .int a', .int b', .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b' x) (hs : s ≠ 0) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : (stepVals a' b' x s).length < c.fuel)
    (hmode : c.mode = .cruby ∨ (stepVals a' b' x s).length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ (stepVals a' b' x s).length + 1 - n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 9) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ((stepVals a' b' x s).length + 1 - n)
      (revR ((stepVals a' b' x s).length + 1 - n) (wiR (eachConsRF (stepVals a' b' x s) n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hwl := arrGet_lt hw
  have hdl : d < h.length := by obtain ⟨fs, hf, -⟩ := hR; exact fieldsGet_lt hf
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 4) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hRH : AseqRecv H d w := by
      obtain ⟨fsd, hfd, h1, h2⟩ := hR
      exact ⟨fsd, hu.fieldsGet (hlt hdl) hfd, h1, h2⟩
    have hin := aseq_each_cons_stopsEW (W := fun j => W j ∨ j = L) (k := k) hms hcs hay (hlt hwl) (hlt hdl)
      (fun j hj hw => hw.elim (fun hw => by have := (hW j hw).2; omega) (fun h => by omega)) hRH
      (hu.arrGet (hlt hwl) hw) hr hs hn hn' hfuel
    rw [hH] at hin
    exact enumr_cons_enumr_chunkStopsE (k := k + 2) (hms _ (by decide)) (hlt hbl) (hu.fieldsGet (hlt hbl) hf) hrecv hmeth
      harg hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

end SpinelSem
