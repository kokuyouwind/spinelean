import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceBoth
import SpinelSem.Specs.HashConsBoth
import SpinelSem.Specs.HashSliceSetBreakAdd

/-!
# tests/programs/hash_slice_both.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceBoth.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceBoth.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceBoth.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceBoth

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_both.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceBoth.program =
      { stdout := "{0 => 2, 1 => 2, 2 => 3, 3 => 3, 4 => 4, 5 => 4}\n{0 => 3, 1 => 2, 2 => 3, 3 => 6, 4 => 5, 5 => 6, 6 => 8, 7 => 8}\n{0 => 3, 1 => 6, 2 => 12, 3 => 24}\n{0 => 5, 1 => 5}\n{0 => 2, 1 => 2, 2 => 3}\n{0 => 9, 1 => 8, 2 => 9}\n{0 => 6}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update keyed_congr hash_set_existing)
open SpinelSem.Specs.HashSliceTail (keyed_getElem)
open SpinelSem.Specs.HashConsBoth (ne_of_arrGet_hashGet)
open SpinelSem.Specs.HashSliceConsLookupHash (arrIndex_neg_one)

/-- hash_slice_both.rb のメソッド表。 -/
def sbMs : Methods := [HashSliceBoth.«slice_both»]

theorem sbMs_nodef : NoDef sbMs "Hash#each_slice&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 読み終えた組とまだ読んでいない組の両方を書き換える

`slice_both(h, k)` は `h.each_slice(k) { |s| x = s[0][0]; h[x] = s[-1][1]; h[x + k] = s[0][1] + s[-1][1] if h.key?(x + k) }; h`。
キーが `0, 1, …, L - 1` の Hash で、`j` 番目の区切りは組 `j * k`〜を読んだときの値でできている。ブロックは読み終えた組 `j * k`
（区切りの最初）の値を区切りの最後の値に書き換え（後の区切りには入らない）、まだ読んでいない次の区切りの最初の組 `(j + 1) * k` の値を
書き換える（その組はその後に読むので次の区切りに入る）。だから区切りに入る値は `gv`（`k` の倍数のキーは、1つ前の区切りの最初と
最後の和、ほかは元の値）で、`hash_each_slice_mutL` の読む組の列 `F` は `keyed (gv f K) 0 L` になる。`j` 個の区切りを渡したあとの値は
`stV`: 渡し終えた区切りの最初のキーは区切りの最後の値 `gv (min (x + K) L - 1)`、`(j + 1) * K` より前のほかのキーは `gv x`、
その先は元の値。満ちていない最後の区切りは `each` が終わってから渡るが、次の区切りの最初のキーはないので新しいキーは足さない。
-/

/-- 区切りに入る値: `K` の倍数のキー（`K` 以上）は、`K` 個前（1つ前の区切りの最初）と1つ前（1つ前の区切りの最後）の和。
ほかは元の値 `f j`。 -/
def gv (f : Nat → Int) (K : Nat) (j : Nat) : Int :=
  if _h : j < K ∨ j % K ≠ 0 ∨ K = 0 then f j else gv f K (j - K) + gv f K (j - 1)
termination_by j
decreasing_by all_goals omega

theorem gv_of (f : Nat → Int) (K j : Nat) (h : j < K ∨ j % K ≠ 0) : gv f K j = f j := by
  rw [gv]; rw [dite_eq_left (by omega)]

theorem gv_ge (f : Nat → Int) (K j : Nat) (hK : 0 < K) (h : K ≤ j) (hm : j % K = 0) :
    gv f K j = gv f K (j - K) + gv f K (j - 1) := by
  rw [gv]; rw [dite_eq_right (by omega)]

/-- `j` 個の区切りを渡したあとのキー `x` の値。 -/
def stV (f : Nat → Int) (K L i x : Nat) : Value :=
  .int (if x % K = 0 ∧ x < i * K then gv f K (min (x + K) L - 1) else if x < i * K + K then gv f K x else f x)

/-- 回し切ったあとのキー `x` の値: 区切りの最初のキー（`K` の倍数）は区切りの最後の値 `gv (min (x + K) L - 1)`、ほかは `gv x`
（元の値と同じ）。 -/
def finV (f : Nat → Int) (K L x : Nat) : Value := .int (if x % K = 0 then gv f K (min (x + K) L - 1) else gv f K x)

/-- `K` の倍数で `j * K` 以上 `j * K + K` 未満のものは `j * K` だけ。 -/
theorem first_eq {K j y : Nat} (hm : y % K = 0) (h1 : j * K ≤ y) (h2 : y < j * K + K) : y = j * K := by
  have hq : y / K = j := Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
  have := Nat.div_add_mod y K
  rw [hm, hq, Nat.mul_comm] at this
  omega

theorem stV_zero (f : Nat → Int) (K L : Nat) :
    keyed (stV f K L 0) 0 L = keyed (fun j => .int (f j)) 0 L :=
  keyed_congr (fun x _ _ => by
    simp -implicitDefEqProofs only [stV, Nat.zero_mul, Nat.zero_add]
    by_cases h : x < K
    · rw [ite_eq_right (by omega), ite_eq_left h, gv_of _ _ _ (.inl h)]
    · rw [ite_eq_right (by omega), ite_eq_right h])

theorem stV_fin (f : Nat → Int) (K L i : Nat) (hK : 0 < K) (h : L ≤ i * K) :
    keyed (stV f K L i) 0 L = keyed (finV f K L) 0 L :=
  keyed_congr (fun x _ hx => by
    simp -implicitDefEqProofs only [stV, finV]
    by_cases hm : x % K = 0
    · rw [ite_eq_left ⟨hm, by omega⟩, ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hm])

/-- 区切りを渡す前の値: `i` 番目の組は、`i / K` 個の区切りを渡したあとで `gv i`。 -/
theorem stV_read (f : Nat → Int) (K L i : Nat) (hK : 0 < K) : stV f K L (i / K) i = .int (gv f K i) := by
  have h1 := Nat.div_mul_le_self i K
  have h2 := Nat.div_add_mod i K
  have h3 := Nat.mod_lt i hK
  rw [Nat.mul_comm] at h2
  simp -implicitDefEqProofs only [stV]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- 区切り `j` のブロックが最初のキー `j * K` を書き換えると、次のキー `j * K + K` 以外は `j + 1` 個渡したあとの値になる。 -/
theorem stV_mid (f : Nat → Int) (K L j y : Nat) (hK : 0 < K) (hy : y ≠ j * K + K) :
    (if y = j * K then Value.int (gv f K (min (j * K + K) L - 1)) else stV f K L j y) = stV f K L (j + 1) y := by
  simp -implicitDefEqProofs only [stV, Nat.succ_mul]
  by_cases h0 : y = j * K
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left ⟨Nat.mul_mod_left _ _, by omega⟩]
  · rw [ite_eq_right h0]
    by_cases hm : y % K = 0
    · by_cases ha : y < j * K
      · rw [ite_eq_left ⟨hm, ha⟩, ite_eq_left ⟨hm, by omega⟩]
      · have hb : ¬ y < j * K + K := fun hb => h0 (first_eq hm (by omega) hb)
        have hc : ¬ y < j * K + K + K := fun hc => hy (by
          have := first_eq (j := j + 1) hm (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; exact hc)
          rw [Nat.succ_mul] at this; exact this)
        rw [ite_eq_right (by omega), ite_eq_right hb, ite_eq_right (by omega), ite_eq_right hc]
    · simp -implicitDefEqProofs only [hm, false_and, ↓reduceIte]
      by_cases ha : y < j * K + K
      · rw [ite_eq_left ha, ite_eq_left (show y < j * K + K + K by omega)]
      · rw [ite_eq_right ha]
        by_cases hb : y < j * K + K + K
        · rw [ite_eq_left hb, gv_of _ _ _ (.inr hm)]
        · rw [ite_eq_right hb]

theorem stV_next (f : Nat → Int) (K L j : Nat) (hK : 0 < K) : stV f K L (j + 1) (j * K + K) = .int (gv f K (j * K + K)) := by
  unfold stV
  rw [Nat.succ_mul]
  repeat' split
  all_goals first | rfl | omega

/-- 区切りの最初と最後の組: `j` 番目の区切り `v` は配列 `ps` で、`ps[0]` と `ps[-1]` はそれぞれ `j * n` 番目と
`j * n + (区切りの長さ - 1)` 番目の組の配列。 -/
theorem assocSliceR_ends {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocSliceR es n L0 j H v) (hn : 0 < min n (es.length - j * n)) :
    ∃ q ps p0 p1, v = .ref "Array" q ∧ arrGet H q = some ps ∧ arrIndex ps 0 = .ref "Array" p0 ∧
      arrIndex ps (-1) = .ref "Array" p1 ∧ ∃ hj : j * n + (min n (es.length - j * n) - 1) < es.length,
      arrGet H p0 = some [es[j * n].1, es[j * n].2] ∧
      arrGet H p1 = some [es[j * n + (min n (es.length - j * n) - 1)].1, es[j * n + (min n (es.length - j * n) - 1)].2] := by
  obtain ⟨q, ps, p0, hv, hg, h0, hj0, hg0⟩ := assocSliceR_at (t := 0) hr hn
  obtain ⟨q1, ps1, p1, hv1, hg1, h1, hj1, hg1'⟩ := assocSliceR_at (t := min n (es.length - j * n) - 1) hr (by omega)
  obtain ⟨q2, ps2, hv2, -, hg2, hl2, -⟩ := hr
  rw [hv] at hv1 hv2
  cases hv1; cases hv2
  rw [hg] at hg1 hg2
  cases hg1; cases hg2
  refine ⟨q, ps, p0, p1, hv, hg, h0, ?_, hj1, by simpa using hg0, hg1'⟩
  rw [arrIndex_neg_one ps (by omega), ← arrIndex_of_lt ps (by omega)]
  rw [hl2]
  exact h1

/-- **`slice_both` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `f j`、既定値 `d`、動いている `each`
の数 `m` のとき、`slice_both(h, K)`（`0 < K`）は Hash の値を `finV` に書き換えて、その Hash を返す。`finV` は、区切りの最初のキー
（`K` の倍数）が区切りの最後の値 `gv (min (j + K) L - 1)`、ほかが `gv j`（元の値）。`gv` は `K` の倍数のキー（`K` 以上）が
`gv (j - K) + gv (j - 1)`、ほかが `f j`。キー・既定値・`each` の数と出力は変えない。前提は、`L < 2^62`（キーと `each_slice` の引数が
Integer に収まる）、`K < 2^62`（`x + k` が Integer に収まる）、区切りに入る値 `gv j`（`j < L`）が Integer に収まること、
`L` が繰り返しの上限より小さいこと。`K > L`（組が `K` より少ない）なら区切りは1つで、`each_slice` の幅は `L` になる。
最初のキー `0` は最後の値 `f (L - 1)` になり、ほかのキーは変わらない（`L = 0` なら区切りはない）。 -/
theorem slice_both_call_all (kk ha : Nat) (f : Nat → Int) (L : Nat) (d : Value) (m K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (f j)) 0 L, d, m)) (hK : 0 < K) (hK62 : K < 2 ^ 62)
    (hL : L < 2 ^ 62) (hg : ∀ j, j < L → Fits c.mode (gv f K j)) (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_both" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (finV f K L) 0 L, d, m) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hdm := Nat.div_add_mod L K
  rw [Nat.mul_comm] at hdm
  have hml := Nat.mod_lt L hK
  -- each_slice の区切りの幅: Hash の組が K より少ない（0 < L < K）ときは L、ほかは K
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = if 0 < L ∧ L < K then L else K := ⟨_, rfl⟩
  have hn0c : (n0 = K ∧ (L = 0 ∨ K ≤ L)) ∨ (n0 = L ∧ 0 < L ∧ L < K) := by
    rw [hn0]; split <;> omega
  have hn0p : 0 < n0 := by omega
  -- 区切りの幅が L のときは区切りは1つ（番号 0）で、その中で K と L は同じ区切りを作る
  have hdivL : ∀ j, j < L / n0 → j * K < L ∧ j * n0 = j * K := by
    intro j hj
    rcases hn0c with ⟨rfl, -⟩ | ⟨rfl, h0, -⟩
    · have h1 := (Nat.le_div_iff_mul_le hK).1 (show j + 1 ≤ L / n0 by omega)
      rw [Nat.succ_mul] at h1
      exact ⟨by omega, rfl⟩
    · rw [Nat.div_self h0] at hj
      have : j = 0 := by omega
      subst this
      simp; omega
  let F := keyed (fun j => .int (gv f K j)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table sbMs (kk + 3)) HashSliceBoth.«slice_both».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ha), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (keyed (finV f K L) 0 L, d, m) := by
    rw [HashSliceBoth.Code.«slice_both_eq»]
    simp -implicitDefEqProofs only [HashSliceBoth.Code.«slice_both», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    -- 動いている each の数は、満ちた区切りのあいだは m + 1、満ちていない最後の区切り（each のあとで渡る）では m
    let J : Nat → St → Prop := fun j s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      hashGet s.heap ha = some (keyed (stV f K L j) 0 L, d, if j ≤ L / n0 then m + 1 else m)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    have hkin : ∀ (es : List (Value × Value)) (y : Nat), hashKeyIn es (.int (y : Int)) = true :=
      fun es y => hashKeyIn_of_ok es rfl
    -- 区切り j のブロック: 最初のキーを区切りの最後の値に、次の区切りの最初のキーを最初と最後の和に書き換える
    have hblk : ∀ j s (q ct : Nat), s.out = st.out → s.frames = E0 :: st.frames →
        hashGet s.heap ha = some (keyed (stV f K L j) 0 L, d, ct) → j * K < L →
        assocSliceR F K st.heap.length j s.heap (.ref "Array" q) →
        ∃ v' s', Y [.ref "Array" q] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (· = ha) s.heap s'.heap ∧
          s'.out = st.out ∧ s'.frames = E0 :: st.frames ∧
          hashGet s'.heap ha = some (keyed (stV f K L (j + 1)) 0 L, d, ct) := by
      intro j s q ct ho hfr hgs hjL hR
      have hℓ : 0 < min K (F.length - j * K) := by simp -implicitDefEqProofs only [F, keyed_length]; omega
      obtain ⟨q', ps, p0, p1, hvq, hqg, hw0, hw1, hjt, hp0g, hp1g⟩ := assocSliceR_ends hR hℓ
      injection hvq with _ hq
      subst hq
      simp -implicitDefEqProofs only [F, keyed_length] at hjt hp0g hp1g
      rw [keyed_getElem] at hp0g
      rw [keyed_getElem] at hp1g
      dsimp only at hp0g hp1g
      have hlast : j * K + (min K (L - j * K) - 1) = min (j * K + K) L - 1 := by omega
      rw [hlast] at hp1g
      have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
      subst hY
      rw [yieldBlkO_cons hfr]
      have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = E0.set "s" (.ref "Array" q) := by
        simp [yieldArgs, bindParams]
      let Es := E0.set "s" (.ref "Array" q)
      have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, E0, Env.set, Env.lookup]
      simp -implicitDefEqProofs only [hbind, show E0.set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, hls, bindO_ok,
        lit_run (fits_zero' c.mode), dispatch_array]
      rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
      simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
      rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      let Ex := Es.set "x" (Value.int ((j * K : Nat) : Int))
      have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
      have hlx : Ex.lookup "x" = .int ((j * K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
      have hls' : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
      have hlk' : Ex.lookup "k" = .int K := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
      simp -implicitDefEqProofs only [show Es.set "x" (Value.int ((j * K : Nat) : Int)) = Ex from rfl, hlh', hlx, hls', bindO_ok,
        lit_run hneg, dispatch_array]
      rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
      simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
      rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp1g, arrIndex_pair_one]
      simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
      rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _ (j * K))
        (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
      -- 読み終えた組 j * K の書き換えのあと
      let P := min (j * K + K) L - 1
      let es1 := hashInsert (keyed (stV f K L j) 0 L) (Value.int ((j * K : Nat) : Int)) (.int (gv f K P))
      have hes1 : es1 = keyed (fun y => if y = j * K then Value.int (gv f K P) else stV f K L j y) 0 L := by
        simp -implicitDefEqProofs only [es1]
        rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
          ite_eq_left (show 0 ≤ j * K ∧ j * K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
      let H1 := s.heap.set ha (HeapObj.hash es1 d ct)
      have hg1 : hashGet H1 ha = some (es1, d, ct) := by simp [H1, hashGet, hsl]
      have hsl1 : ha < H1.length := by simp [H1, hsl]
      have hqg1 : arrGet H1 q = some ps := by rw [arrGet_set_ne (ne_of_arrGet_hashGet hqg hgs)]; exact hqg
      have hp0g1 : arrGet H1 p0 = some [.int ((j * K : Nat) : Int), .int (gv f K (j * K))] := by
        rw [arrGet_set_ne (ne_of_arrGet_hashGet hp0g hgs)]; exact hp0g
      have hp1g1 : arrGet H1 p1 = some [.int ((P : Nat) : Int), .int (gv f K P)] := by
        rw [arrGet_set_ne (ne_of_arrGet_hashGet hp1g hgs)]; exact hp1g
      have hfx : Fits c.mode (((j * K : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
      have hx1 : ((j * K : Nat) : Int) + (K : Int) = ((j * K + K : Nat) : Int) := by omega
      simp -implicitDefEqProofs only [hlx, hlk']
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfx, hx1]
      simp -implicitDefEqProofs only [liftE, bindO_ok, hlh', dispatch_hash]
      rw [hash_key (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) hg1 (hkin _ _)]
      simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, hes1, keyed_lookup]
      have hres : restoreVars E0 ["s", "x"] Ex = E0 := by
        simp [restoreVars, Ex, Es, E0, Env.set, List.filter, List.lookup]
      by_cases hlt : j * K + K < L
      · simp -implicitDefEqProofs only [show 0 ≤ j * K + K ∧ j * K + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
          RubyM.bind_run, var_run, hlh', hlx, hlk', bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfx, hx1]
        simp -implicitDefEqProofs only [liftE, bindO_ok, hls', lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hqg1]
        simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hp0g1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hls', lit_run hneg, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hqg1]
        simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hp1g1, arrIndex_pair_one]
        have hmod : (j * K + K) % K = 0 := by rw [← Nat.succ_mul]; exact Nat.mul_mod_left _ _
        have hsum : gv f K (j * K) + gv f K P = gv f K (j * K + K) := by
          rw [gv_ge f K (j * K + K) hK (by omega) hmod, show j * K + K - K = j * K by omega,
            show P = j * K + K - 1 by simp -implicitDefEqProofs only [P]; omega]
        have hfs : Fits c.mode (gv f K (j * K) + gv f K P) := hsum ▸ hg (j * K + K) hlt
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs, hsum]
        simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_hash]
        rw [hash_set_existing (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) hg1 (hkin _ _)
          (by rw [hes1, hashLookup_int, keyed_lookup]; simp; omega)]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, ?_, ho, ?_, ?_⟩
        · exact HeapUpd.trans (HeapUpd.set (W := (· = ha)) rfl _) (HeapUpd.set (W := (· = ha)) rfl _)
        · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · have hins : hashInsert es1 (Value.int ((j * K + K : Nat) : Int)) (.int (gv f K (j * K + K))) =
              keyed (stV f K L (j + 1)) 0 L := by
            rw [hes1, hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ j * K + K ∧ j * K + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            apply keyed_congr
            intro y _ _
            by_cases hy : y = j * K + K
            · rw [ite_eq_left hy, hy, stV_next _ _ _ _ hK]
            · rw [ite_eq_right hy]; exact stV_mid f K L j y hK hy
          simp -implicitDefEqProofs only [St.setHeap]
          rw [hins]
          simp [hashGet, hsl1]
      · simp -implicitDefEqProofs only [show ¬ (0 ≤ j * K + K ∧ j * K + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
          Bool.false_eq_true, RubyM.pure_run]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · have hsame : es1 = keyed (stV f K L (j + 1)) 0 L := by
            rw [hes1]
            apply keyed_congr
            intro y _ hy
            exact stV_mid f K L j y hK (by omega)
          rw [← hsame]
          exact hg1
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mutL (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := F) (N := K) (n := n0)
      sbMs_nodef hK (by omega) (by simp -implicitDefEqProofs only [F, keyed_length]; exact hn0) (by simp [F]; omega) (by simp [F])
      hal (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J (fun _ _ => False) (fun _ _ => False)
      (HeapUpd.refl _ _) hh (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, hashGet_append_left h.2.2⟩)
      ⟨rfl, rfl, by rw [stV_zero, ite_eq_left (Nat.zero_le _)]; simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, hgs⟩
        refine ⟨_, _, _, hgs, by simp [F, keyed_length], ?_⟩
        simp -implicitDefEqProofs only [F, keyed_length] at hi
        have hiK : i / n0 = i / K := by
          rcases hn0c with ⟨rfl, -⟩ | ⟨rfl, -, h2⟩
          · rfl
          · rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt (by omega)]
        rw [keyed_getElem? _ _ _ hi, keyed_getElem, hiK, stV_read f K L i hK])
      (by
        intro j hj s v ⟨ho, hfr, hgs⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hj
        obtain ⟨q, -, hv, -⟩ := id hR
        subst hv
        obtain ⟨hjL, hjn⟩ := hdivL j hj
        have hRK : assocSliceR F K st.heap.length j s.heap (.ref "Array" q) := by
          obtain ⟨q', ps, hv, hq, hg, hl, hp⟩ := hR
          refine ⟨q', ps, hv, hq, hg, ?_, ?_⟩
          · have hFL : F.length = L := by simp [F]
            rw [hl, hFL]
            rcases hn0c with ⟨h1, -⟩ | ⟨h1, -, h2⟩
            · rw [h1]
            · have hj0 : j = 0 := by rw [h1, Nat.div_self (by omega)] at hj; omega
              subst hj0
              simp -implicitDefEqProofs only [h1, hFL, Nat.zero_mul, Nat.sub_zero]; omega
          · intro t ht; rw [← hjn]; exact hp t ht
        rw [ite_eq_left (show j ≤ L / n0 by omega)] at hgs
        obtain ⟨v', s'', hy, he, hu, ho', hfr', hg'⟩ := hblk j s q (m + 1) ho hfr hgs hjL hRK
        left
        refine ⟨_, _, hy, he, hu, ho', hfr', ?_⟩
        rw [ite_eq_left (show j + 1 ≤ L / n0 by omega)]
        exact hg')
      (by
        intro hpos s v ⟨ho, hfr, hgs⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hpos hgs ⊢
        -- 満ちていない区切りがあるのは幅が K のときだけ（幅が L なら L % L = 0）
        have hnK : n0 = K := by
          rcases hn0c with ⟨h, -⟩ | ⟨rfl, -, -⟩
          · exact h
          · rw [Nat.mod_self] at hpos; omega
        clear hn0; subst n0
        rw [ite_eq_left (Nat.le_refl _)] at hgs
        have hjL : L / K * K < L := by omega
        have hFL : F.length = L := by simp [F]
        rw [hFL] at hR
        rw [hashIterSet_heap (heap_of_hashGet hgs)] at hR ⊢
        obtain ⟨q, -, hv, -⟩ := id hR
        subst hv
        have hsl := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hg0 : hashGet (s.heap.set ha (.hash (keyed (stV f K L (L / K)) 0 L) d (m + 1 - 1))) ha =
            some (keyed (stV f K L (L / K)) 0 L, d, m) := by simp [hashGet, hsl]
        obtain ⟨v', s'', hy, he, -, ho', hfr', hg'⟩ :=
          hblk (L / K) { s with heap := s.heap.set ha (.hash (keyed (stV f K L (L / K)) 0 L) d (m + 1 - 1)) } q m
            ho hfr hg0 hjL hR
        left
        refine ⟨_, _, hy, he, ho', hfr', ?_⟩
        rw [ite_eq_right (show ¬ (L / K + 1 ≤ L / K) by omega)]
        exact hg')
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨v', s1, rfl, -, hdiv, hndiv⟩ | ⟨e, s1, rfl, hf, -⟩ | ⟨e, s1, rfl, hf, -⟩
    · by_cases hz : L % n0 = 0
      · obtain ⟨⟨ho, hfr, hg1⟩, rfl⟩ := hdiv hz
        rw [ite_eq_left (Nat.le_refl _)] at hg1
        rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
        have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
        erw [hcb]
        have hs1 : ha < s1.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        have hfin : L ≤ L / n0 * K := by
          rcases hn0c with ⟨rfl, -⟩ | ⟨rfl, h0, h2⟩
          · omega
          · rw [Nat.div_self h0]; omega
        let Hf : Heap := s1.heap.set ha (HeapObj.hash (keyed (stV f K L (L / n0)) 0 L) d (m + 1 - 1))
        refine ⟨St.mk E0 s1.out Hf st.frames, ?_, ho, ?_⟩
        · simp [bindO, E0, Env.lookup, List.lookup, Hf]
        · simp [Hf, hashGet, hs1, stV_fin f K L (L / n0) hK hfin]
      · have hnK : n0 = K := by
          rcases hn0c with ⟨h, -⟩ | ⟨rfl, -, -⟩
          · exact h
          · rw [Nat.mod_self] at hz; omega
        clear hn0; subst n0
        obtain ⟨⟨ho, hfr, hg1⟩, rfl⟩ := hndiv (by omega)
        rw [ite_eq_right (show ¬ (L / K + 1 ≤ L / K) by omega)] at hg1
        have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
        erw [hcb]
        refine ⟨St.mk E0 s1.out s1.heap st.frames, ?_, ho, ?_⟩
        · simp [bindO, E0, Env.lookup, List.lookup]
        · rw [← stV_fin f K L (L / K + 1) hK (by rw [Nat.succ_mul]; omega)]
          exact hg1
    · exact hf.elim
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceBoth.«slice_both») rfl rfl hb, ho, hag⟩

/-- `slice_both_call_all` の `K ≤ L` の場合（もとの主張。`K < 2^62` は `K ≤ L < 2^62` から従う）。 -/
theorem slice_both_call (kk ha : Nat) (f : Nat → Int) (L : Nat) (d : Value) (m K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (f j)) 0 L, d, m)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : L < 2 ^ 62) (hg : ∀ j, j < L → Fits c.mode (gv f K j)) (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_both" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (finV f K L) 0 L, d, m) :=
  slice_both_call_all kk ha f L d m K c st hh hK (by omega) hL hg hfuel

/-- `K > L` の場合: 区切りは1つで、最初のキー `0` が最後の値 `f (L - 1)` になり、ほかは変わらない。 -/
theorem slice_both_call_short (kk ha : Nat) (f : Nat → Int) (L : Nat) (d : Value) (m K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (f j)) 0 L, d, m)) (hLK : L < K) (hK62 : K < 2 ^ 62)
    (hg : ∀ j, j < L → Fits c.mode (f j)) (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_both" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (fun j => .int (if j = 0 then f (L - 1) else f j)) 0 L, d, m) := by
  have hgv : ∀ j, j < L → gv f K j = f j := fun j hj => gv_of f K j (.inl (by omega))
  obtain ⟨st', h1, h2, h3⟩ := slice_both_call_all kk ha f L d m K c st hh (by omega) hK62 (by omega)
    (fun j hj => hgv j hj ▸ hg j hj) hfuel
  refine ⟨st', h1, h2, ?_⟩
  rw [h3]
  congr 2
  apply keyed_congr
  intro x _ hx
  simp -implicitDefEqProofs only [finV]
  by_cases h0 : x = 0
  · subst h0
    rw [ite_eq_left (Nat.zero_mod _), ite_eq_left rfl, hgv _ (by omega), show min (0 + K) L - 1 = L - 1 by omega]
  · rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; exact h0), ite_eq_right h0, hgv _ (by omega)]


end SpinelSem.Specs.HashSliceBoth
