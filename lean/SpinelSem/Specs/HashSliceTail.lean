import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceTail
import SpinelSem.HashSliceMutLemmas
import SpinelSem.Specs.HashConsRewrite

/-!
# tests/programs/hash_slice_tail.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceTail.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceTail.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceTail.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceTail

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_tail.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceTail.program =
      { stdout := "{0 => 5, 1 => 7, 2 => 5, 3 => 0, 4 => 5, 6 => 1}\n{0 => 5, 1 => 7, 2 => 9, 3 => 5, 4 => 1, 5 => 2, 6 => 5, 9 => 1}\n{0 => 1, 1 => 2, 2 => 1, 3 => 4}\n{0 => 1}\n:runtime_error\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_congr keyed_lookup keyed_update hash_set_existing)

/-- hash_slice_tail.rb のメソッド表。 -/
def stMs : Methods := [HashSliceTail.«slice_tail»]

theorem stMs_nodef : NoDef stMs "Hash#each_slice&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem keyed_getElem (g : Nat → Value) (L i : Nat) (hi : i < (keyed g 0 L).length) : (keyed g 0 L)[i] = (.int i, g i) := by
  simp [keyed]

/-!
### 満ちた区切りで次の区切りの値を書き換え、最後の区切りで新しいキーを足す

`slice_tail(h, k)` は `h.each_slice(k)` のブロックで `x = s[0][0] + k` とし、区切りが満ちていなければ `h[x] = s.length`、満ちていて
`h.key?(x)` なら `h[x] = s[0][1]`。キーが `0, 1, …, L - 1` の Hash（`k ≤ L`）で、`j` 番目の区切りは `(j + 1) * k` 番目の組の値を
`j * k` 番目の組の値に書き換え、その組は次の区切りで読む（`hash_each_slice_mut`）。なので `j` 個の区切りを渡したあと、`k` の倍数で
`j * k` 以下のキーの値はみな最初の値 `f 0` になっている（`stg`）。満ちていない最後の区切りは `each` が終わってから渡るので、
新しいキー `(L / k + 1) * k` を足せる（`tailPair`）。
-/

/-- `j` 個の区切りを渡したあとの値: `K` の倍数で `K * j` 以下のキーは最初の値 `f 0`、ほかは元の値。 -/
def stg (f : Nat → Value) (K j x : Nat) : Value := if x % K = 0 ∧ x / K ≤ j then f 0 else f x

/-- 回し終えたあとの値: `K` の倍数のキーは最初の値 `f 0`、ほかは元の値。 -/
def headV (f : Nat → Value) (K x : Nat) : Value := if x % K = 0 then f 0 else f x

/-- 満ちていない最後の区切りが足す組（割り切れれば何も足さない）。 -/
def tailPair (K L : Nat) : List (Value × Value) :=
  if L % K = 0 then [] else [(.int ((L / K * K + K : Nat) : Int), .int ((L % K : Nat) : Int))]

theorem stg_zero (f : Nat → Value) (K L : Nat) : keyed (stg f K 0) 0 L = keyed f 0 L :=
  keyed_congr (fun y _ _ => by
    unfold stg
    by_cases h : y % K = 0 ∧ y / K ≤ 0
    · rw [ite_eq_left h]
      have h1 := Nat.div_add_mod y K
      have h2 : y / K = 0 := Nat.le_zero.1 h.2
      rw [h2, h.1] at h1
      simp at h1
      rw [← h1]
    · rw [ite_eq_right h])

theorem stg_last (f : Nat → Value) (K L : Nat) : keyed (stg f K (L / K)) 0 L = keyed (headV f K) 0 L :=
  keyed_congr (fun y _ hy => by
    unfold stg headV
    by_cases h : y % K = 0
    · rw [ite_eq_left ⟨h, Nat.div_le_div_right (by omega)⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h])

/-- 次の区切りの最初のキー `x = j * K + K` の値を `f 0` に書き換えると、`j + 1` 個の区切りを渡したあとの値になる。 -/
theorem stg_set (f : Nat → Value) (K L j : Nat) (hK : 0 < K) :
    keyed (fun y => if y = j * K + K then f 0 else stg f K j y) 0 L = keyed (stg f K (j + 1)) 0 L :=
  keyed_congr (fun y _ _ => by
    have hx : j * K + K = (j + 1) * K := by rw [Nat.succ_mul]
    by_cases hy : y = j * K + K
    · rw [ite_eq_left hy]
      unfold stg
      rw [hy, hx, Nat.mul_mod_left, Nat.mul_div_cancel _ hK, ite_eq_left ⟨rfl, Nat.le_refl _⟩]
    · rw [ite_eq_right hy]
      unfold stg
      by_cases h : y % K = 0 ∧ y / K ≤ j
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨h1, h2⟩
        have h3 : y / K ≠ j + 1 := by
          intro he
          have h4 := Nat.div_add_mod y K
          rw [he, h1, Nat.mul_comm] at h4
          omega
        exact h ⟨h1, by omega⟩)

/-- 次の区切りの最初のキー `j * K + K` が `L` 以上なら、`j + 1` 個の区切りを渡したあとの値は変わらない。 -/
theorem stg_same (f : Nat → Value) (K L j : Nat) (hx : L ≤ j * K + K) :
    keyed (stg f K (j + 1)) 0 L = keyed (stg f K j) 0 L :=
  keyed_congr (fun y _ hy => by
    unfold stg
    by_cases h : y % K = 0 ∧ y / K ≤ j
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2⟩
      have h3 : y / K ≠ j + 1 := by
        intro he
        have h4 := Nat.div_add_mod y K
        rw [he, h1, Nat.mul_comm] at h4
        rw [Nat.succ_mul] at h4
        omega
      exact h ⟨h1, by omega⟩)

/-- **`slice_tail` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が `f j`（`keyed f 0 L`）、既定値 `d`、
回している `each` がない（数が 0）とき、`slice_tail(h, K)`（`0 < K ≤ L`）は Hash の `K` の倍数のキーの値を最初の値 `f 0` に書き換え
（`headV`）、`L` が `K` で割り切れなければ新しいキー `(L / K + 1) * K` に `L % K` を足して（`tailPair`）、その Hash を返す。
出力と既定値は変えない。前提は、`2 * L < 2^62`（キーの計算が Integer に収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem slice_tail_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table stMs (kk + 4) "slice_tail" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (headV f K) 0 L ++ tailPair K L, d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table stMs (kk + 3)) HashSliceTail.«slice_tail».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ha), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (keyed (headV f K) 0 L ++ tailPair K L, d, 0) := by
    rw [HashSliceTail.Code.«slice_tail_eq»]
    simp only [HashSliceTail.Code.«slice_tail», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun j s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (j ≤ L / K → hashGet s.heap ha = some (keyed (stg f K j) 0 L, d, 1)) ∧
      (L / K < j → hashGet s.heap ha = some (keyed (headV f K) 0 L ++ tailPair K L, d, 0))
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mut (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := keyed (headV f K) 0 L) (N := K) (n := K)
      stMs_nodef hK hK' (by rw [keyed_length]; split <;> omega) (by simp; omega) (by simp) hal (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J (fun _ _ => False)
      (HeapUpd.refl _ _) hh (fun i s e h => h)
      (fun i s t h => ⟨h.1, h.2.1, fun hj => hashGet_append_left (h.2.2.1 hj), fun hj => hashGet_append_left (h.2.2.2 hj)⟩)
      ⟨rfl, rfl, fun _ => by rw [stg_zero f K L]; simp [hashGet, hal], fun h => (Nat.not_lt_zero _ h).elim⟩
      (by
        intro i hi s ⟨_, _, hg, _⟩
        simp only [keyed_length] at hi
        refine ⟨_, _, _, hg (Nat.div_le_div_right (by omega)), by simp [keyed_length], ?_⟩
        rw [keyed_getElem? _ _ _ hi, keyed_getElem]
        unfold stg headV
        by_cases h : i % K = 0
        · rw [ite_eq_left ⟨h, Nat.le_refl _⟩, ite_eq_left h]
        · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h])
      (by
        intro j hj s v ⟨ho, hfr, hgs, _⟩ _ hR
        simp only [keyed_length] at hj
        have hjK : j * K + K ≤ L := by
          have h1 := (Nat.le_div_iff_mul_le hK).1 (show j + 1 ≤ L / K by omega)
          rw [Nat.succ_mul] at h1; exact h1
        have hg := hgs (by omega)
        obtain ⟨q, ps, p0, hvq, hqg, hw0, hjt, hp0g⟩ := assocSliceR_at (t := 0) hR (by simp; omega)
        obtain ⟨q, ps', hv', -, hg', hl', -⟩ := hR
        rw [hvq] at hv'
        injection hv' with _ hq
        subst hq hvq
        rw [hg'] at hqg
        injection hqg with hps
        subst hps
        replace hw0 : arrIndex ps' (0 : Int) = .ref "Array" p0 := by simpa using hw0
        simp only [keyed_length, Nat.add_zero] at hl' hjt hp0g
        rw [keyed_getElem] at hp0g
        have hlen : ps'.length = K := by rw [hl']; omega
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = E0.set "s" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Es := E0.set "s" (.ref "Array" q)
        have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, E0, Env.set, Env.lookup]
        have hlk' : Es.lookup "k" = .int K := by simp [Es, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((((j * K) : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [hbind, show E0.set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, hls, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp only [liftE, bindO_ok, assign_run]
        let Ex := Es.set "x" (Value.int (((j * K) + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int (((j * K) + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hls' : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars E0 ["s", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Es, E0, Env.set, List.filter, List.lookup]
        have hlenr : arraySendO c.mode q "length" [] { env := Ex, out := s.out, heap := s.heap, frames := st.frames } =
            (.ok (.int (ps'.length : Int)), { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) := by
          simp [arraySendO, hg']
        simp only [show Es.set "x" (Value.int (((j * K) + K : Nat) : Int)) = Ex from rfl, hls', dispatch_array, hlenr, bindO_ok,
          hlk'', hlen]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        simp only [show ¬ ((K : Int) < (K : Int)) by omega, decide_false, Value.truthy, Bool.false_eq_true, ↓reduceIte,
          RubyM.bind_run, var_run, hlh', hlx, bindO_ok, dispatch_hash]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((j * K + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _)]
        simp only [bindO_ok, hashLookup_int, keyed_lookup]
        by_cases hlt : j * K + K < L
        · simp only [show 0 ≤ j * K + K ∧ j * K + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some,
            RubyM.bind_run, var_run, hlh', hlx, hls', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hg']
          simp only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, fun _ => ?_, fun h => absurd h (by omega)⟩
          · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · have hins : hashInsert (keyed (stg f K j) 0 L) (Value.int ((j * K + K : Nat) : Int)) (headV f K (j * K)) =
                keyed (stg f K (j + 1)) 0 L := by
              rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ j * K + K ∧ j * K + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
              rw [show headV f K (j * K) = f 0 by simp [headV]]
              exact stg_set f K L j hK
            simp only [St.setHeap]
            rw [hins]
            simp [hashGet, hsl]
        · simp only [show ¬ (0 ≤ j * K + K ∧ j * K + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, RubyM.pure_run]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, fun _ => ?_, fun h => absurd h (by omega)⟩
          · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [stg_same f K L j (by omega)]
            exact hg)
      (by
        intro hpos s v ⟨ho, hfr, hgs, _⟩ _ hR
        simp only [keyed_length] at hpos ⊢
        have hg0 := hgs (by simp)
        simp only [keyed_length] at hg0 hR
        rw [stg_last] at hg0
        rw [hashIterSet_heap (heap_of_hashGet hg0)] at hR ⊢
        have hdm := Nat.div_add_mod L K
        rw [Nat.mul_comm] at hdm
        obtain ⟨q, ps, p0, hvq, hqg, hw0, hjt, hp0g⟩ := assocSliceR_at (t := 0) hR (by simp; omega)
        obtain ⟨q, ps', hv', -, hg', hl', -⟩ := hR
        rw [hvq] at hv'
        injection hv' with _ hq
        subst hq hvq
        rw [hg'] at hqg
        injection hqg with hps
        subst hps
        replace hw0 : arrIndex ps' (0 : Int) = .ref "Array" p0 := by simpa using hw0
        simp only [keyed_length, Nat.add_zero] at hl' hjt hp0g
        rw [keyed_getElem] at hp0g
        have hmk : L - L / K * K = L % K := by omega
        have hlen : ps'.length = L % K := by
          rw [hl', hmk]; exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt L hK))
        have hsl0 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg0)).1
        generalize hH : s.heap.set ha (.hash (keyed (headV f K) 0 L) d (1 - 1)) = Hs at hg' hp0g ⊢
        have hg : hashGet Hs ha = some (keyed (headV f K) 0 L, d, 0) := by
          rw [← hH]; simp [hashGet, hsl0]
        have hfr' : ({ s with heap := Hs } : St).frames = E0 :: st.frames := hfr
        clear hgs
        subst hY
        rw [yieldBlkO_cons hfr']
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] Hs) = E0.set "s" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Es := E0.set "s" (.ref "Array" q)
        have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, E0, Env.set, Env.lookup]
        have hlk' : Es.lookup "k" = .int K := by simp [Es, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((((L / K * K) : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [hbind, show E0.set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, hls, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp only [liftE, bindO_ok, assign_run]
        let Ex := Es.set "x" (Value.int (((L / K * K) + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int (((L / K * K) + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hls' : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Es, E0, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars E0 ["s", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Es, E0, Env.set, List.filter, List.lookup]
        have hlenr : arraySendO c.mode q "length" [] { env := Ex, out := s.out, heap := Hs, frames := st.frames } =
            (.ok (.int (ps'.length : Int)), { env := Ex, out := s.out, heap := Hs, frames := st.frames }) := by
          simp [arraySendO, hg']
        simp only [show Es.set "x" (Value.int (((L / K * K) + K : Nat) : Int)) = Ex from rfl, hls', dispatch_array, hlenr, bindO_ok,
          hlk'', hlen]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        have hlt' : ((L % K : Nat) : Int) < (K : Int) := by have := Nat.mod_lt L hK; omega
        simp only [hlt', decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlh', hlx, hls', bindO_ok, dispatch_array, hlenr, dispatch_hash]
        rw [hash_set (st := { env := Ex, out := s.out, heap := Hs, frames := st.frames }) hg rfl]
        simp only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, ho, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
        · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · have hins : hashInsert (keyed (headV f K) 0 L) (Value.int ((L / K * K + K : Nat) : Int)) (.int ((L % K : Nat) : Int)) =
              keyed (headV f K) 0 L ++ tailPair K L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_right (show ¬ (0 ≤ L / K * K + K ∧ L / K * K + K < 0 + L) by omega), Option.isSome_none]
            simp [tailPair, show L % K ≠ 0 by omega]
          simp only [St.setHeap]
          rw [hlen, hins]
          rw [← hH]
          simp [hashGet, hsl0])
    simp only [keyed_length] at hcase
    rcases hcase with ⟨v', s1, rfl, -, hdiv, hndiv⟩ | ⟨e, s1, rfl, hf, -⟩
    · by_cases hz : L % K = 0
      · obtain ⟨⟨ho, hfr, hgs, -⟩, rfl⟩ := hdiv hz
        have hg1 := hgs (Nat.le_refl _)
        rw [stg_last] at hg1
        rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
        have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
        erw [hcb]
        have hs1 : ha < s1.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        refine ⟨St.mk E0 s1.out (s1.heap.set ha (.hash (keyed (headV f K) 0 L) d (1 - 1))) st.frames, ?_, ho, ?_⟩
        · simp [bindO, E0, Env.lookup, List.lookup]
        · simp [hashGet, hs1, tailPair, hz]
      · obtain ⟨⟨ho, hfr, -, hgs⟩, rfl⟩ := hndiv (by omega)
        have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
        erw [hcb]
        refine ⟨St.mk E0 s1.out s1.heap st.frames, ?_, ho, hgs (by omega)⟩
        simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceTail.«slice_tail») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashSliceTail
