import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceFullAdd
import SpinelSem.Specs.HashSliceConsInnerAdd
import SpinelSem.Specs.HashSliceTail

/-!
# tests/programs/hash_slice_full_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceFullAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceFullAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceFullAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceFullAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_full_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceFullAdd.program =
      { stdout := ":runtime_error\n{0 => 5, 1 => 7, 2 => 5, 3 => 0, 4 => 5, 5 => 0}\n{0 => 5, 1 => 7, 2 => 5, 3 => 0, 4 => 5, 5 => 0, -1 => 1}\n:done\n{0 => 5, 1 => 7, 2 => 9, 3 => 5, 4 => 1, 5 => 2, 6 => 5, 9 => 5}\n:runtime_error\n:runtime_error\n:runtime_error\n{0 => 4}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update hash_set_existing)
open SpinelSem.Specs.HashSliceTail (stg headV stg_zero stg_last stg_set stg_same keyed_getElem)
open SpinelSem.Specs.HashSliceConsInnerAdd (hash_set_busy runtimeError_catches)

/-- hash_slice_full_add.rb のメソッド表。 -/
def sfMs : Methods := [HashSliceFullAdd.«slice_full_add»]

theorem sfMs_nodef : NoDef sfMs "Hash#each_slice&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 満ちた区切りが新しいキーを足そうとして RuntimeError になる

`slice_full_add(h, k)` は `h.each_slice(k) { |s| h[s[0][0] + k] = s[0][1] }` を `rescue RuntimeError` で囲む。キーが
`0, 1, …, L - 1` の Hash（`k ≤ L`）で、`j` 番目の区切りは次の区切りの最初のキー `(j + 1) * k` に区切りの最初の組の値を書く。
そのキーが既にあれば値の書き換えで、その組は次の区切りで読む（`hash_each_slice_mutL`。値の移り変わりは `slice_tail` と同じ `stg`）。
`L` が `k` で割り切れると、最後の満ちた区切りが書くキー `L` はまだないので、Hash が回っている最中に新しいキーを足すことになり
RuntimeError（`hashIterAddError`）になる。割り切れなければ、満ちていない最後の区切りは `each` が終わってから渡るので、新しいキー
`(L / k + 1) * k` を足せる（`fullTail`）。どちらでも、終わったあとの Hash の「動いている `each` の数」は 0 に戻っている。
-/

/-- 割り切れないときに満ちていない最後の区切りが足す組（割り切れれば何も足さない）。 -/
def fullTail (f : Nat → Value) (K L : Nat) : List (Value × Value) :=
  if L % K = 0 then [] else [(.int ((L / K * K + K : Nat) : Int), f 0)]

/-- `slice_full_add` が返す Symbol の名前。 -/
def fullAddResult (K L : Nat) : String := if L % K = 0 then "runtime_error" else "done"

/-- **`slice_full_add` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が `f j`（`keyed f 0 L`）、既定値 `d`、
回している `each` がない（数が 0）とき、`slice_full_add(h, K)`（`0 < K ≤ L`）は、`L` が `K` で割り切れれば `:runtime_error`
（最後の満ちた区切りがキー `L` を足そうとする）、割り切れなければ `:done` を返す。Hash は `K` の倍数のキーの値が最初の値 `f 0` に
書き換わり（`headV`）、割り切れなければ新しいキー `(L / K + 1) * K` に `f 0` が足される（`fullTail`）。回している `each` の数は 0 に
戻る。出力と既定値は変えない。前提は、`2 * L < 2^62`（キーの計算が Integer に収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem slice_full_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table sfMs (kk + 4) "slice_full_add" [.ref "Hash" ha, .int K] c st = (.ok (.sym (fullAddResult K L)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (headV f K) 0 L ++ fullTail f K L, d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let E1 : Env := [("r", Value.sym "done"), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table sfMs (kk + 3)) HashSliceFullAdd.«slice_full_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.sym (fullAddResult K L)), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (keyed (headV f K) 0 L ++ fullTail f K L, d, 0) := by
    rw [HashSliceFullAdd.Code.«slice_full_add_eq»]
    simp only [HashSliceFullAdd.Code.«slice_full_add», rescueM, RubyM.bind_run, assign_run, symLit_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "r" (.sym "done") = E1 := by
      simp [E1, Env.set]
    simp only [hE1]
    have hlh : E1.lookup "h" = .ref "Hash" ha := by simp [E1, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, Env.lookup, List.lookup]
    simp only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun j s =>
      s.out = st.out ∧ s.frames = E1 :: st.frames ∧ (L % K = 0 → j < L / K) ∧
      (j ≤ L / K → hashGet s.heap ha = some (keyed (stg f K j) 0 L, d, 1)) ∧
      (L / K < j → hashGet s.heap ha = some (keyed (headV f K) 0 L ++ fullTail f K L, d, 0))
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      L % K = 0 ∧ hashGet s.heap ha = some (keyed (headV f K) 0 L, d, 1)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mutL (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := keyed (headV f K) 0 L) (N := K) (n := K)
      sfMs_nodef hK hK' (by rw [keyed_length]; split <;> omega) (by simp; omega) (by simp) hal (fun j hj hja => by omega)
      Y { env := E1, out := st.out, heap := st.heap, frames := E1 :: st.frames } J Q (fun _ _ => False)
      (HeapUpd.refl _ _) hh (fun i s e h => h)
      (fun i s t h => ⟨h.1, h.2.1, h.2.2.1, fun hj => hashGet_append_left (h.2.2.2.1 hj),
        fun hj => hashGet_append_left (h.2.2.2.2 hj)⟩)
      ⟨rfl, rfl, fun _ => Nat.div_pos hKL hK, fun _ => by rw [stg_zero f K L]; simp [hashGet, hal],
        fun h => (Nat.not_lt_zero _ h).elim⟩
      (by
        intro i hi s ⟨_, _, _, hg, _⟩
        simp only [keyed_length] at hi
        refine ⟨_, _, _, hg (Nat.div_le_div_right (by omega)), by simp [keyed_length], ?_⟩
        rw [keyed_getElem? _ _ _ hi, keyed_getElem]
        unfold stg headV
        by_cases h : i % K = 0
        · rw [ite_eq_left ⟨h, Nat.le_refl _⟩, ite_eq_left h]
        · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h])
      (by
        intro j hj s v ⟨ho, hfr, _, hgs, _⟩ _ hR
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
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = E1.set "s" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Es := E1.set "s" (.ref "Array" q)
        have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, E1, Env.set, Env.lookup]
        have hlk' : Es.lookup "k" = .int K := by simp [Es, E1, Env.set, Env.lookup, List.lookup]
        have hlh' : Es.lookup "h" = .ref "Hash" ha := by simp [Es, E1, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars E1 ["s"] Es = E1 := by
          simp [restoreVars, Es, E1, Env.set, List.filter, List.lookup]
        have hfit : Fits c.mode ((((j * K) : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [hbind, show E1.set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, hlh', hls, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp only [liftE, bindO_ok, hls, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, lit_run hone, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
        simp only [bindO_ok, dispatch_hash]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((j * K + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        by_cases hlt : j * K + K < L
        · rw [hash_set_existing (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _) (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, fun hz => ?_, fun _ => ?_,
            fun h => absurd h (by omega)⟩
          · show restoreVars E1 ["s"] Es :: st.frames = E1 :: st.frames
            rw [hres]
          · have h1 := Nat.div_add_mod L K
            rw [hz, Nat.add_zero, Nat.mul_comm] at h1
            exact Nat.lt_of_mul_lt_mul_right (show (j + 1) * K < L / K * K by rw [h1, Nat.succ_mul]; omega)
          · have hins : hashInsert (keyed (stg f K j) 0 L) (Value.int ((j * K + K : Nat) : Int)) (headV f K (j * K)) =
                keyed (stg f K (j + 1)) 0 L := by
              rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ j * K + K ∧ j * K + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
              rw [show headV f K (j * K) = f 0 by simp [headV]]
              exact stg_set f K L j hK
            simp only [St.setHeap]
            rw [hins]
            simp [hashGet, hsl]
        · have hjL : j * K + K = L := by omega
          have hz : L % K = 0 := by rw [← hjL, ← Nat.succ_mul]; exact Nat.mul_mod_left _ _
          have hj1 : j + 1 = L / K := by rw [← hjL, ← Nat.succ_mul, Nat.mul_div_cancel _ hK]
          rw [hash_set_busy (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) hg (by decide) rfl (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp only [hashIterAddError, retToO, handleO_exc, excO_error]
          right; right
          refine ⟨_, _, _, _, rfl, fun _ => ⟨rfl, ho, ?_, hz, ?_⟩⟩
          · show restoreVars E1 ["s"] Es :: st.frames = E1 :: st.frames
            rw [hres]
          · rw [← stg_same f K L j (by omega), hj1, stg_last] at hg
            exact hg)
      (by
        intro hpos s v ⟨ho, hfr, _, hgs, _⟩ _ hR
        simp only [keyed_length] at hpos ⊢
        have hg0 := hgs (by simp)
        simp only [keyed_length] at hg0 hR
        rw [stg_last] at hg0
        rw [hashIterSet_heap (heap_of_hashGet hg0)] at hR ⊢
        have hdm := Nat.div_add_mod L K
        rw [Nat.mul_comm] at hdm
        have hmk := Nat.mod_lt L hK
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
        have hsl0 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg0)).1
        generalize hH : s.heap.set ha (.hash (keyed (headV f K) 0 L) d (1 - 1)) = Hs at hg' hp0g ⊢
        have hg : hashGet Hs ha = some (keyed (headV f K) 0 L, d, 0) := by
          rw [← hH]; simp [hashGet, hsl0]
        have hfr' : ({ s with heap := Hs } : St).frames = E1 :: st.frames := hfr
        clear hgs
        subst hY
        rw [yieldBlkO_cons hfr']
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] Hs) = E1.set "s" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Es := E1.set "s" (.ref "Array" q)
        have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, E1, Env.set, Env.lookup]
        have hlk' : Es.lookup "k" = .int K := by simp [Es, E1, Env.set, Env.lookup, List.lookup]
        have hlh' : Es.lookup "h" = .ref "Hash" ha := by simp [Es, E1, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars E1 ["s"] Es = E1 := by
          simp [restoreVars, Es, E1, Env.set, List.filter, List.lookup]
        have hfit : Fits c.mode ((((L / K * K) : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [hbind, show E1.set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, hlh', hls, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp only [liftE, bindO_ok, hls, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hg']
        simp only [bindO_ok, hw0, lit_run hone, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
        simp only [bindO_ok, dispatch_hash]
        rw [hash_set (st := { env := Es, out := s.out, heap := Hs, frames := st.frames }) hg rfl]
        simp only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, ho, ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ?_⟩
        · show restoreVars E1 ["s"] Es :: st.frames = E1 :: st.frames
          rw [hres]
        · have hins : hashInsert (keyed (headV f K) 0 L) (Value.int ((L / K * K + K : Nat) : Int)) (headV f K (L / K * K)) =
              keyed (headV f K) 0 L ++ fullTail f K L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_right (show ¬ (0 ≤ L / K * K + K ∧ L / K * K + K < 0 + L) by omega), Option.isSome_none]
            simp [fullTail, headV, show L % K ≠ 0 by omega]
          simp only [St.setHeap]
          rw [hins, ← hH]
          simp [hashGet, hsl0])
    simp only [keyed_length] at hcase
    rcases hcase with ⟨v', s1, rfl, -, hdiv, hndiv⟩ | ⟨e, s1, rfl, ⟨rfl, ho, hfr, hz, hg1⟩, rfl⟩ | ⟨e, s1, -, hf, -⟩
    · by_cases hz : L % K = 0
      · obtain ⟨⟨-, -, hlt, -, -⟩, -⟩ := hdiv hz
        exact absurd (hlt hz) (Nat.lt_irrefl _)
      · obtain ⟨⟨ho, hfr, -, -, hgs⟩, rfl⟩ := hndiv (by omega)
        have hcb := callBlockO_ok (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun hfr
        erw [hcb]
        refine ⟨St.mk E1 s1.out s1.heap st.frames, ?_, ho, hgs (by omega)⟩
        simp [bindO, rescueO, fullAddResult, hz, E1, Env.lookup, List.lookup]
    · rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
      simp only [hashIterAddError] at hrun
      have hcb := callBlockO_exc (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, runtimeError_catches]
      simp only [show ("RuntimeError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM]
      have hs1 : ha < s1.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      refine ⟨St.mk (E1.set "r" (.sym "runtime_error")) s1.out (s1.heap.set ha (.hash (keyed (headV f K) 0 L) d (1 - 1)))
        st.frames, ?_, ho, ?_⟩
      · simp [fullAddResult, hz, E1, Env.set, Env.lookup, List.filter, RubyM.bind_run, symLit_run, assign_run, bindO]
      · simp [hashGet, hs1, fullTail, hz]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceFullAdd.«slice_full_add») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashSliceFullAdd
