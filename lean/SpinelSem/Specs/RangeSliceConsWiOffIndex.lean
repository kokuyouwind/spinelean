import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeSliceConsWiOffIndex
import SpinelSem.Specs.ArrRangeSliceConsWiOff

/-!
# tests/programs/range_slice_cons_wi_off_index.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeSliceConsWiOffIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeSliceConsWiOffIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeSliceConsWiOffIndex.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeSliceConsWiOffIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_slice_cons_wi_off_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeSliceConsWiOffIndex.program =
      { stdout := "1\nnil\nnil\n3\nnil\nnil\n0\nnil\nnil\n2\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (wiR_get)

/-- range_slice_cons_wi_off_index.rb のメソッド表。 -/
def wfiMs : Methods := [RangeSliceConsWiOffIndex.«range_cons_wio_index», RangeSliceConsWiOffIndex.«range_slice_wio_index»,
  RangeSliceConsWiOffIndex.«range_cons_ewi_index», RangeSliceConsWiOffIndex.«range_slice_ewi_index»]

theorem wfiMs_free : EnumrFree wfiMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wfiMs_nodef (f : String)
    (hf : f ∈ ["Range#each_cons", "Range#each_slice", "Range#each_cons&", "Range#each_slice&", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#each_with_index", "Enumerator#%each_pack&", "Enumerator#find_index&"]) :
    NoDef wfiMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Range の `each_cons(n).with_index(off)` の `find_index` を利用者の `break` で抜ける

`range_cons_wio_index(lo, hi, n, o, t, u)` は `(lo..hi).each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }`。
Range の `each_cons(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE`）を
`enumr_find_index_twoTXB` に重ねる。ブロックが見る番号は `o + i` だが、`find_index` が返すのは 0 から数えた位置 `i`。
-/

/-- **`range_cons_wio_index` の仕様**: `range_cons_wio_index(lo, hi, n, o, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
`o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓（`i` 番目の窓の先頭は `lo + i`）に出会う前に番号 `o + i` が `u` 以上の
窓に出会えば位置 `i` を、先に先頭が `t` より大きい窓に出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数と、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem range_cons_wio_index_call (kk : Nat) (lo hi n o t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (o + j))
    (hfitI : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wfiMs (kk + 8) "range_cons_wio_index" [.int lo, .int hi, .int n, .int o, .int t, .int u] c st =
      (.ok (breakIdxVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + (j : Int) > t))
        (fun j => decide (o + (j : Int) ≥ u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  let brk : Nat → Bool := fun j => decide (lo + (j : Int) > t)
  let hit : Nat → Bool := fun j => decide (o + (j : Int) ≥ u)
  have hb : ∃ S2, denote (table wfiMs (kk + 7)) RangeSliceConsWiOffIndex.«range_cons_wio_index».body c
        { st with env := ["lo", "hi", "n", "o", "t", "u"].zip [Value.int lo, .int hi, .int K, .int o, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsWiOffIndex.Code.«range_cons_wio_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [RangeSliceConsWiOffIndex.Code.«range_cons_wio_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := wfiMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfiMs_free (wfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wfiMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wfiMs_free (wfiMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := o) (c := c) (h := H2)
        wfiMs_free (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wfiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfitI j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ,
            by simp [brk, hgt]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, by simp [brk, hgt], ?_⟩
            exact Decidable.byContradiction fun hc => by
              simp [hit] at hc; simp [show ¬ u ≤ o + (i : Int) by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ o + (j : Int) ≥ u := fun hc => by simp [hc] at ht
              simp [brk, hit]
              omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hgt heq]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hgt]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsWiOffIndex.«range_cons_wio_index») rfl rfl hb, ho⟩


/-!
### Range の `each_slice(n).with_index(off)` の `find_index` を利用者の `break` で抜ける

`range_slice_wio_index(lo, hi, n, o, t, u)` は `(lo..hi).each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] >= u }`。
Range の `each_slice(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`range_slice_wi_chunkStopsE`）を
`enumr_find_index_twoTXB` に重ねる。`i` 番目の区切りの先頭は `sliceHead lo n i`（`lo + i * n`）。
-/

/-- **`range_slice_wio_index` の仕様**: `range_slice_wio_index(lo, hi, n, o, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに
区切って `o` から数えた番号と組にして先頭から見て、番号 `o + i` が `t` より大きくなる前に先頭が `u` 以上の区切り（`i` 番目）に出会えば
位置 `i` を、先に番号が `t` より大きくなれば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数と、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem range_slice_wio_index_call (kk : Nat) (lo hi n o t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (o + j))
    (hfitI : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wfiMs (kk + 8) "range_slice_wio_index" [.int lo, .int hi, .int n, .int o, .int t, .int u] c st =
      (.ok (breakIdxVal (sliceLen (rangeLen lo hi false) n.toNat) (fun j => decide (o + (j : Int) > t))
        (fun j => decide (sliceHead lo n.toNat j ≥ u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := sliceLen L K
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  let brk : Nat → Bool := fun j => decide (o + (j : Int) > t)
  let hit : Nat → Bool := fun j => decide (sliceHead lo K j ≥ u)
  have hb : ∃ S2, denote (table wfiMs (kk + 7)) RangeSliceConsWiOffIndex.«range_slice_wio_index».body c
        { st with env := ["lo", "hi", "n", "o", "t", "u"].zip [Value.int lo, .int hi, .int K, .int o, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsWiOffIndex.Code.«range_slice_wio_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [RangeSliceConsWiOffIndex.Code.«range_slice_wio_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := wfiMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfiMs_free (wfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wfiMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wfiMs_free (wfiMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := o) (c := c) (h := H2)
        wfiMs_free (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wfiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfitI j (Nat.le_trans hj (sliceLen_le hK)))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i * K < L := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_range_zero (lo := lo) (hi := hi) hK hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : o + (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ,
            by simp [brk, hgt]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, by simp [brk, hgt], ?_⟩
            exact Decidable.byContradiction fun hc => by
              simp [hit] at hc; simp [show ¬ u ≤ sliceHead lo K i by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ sliceHead lo K j ≥ u := fun hc => by simp [hc] at ht
              simp [brk, hit]
              omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hgt heq]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hgt]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsWiOffIndex.«range_slice_wio_index») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(n).each_with_index` の `find_index` を利用者の `break` で抜ける

`range_cons_ewi_index(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }`。
Range の `each_cons(n)` の Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE` の
`off = 0`）を `enumr_find_index_twoTXB` に重ねる。
-/

/-- **`range_cons_ewi_index` の仕様**: `range_cons_ewi_index(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
0 から数えた番号と組にして先頭から見て、番号が `t` より大きくなる前に先頭 `lo + i` が `u` の窓（`i` 番目）に出会えば位置 `i` を、
先に番号が `t` より大きくなれば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_cons_ewi_index_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wfiMs (kk + 8) "range_cons_ewi_index" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakIdxVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide ((j : Int) > t))
        (fun j => decide (lo + (j : Int) = u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  let brk : Nat → Bool := fun j => decide ((j : Int) > t)
  let hit : Nat → Bool := fun j => decide (lo + (j : Int) = u)
  have hb : ∃ S2, denote (table wfiMs (kk + 7)) RangeSliceConsWiOffIndex.«range_cons_ewi_index».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsWiOffIndex.Code.«range_cons_ewi_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [RangeSliceConsWiOffIndex.Code.«range_cons_ewi_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := wfiMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfiMs_free (wfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := wfiMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfiMs_free (wfiMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wfiMs_free (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wfiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ,
            by simp [brk, hgt]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, by simp [brk, hgt], ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hit] at hc; simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ lo + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [brk, hit]
              omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hgt heq]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hgt]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsWiOffIndex.«range_cons_ewi_index») rfl rfl hb, ho⟩

/-!
### Range の `each_slice(n).each_with_index` の `find_index` を利用者の `break` で抜ける

`range_slice_ewi_index(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }`。
Range の `each_slice(n)` の Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`range_slice_wi_chunkStopsE` の
`off = 0`）を `enumr_find_index_twoTXB` に重ねる。
-/

/-- **`range_slice_ewi_index` の仕様**: `range_slice_ewi_index(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに
区切って 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りに出会う前に番号が `u` の区切り（`u` 番目）に出会えば
位置 `u` を、先に先頭が `t` より大きい区切りに出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_slice_ewi_index_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wfiMs (kk + 8) "range_slice_ewi_index" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakIdxVal (sliceLen (rangeLen lo hi false) n.toNat) (fun j => decide (sliceHead lo n.toNat j > t))
        (fun j => decide ((j : Int) = u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := sliceLen L K
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  let brk : Nat → Bool := fun j => decide (sliceHead lo K j > t)
  let hit : Nat → Bool := fun j => decide ((j : Int) = u)
  have hb : ∃ S2, denote (table wfiMs (kk + 7)) RangeSliceConsWiOffIndex.«range_slice_ewi_index».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsWiOffIndex.Code.«range_slice_ewi_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [RangeSliceConsWiOffIndex.Code.«range_slice_ewi_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := wfiMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfiMs_free (wfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := wfiMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfiMs_free (wfiMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wfiMs_free (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) (wfiMs_nodef _ (by simp)) id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wfiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK)))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i * K < L := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_range_zero (lo := lo) (hi := hi) hK hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : sliceHead lo K i > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ,
            by simp [brk, hgt]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, by simp [brk, hgt], ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hit] at hc; simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ (j : Int) = u := fun hc => by simp [hc] at ht
              simp [brk, hit]
              omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hgt heq]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hgt]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsWiOffIndex.«range_slice_ewi_index») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeSliceConsWiOffIndex
