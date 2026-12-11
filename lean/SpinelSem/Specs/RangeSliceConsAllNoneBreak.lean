import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeSliceConsAllNoneBreak
import SpinelSem.RangeSliceConsEnumrLemmas
import SpinelSem.EnumrOnePredUniqLemmas
import SpinelSem.Specs.EnumrAllNoneBreak

/-!
# tests/programs/range_slice_cons_all_none_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeSliceConsAllNoneBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeSliceConsAllNoneBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeSliceConsAllNoneBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeSliceConsAllNoneBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_slice_cons_all_none_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeSliceConsAllNoneBreak.program =
      { stdout := "true\nfalse\n7\nfalse\ntrue\nfalse\ntrue\nfalse\nnil\nfalse\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal firstStopVal firstStopVal_of_none firstStopVal_of_some)

/-- range_slice_cons_all_none_break.rb のメソッド表。 -/
def rscMs : Methods := [RangeSliceConsAllNoneBreak.«range_slice_all_ne», RangeSliceConsAllNoneBreak.«range_cons_none_eq»]

theorem rscMs_free : EnumrFree rscMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rscMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Range#each_slice", "Range#each_cons", "Range#each_slice&",
      "Range#each_cons&", "Enumerator#%each_pack&"]) :
    NoDef rscMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Range `lo..hi` を `K` 個ずつに区切った `j` 番目の区切りの先頭。 -/
def sliceHead (lo : Int) (K j : Nat) : Int := lo + (j * K : Nat)

/-- Range `lo..hi` を `K` 個ずつに区切った `i` 番目の区切り（`i * K` が要素の数より小さい）の先頭は `lo + i * K`。 -/
theorem arrIndex_sliceAt_range_zero {lo hi : Int} {K i : Nat} (hK : 0 < K) (hiL : i * K < rangeLen lo hi false) :
    arrIndex (sliceAt (rangeVals lo hi false) K i) 0 = .int (sliceHead lo K i) := by
  have hlen : 0 < (sliceAt (rangeVals lo hi false) K i).length := by
    simp [sliceAt, List.length_take, List.length_drop]; omega
  have := arrIndex_of_lt (sliceAt (rangeVals lo hi false) K i) hlen
  simp only [Int.natCast_zero] at this
  rw [this]
  simp only [sliceAt, List.getElem_take, List.getElem_drop, Nat.add_zero]
  rw [rangeVals_getElem, sliceHead]

/-- Range `lo..hi` の `i` 番目からの長さ `K` の窓（`i` が要素の数より小さい）の先頭は `lo + i`。 -/
theorem arrIndex_window_range_zero {lo hi : Int} {K i : Nat} (hK : 0 < K) (hiL : i < rangeLen lo hi false) :
    arrIndex (((rangeVals lo hi false).drop i).take K) 0 = .int (lo + i) := by
  have hlen : 0 < (((rangeVals lo hi false).drop i).take K).length := by
    simp [List.length_take, List.length_drop]; omega
  have := arrIndex_of_lt (((rangeVals lo hi false).drop i).take K) hlen
  simp only [Int.natCast_zero] at this
  rw [this]
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
  rw [rangeVals_getElem]

/-!
### Range の `each_slice(n)` の Enumerator の `all?` を利用者の `break` で抜ける

`range_slice_all_ne(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).all? { |s| break s[0] if s[0] > t; s[0] != u }`。Range の
`each_slice(n)` の Enumerator の `%each_pack`（`range_slice_enumr_chunkStopsE`）を、値を1つ渡す `enumr_pred_TXB` に重ねる。
-/

/-- `range_slice_all_ne` で止まる区切り: 先頭が `t` より大きいか、`u` と等しい。 -/
def sliceAllNeStop (lo : Int) (K : Nat) (t u : Int) (j : Nat) : Bool :=
  decide (sliceHead lo K j > t) || decide (sliceHead lo K j = u)

/-- **`range_slice_all_ne` の仕様**: `range_slice_all_ne(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに区切って
先頭から見て、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わなければ true を、先に先頭が `t` より大きい区切りに出会えば
その先頭を（`break s[0]`）、先に先頭が `u` と等しい区切りに出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が
繰り返しの上限より小さいこと。 -/
theorem range_slice_all_ne_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ st', table rscMs (k + 8) "range_slice_all_ne" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (sliceLen (rangeLen lo hi false) n.toNat) (fun j => decide (sliceHead lo n.toNat j > t)) (fun j => decide (sliceHead lo n.toNat j = u)) true (fun j => .int (sliceHead lo n.toNat j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  have hb : ∃ S2, denote (table rscMs (k + 7)) RangeSliceConsAllNoneBreak.«range_slice_all_ne».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakPredVal (sliceLen (rangeLen lo hi false) K) (fun j => decide (sliceHead lo K j > t)) (fun j => decide (sliceHead lo K j = u)) true (fun j => .int (sliceHead lo K j))), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsAllNoneBreak.Code.«range_slice_all_ne_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeSliceConsAllNoneBreak.Code.«range_slice_all_ne», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := rscMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rscMs_free (rscMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let S := sliceLen L K
    have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceAllNeStop lo K t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceAllNeStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ sliceHead lo K i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (sliceHead lo K i)) ∧ (∀ j < i, sliceAllNeStop lo K t u j = false) ∧
        sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rscMs_nodef _ (by simp)) (rscMs_nodef _ (by simp)) id hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (rscMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hjL : i * K < L := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_range_zero (lo := lo) (hi := hi) hK hjL
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : sliceHead lo K i > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hls, bindO_ok,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_ne, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : sliceHead lo K j ≠ u := fun hc => by simp [hc] at ht
              simp [sliceAllNeStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal (sliceLen (rangeLen lo hi false) K) (fun j => decide (sliceHead lo K j > t)) (fun j => decide (sliceHead lo K j = u)) true (fun j => .int (sliceHead lo K j)) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal (sliceLen (rangeLen lo hi false) K) (fun j => decide (sliceHead lo K j > t)) (fun j => decide (sliceHead lo K j = u)) true (fun j => .int (sliceHead lo K j)) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [sliceAllNeStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal (sliceLen (rangeLen lo hi false) K) (fun j => decide (sliceHead lo K j > t)) (fun j => decide (sliceHead lo K j = u)) true (fun j => .int (sliceHead lo K j)) = .int (sliceHead lo K i) := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [sliceAllNeStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsAllNoneBreak.«range_slice_all_ne») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(n)` の Enumerator の `none?` を利用者の `break` で抜ける

`range_cons_none_eq(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).none? { |w| break nil if w[0] > t; w[0] == u }`。Range の
`each_cons(n)` の Enumerator の `%each_pack`（`range_cons_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。
-/

/-- `range_cons_none_eq` で止まる窓: 先頭が `t` より大きいか、`u` と等しい。 -/
def consNoneEqStop (lo t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (lo + j = u)

/-- **`range_cons_none_eq` の仕様**: `range_cons_none_eq(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を先頭から
見て、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ true を、先に先頭が `t` より大きい窓に出会えば nil を（`break nil`）、
先に先頭が `u` と等しい窓に出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_cons_none_eq_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ st', table rscMs (k + 8) "range_cons_none_eq" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  have hb : ∃ S2, denote (table rscMs (k + 7)) RangeSliceConsAllNoneBreak.«range_cons_none_eq».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil)), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsAllNoneBreak.Code.«range_cons_none_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeSliceConsAllNoneBreak.Code.«range_cons_none_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := rscMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rscMs_free (rscMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let S := L + 1 - K
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consNoneEqStop lo t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consNoneEqStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, consNoneEqStop lo t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rscMs_nodef _ (by simp)) (rscMs_nodef _ (by simp)) id (fun _ _ h => h) hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (rscMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ lo + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [consNoneEqStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .nil := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsAllNoneBreak.«range_cons_none_eq») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeSliceConsAllNoneBreak
