import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeSliceConsAnyFindBreak
import SpinelSem.EnumrFindBreakLemmas
import SpinelSem.Specs.RangeSliceConsAllNoneBreak

/-!
# tests/programs/range_slice_cons_any_find_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeSliceConsAnyFindBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeSliceConsAnyFindBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeSliceConsAnyFindBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeSliceConsAnyFindBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_slice_cons_any_find_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeSliceConsAnyFindBreak.program =
      { stdout := "true\nfalse\n3\ntrue\nfalse\ntrue\n[7, 8, 9]\nnil\nnil\n[4, 5, 6]\nnil\n[0, 1, 2, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal firstStopVal firstStopVal_of_none firstStopVal_of_some)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)

/-- range_slice_cons_any_find_break.rb のメソッド表。 -/
def rcfMs : Methods := [RangeSliceConsAnyFindBreak.«range_cons_any_eq», RangeSliceConsAnyFindBreak.«range_slice_find_eq»]

theorem rcfMs_free : EnumrFree rcfMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rcfMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Enumerator#find&", "Range#each_slice", "Range#each_cons", "Range#each_slice&",
      "Range#each_cons&", "Enumerator#%each_pack&"]) :
    NoDef rcfMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Range の `each_cons(n)` の Enumerator の `any?` を利用者の `break` で抜ける

`range_cons_any_eq(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }`。Range の
`each_cons(n)` の Enumerator の `%each_pack`（`range_cons_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。
-/

/-- `range_cons_any_eq` で止まる窓: 先頭が `t` より大きいか、`u` と等しい。 -/
def consAnyEqStop (lo t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (lo + j = u)

/-- **`range_cons_any_eq` の仕様**: `range_cons_any_eq(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を先頭から
見て、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ false を、先に先頭が `t` より大きい窓に出会えばその先頭を
（`break w[0]`）、先に先頭が `u` と等しい窓に出会えば true を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと。 -/
theorem range_cons_any_eq_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ st', table rcfMs (k + 8) "range_cons_any_eq" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) false (fun j => .int (lo + j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  have hb : ∃ S2, denote (table rcfMs (k + 7)) RangeSliceConsAnyFindBreak.«range_cons_any_eq».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) false (fun j => .int (lo + j))), S2) ∧ S2.out = st.out := by
    rw [RangeSliceConsAnyFindBreak.Code.«range_cons_any_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeSliceConsAnyFindBreak.Code.«range_cons_any_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := rcfMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rcfMs_free (rcfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let S := L + 1 - K
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consAnyEqStop lo t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAnyEqStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (lo + i)) ∧ (∀ j < i, consAnyEqStop lo t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rcfMs_nodef _ (by simp)) (rcfMs_nodef _ (by simp)) id (fun _ _ h => h) hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (rcfMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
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
              simp [consAnyEqStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) false (fun j => .int (lo + j)) = .bool false := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) false (fun j => .int (lo + j)) = .bool true := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consAnyEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal (rangeLen lo hi false + 1 - K) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) false (fun j => .int (lo + j)) = .int (lo + i) := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consAnyEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSliceConsAnyFindBreak.«range_cons_any_eq») rfl rfl hb, ho⟩

/-!
### Range の `each_slice(n)` の Enumerator の `find` を利用者の `break` で抜ける

`range_slice_find_eq(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).find { |s| break nil if s[0] > t; s[0] == u }`。Range の
`each_slice(n)` の Enumerator の `%each_pack`（`range_slice_enumr_chunkStopsE`）を `enumr_find_TXB` に重ねる。
-/

/-- `range_slice_find_eq` で止まる区切り: 先頭が `t` より大きいか、`u` と等しい。 -/
def sliceFindStop (lo : Int) (K : Nat) (t u : Int) (j : Nat) : Bool :=
  decide (sliceHead lo K j > t) || decide (sliceHead lo K j = u)

/-- **`range_slice_find_eq` の仕様**: `range_slice_find_eq(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに区切って
先頭から見て、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わないか、先に先頭が `t` より大きい区切りに出会えば
（`break nil`）nil を返す。先に先頭が `u` と等しい `i` 番目の区切りに出会えば、その区切り（`sliceAt`）の配列を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_slice_find_eq_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ r st', table rcfMs (k + 8) "range_slice_find_eq" [.int lo, .int hi, .int n, .int t, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < sliceLen (rangeLen lo hi false) n.toNat, sliceFindStop lo n.toNat t u j = false) ∨
          ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStop lo n.toNat t u j = false) ∧
            sliceHead lo n.toNat i > t)) ∨
        ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStop lo n.toNat t u j = false) ∧
          ¬ sliceHead lo n.toNat i > t ∧ sliceHead lo n.toNat i = u ∧
          ∃ q, r = .ref "Array" q ∧ arrGet st'.heap q = some (sliceAt (rangeVals lo hi false) n.toNat i)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := sliceLen (rangeLen lo hi false) K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, sliceFindStop lo K t u j = false) ∨
        ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ sliceHead lo K i > t)) ∨
      ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ sliceHead lo K i = u ∧
        ∃ q, r = .ref "Array" q ∧ arrGet H q = some (sliceAt (rangeVals lo hi false) K i)
  have hb : ∃ r S2, denote (table rcfMs (k + 7)) RangeSliceConsAnyFindBreak.«range_slice_find_eq».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [RangeSliceConsAnyFindBreak.Code.«range_slice_find_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeSliceConsAnyFindBreak.Code.«range_slice_find_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := rcfMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rcfMs_free (rcfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceFindStop lo K t u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ sliceHead lo K i = u ∧
        ∃ q, v = .ref "Array" q ∧ arrGet s.heap q = some (sliceAt (rangeVals lo hi false) K i)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceFindStop lo K t u j = false) ∧ sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rcfMs_nodef _ (by simp)) (rcfMs_nodef _ (by simp)) id hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := k + 2) (a := n0) (h := H1)
      (rcfMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hq⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hu.arrGet id hq⟩)
      (fun _ _ _ h _ _ => h)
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
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_, q, rfl, hqg⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : sliceHead lo K j ≠ u := fun hc => by simp [hc] at ht
              simp [sliceFindStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq, q, rfl, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hgt, heq, q, rfl, hq⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hgt⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := RangeSliceConsAnyFindBreak.«range_slice_find_eq») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.RangeSliceConsAnyFindBreak
