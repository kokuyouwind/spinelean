import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeEwiFindIndexBreak
import SpinelSem.EnumrTwoFindIndexBreakLemmas
import SpinelSem.Specs.RangeSliceConsAnyFindBreak
import SpinelSem.Specs.RangeAllNoneBreak

/-!
# tests/programs/range_ewi_find_index_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeEwiFindIndexBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeEwiFindIndexBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeEwiFindIndexBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeEwiFindIndexBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_ewi_find_index_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeEwiFindIndexBreak.program =
      { stdout := "2\nnil\n3\n1\nnil\n1\n2\nnil\nnil\n1\nnil\n1\n4\nnil\n-4\n0\nnil\n3\nnil\nnil\n3\nnil\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)
open SpinelSem.Specs.RangeSliceConsAnyFindBreak (sliceFindStop)

/-- range_ewi_find_index_break.rb のメソッド表。 -/
def rfiMs : Methods := [RangeEwiFindIndexBreak.«range_cons_index_eq», RangeEwiFindIndexBreak.«range_slice_index_eq»,
  RangeEwiFindIndexBreak.«ewi_index_at_least», RangeEwiFindIndexBreak.«range_wi_index_eq»]

theorem rfiMs_free : EnumrFree rfiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rfiMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#find_index&", "Range#each_slice", "Range#each_cons", "Range#each_slice&", "Range#each_cons&",
      "Array#each_with_index", "Range#each", "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#%each_pack&"]) :
    NoDef rfiMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

/-!
### Range の `each_cons(n)` の Enumerator の `find_index` を利用者の `break` で抜ける

`range_cons_index_eq(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).find_index { |w| break w[0] if w[0] > t; w[0] == u }`。Range の
`each_cons(n)` の Enumerator の `%each_pack`（`range_cons_enumr_chunkStopsE`）を `enumr_find_index_TXB` に重ねる。
-/

/-- `range_cons_index_eq` で止まる窓: 先頭が `t` より大きいか、`u` と等しい。 -/
def consIdxStop (lo t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (lo + j = u)

/-- `range_cons_index_eq` の値: 止まる窓がなければ nil、最初に止まる窓（`j` 番目）の先頭が `t` より大きければその先頭、
そうでなければ `j`。 -/
def consIdxVal (lo hi : Int) (K : Nat) (t u : Int) : Value :=
  firstStopVal (rangeLen lo hi false + 1 - K) (consIdxStop lo t u) .nil
    (fun j => if lo + j > t then .int (lo + j) else .int j)

/-- **`range_cons_index_eq` の仕様**: `range_cons_index_eq(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
先頭から見て、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ nil を、先に先頭が `t` より大きい窓に出会えばその先頭を
（`break w[0]`）、先に先頭が `u` と等しい窓（`j` 番目）に出会えば `j` を返す（`consIdxVal`）。出力は変えない。前提は、要素の数が
繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_cons_index_eq_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table rfiMs (k + 8) "range_cons_index_eq" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (consIdxVal lo hi n.toNat t u), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  have hb : ∃ S2, denote (table rfiMs (k + 7)) RangeEwiFindIndexBreak.«range_cons_index_eq».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (consIdxVal lo hi K t u), S2) ∧ S2.out = st.out := by
    rw [RangeEwiFindIndexBreak.Code.«range_cons_index_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeEwiFindIndexBreak.Code.«range_cons_index_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := rfiMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rfiMs_free (rfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let S := L + 1 - K
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consIdxStop lo t u j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, consIdxStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (lo + i)) ∧ (∀ j < i, consIdxStop lo t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rfiMs_nodef _ (by simp)) (rfiMs_nodef _ (by simp)) id (fun _ _ h => h) hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := k + 2) (a := n0) (h := H1)
      (rfiMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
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
            refine ⟨ho, hfr', hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ lo + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [consIdxStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : consIdxVal lo hi K t u = .nil := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : consIdxVal lo hi K t u = .int i := by
        rw [consIdxVal, firstStopVal_of_some hiS hpre (by simp [consIdxStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : consIdxVal lo hi K t u = .int (lo + i) := by
        rw [consIdxVal, firstStopVal_of_some hiS hpre (by simp [consIdxStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeEwiFindIndexBreak.«range_cons_index_eq») rfl rfl hb, ho⟩

/-!
### Range の `each_slice(n)` の Enumerator の `find_index` を利用者の `break` で抜ける

`range_slice_index_eq(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).find_index { |s| break nil if s[0] > t; s[0] == u }`。Range の
`each_slice(n)` の Enumerator の `%each_pack`（`range_slice_enumr_chunkStopsE`）を `enumr_find_index_TXB` に重ねる。
止まる区切りは `range_slice_find_eq` と同じ `sliceFindStop`。
-/

/-- `range_slice_index_eq` の値: 止まる区切りがなければ nil、最初に止まる区切り（`j` 番目）の先頭が `t` より大きければ nil、
そうでなければ `j`。 -/
def sliceIdxVal (lo hi : Int) (K : Nat) (t u : Int) : Value :=
  firstStopVal (sliceLen (rangeLen lo hi false) K) (sliceFindStop lo K t u) .nil
    (fun j => if sliceHead lo K j > t then .nil else .int j)

/-- **`range_slice_index_eq` の仕様**: `range_slice_index_eq(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに
区切って先頭から見て、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わないか、先に先頭が `t` より大きい区切りに
出会えば（`break nil`）nil を、先に先頭が `u` と等しい区切り（`j` 番目）に出会えば `j` を返す（`sliceIdxVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_slice_index_eq_call (k : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table rfiMs (k + 8) "range_slice_index_eq" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (sliceIdxVal lo hi n.toNat t u), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  have hb : ∃ S2, denote (table rfiMs (k + 7)) RangeEwiFindIndexBreak.«range_slice_index_eq».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (sliceIdxVal lo hi K t u), S2) ∧ S2.out = st.out := by
    rw [RangeEwiFindIndexBreak.Code.«range_slice_index_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeEwiFindIndexBreak.Code.«range_slice_index_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := rfiMs) (k := k + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) rfiMs_free (rfiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let S := sliceLen L K
    have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
    have hSL : S ≤ L := sliceLen_le hK
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceFindStop lo K t u j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, sliceFindStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ sliceHead lo K i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceFindStop lo K t u j = false) ∧ sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_enumr_chunkStopsE (W := fun _ => False) (k := k + 2) (b := n0) (c := c) (h := H1)
        (rfiMs_nodef _ (by simp)) (rfiMs_nodef _ (by simp)) id hf1 hr1 hm1 ha1 hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := k + 2) (a := n0) (h := H1)
      (rfiMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK)))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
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
            refine ⟨ho, hfr', hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : sliceHead lo K j ≠ u := fun hc => by simp [hc] at ht
              simp [sliceFindStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : sliceIdxVal lo hi K t u = .nil := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : sliceIdxVal lo hi K t u = .int i := by
        rw [sliceIdxVal, firstStopVal_of_some hiS hpre (by simp [sliceFindStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : sliceIdxVal lo hi K t u = .nil := by
        rw [sliceIdxVal, firstStopVal_of_some hiS hpre (by simp [sliceFindStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeEwiFindIndexBreak.«range_slice_index_eq») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_index` の Enumerator の `find_index` を利用者の `break` で抜ける

`ewi_index_at_least(xs, t)` は `xs.each_with_index.find_index { |x, i| break x if x < 0; x >= t }`。配列の `each_with_index` の
Enumerator の `%each_pack`（`arr_ewi_pack_stopsE`）を、値を2つ渡す `enumr_find_index_twoTXB` に重ねる。
-/

/-- `ewi_index_at_least` で止まる位置: 要素が負か、`t` 以上。 -/
def atLeastStop (xs : List Int) (t : Int) (j : Nat) : Bool := decide (xs.getD j 0 < 0) || decide (xs.getD j 0 ≥ t)

/-- `ewi_index_at_least` の値: 止まる位置がなければ nil、最初に止まる位置 `j` の要素が負ならその要素、そうでなければ `j`。 -/
def atLeastVal (xs : List Int) (t : Int) : Value :=
  firstStopVal xs.length (atLeastStop xs t) .nil (fun j => if xs.getD j 0 < 0 then .int (xs.getD j 0) else .int j)

/-- **`ewi_index_at_least` の仕様**: 番地 `pa` の整数の配列 `xs` について、`ewi_index_at_least(xs, t)` は、要素を先頭から見て、負の要素にも
`t` 以上の要素にも出会わなければ nil を、先に負の要素に出会えばその要素を（`break x`）、先に `t` 以上の要素（`j` 番目）に出会えば
`j` を返す（`atLeastVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem ewi_index_at_least_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table rfiMs (k + 8) "ewi_index_at_least" [.ref "Array" pa, .int t] c st = (.ok (atLeastVal xs t), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table rfiMs (k + 7)) RangeEwiFindIndexBreak.«ewi_index_at_least».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } = (.ok (atLeastVal xs t), S2) ∧
        S2.out = st.out := by
    rw [RangeEwiFindIndexBreak.Code.«ewi_index_at_least_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp only [RangeEwiFindIndexBreak.Code.«ewi_index_at_least», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := rfiMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) rfiMs_free (rfiMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, atLeastStop xs t j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < xs.length ∧ (∀ j < i, atLeastStop xs t j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 ≥ t
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (xs.getD i 0)) ∧ (∀ j < i, atLeastStop xs t j = false) ∧
        xs.getD i 0 < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
        (ys := xs.map Value.int) rfiMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := k + 2) (a := n0) (h := H1)
      (rfiMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hgd : xs.getD i 0 = xs[i] := by simp [hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error,
            show ("x" == "i") = false by decide]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi', by rw [hgd], hJ,
            by rw [hgd]; exact hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
            show ("t" == "i") = false by decide, show ("t" == "x") = false by decide, E0, List.filter,
            show ("xs" != "i" && "xs" != "x") = true by decide, show ("t" != "i" && "t" != "x") = true by decide,
            show ("t" == "xs") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_ge, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], hi', hJ, by rw [hgd]; exact hneg, ?_⟩
            rw [hgd]; exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hlt : ¬ xs[j] ≥ t := fun hc => by simp [hc] at ht
              simp [atLeastStop]
              simp only [List.getElem?_eq_getElem hi', Option.getD_some]
              exact ⟨by omega, by omega⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hi, hpre, hneg, hge⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hneg⟩, -⟩
    · have hval : atLeastVal xs t = .nil := firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · simp only [List.getD_eq_getElem?_getD] at hneg hge
      have hval : atLeastVal xs t = .int i := by
        rw [atLeastVal, firstStopVal_of_some hi hpre (by simp [atLeastStop]; omega)]
        simp [hneg]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      simp only [List.getD_eq_getElem?_getD] at hneg
      have hval : atLeastVal xs t = .int (xs.getD i 0) := by
        rw [atLeastVal, firstStopVal_of_some hi hpre (by simp [atLeastStop]; omega)]
        simp [hneg]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeEwiFindIndexBreak.«ewi_index_at_least») rfl rfl hb, ho⟩

/-!
### Range の `with_index(1)` の Enumerator の `find_index` を利用者の `break` で抜ける

`range_wi_index_eq(lo, hi, t, u)` は `(lo..hi).each.with_index(1).find_index { |x, i| break nil if i > t; x == u }`。Range の `each` の
Enumerator の `with_index(1)` の Enumerator の `%each_pack`（`range_wi_chunkStopsE`）を `enumr_find_index_twoTXB` に重ねる。
止まる位置は Specs/RangeAllNoneBreak の `range_wi_none_eq` と同じ `wiNoneEqStop`。
-/

open SpinelSem.Specs.RangeAllNoneBreak (wiNoneEqStop)
open SpinelSem.Specs.EnumrTwoApply (wiR_seq_get)

/-- `range_wi_index_eq` の値: 止まる位置がなければ nil、最初に止まる位置 `j` の番号が `t` より大きければ nil、そうでなければ `j`。 -/
def wiIdxVal (lo hi t u : Int) : Value :=
  firstStopVal (rangeLen lo hi false) (wiNoneEqStop lo t u) .nil (fun j => if 1 + j > t then .nil else .int j)

/-- **`range_wi_index_eq` の仕様**: `range_wi_index_eq(lo, hi, t, u)` は、Range `lo..hi` の要素を 1 から数えた番号と組にして先頭から
見て、番号が `t` より大きくなる前に `u` と等しい要素（`j` 番目）に出会えば `j` を、出会う前に番号が `t` より大きくなれば nil を
（`break nil`）、どちらもなければ nil を返す（`wiIdxVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
番号と要素の数までの整数が整数のモードに収まること。 -/
theorem range_wi_index_eq_call (k : Nat) (lo hi t u : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel)
    (hoff : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (1 + j))
    (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table rfiMs (k + 8) "range_wi_index_eq" [.int lo, .int hi, .int t, .int u] c st =
      (.ok (wiIdxVal lo hi t u), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table rfiMs (k + 7)) RangeEwiFindIndexBreak.«range_wi_index_eq».body c
        { st with env := ["lo", "hi", "t", "u"].zip [Value.int lo, .int hi, .int t, .int u] } =
        (.ok (wiIdxVal lo hi t u), S2) ∧ S2.out = st.out := by
    rw [RangeEwiFindIndexBreak.Code.«range_wi_index_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeEwiFindIndexBreak.Code.«range_wi_index_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := rfiMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := { st with env := E0 }) rfiMs_free (rfiMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := rfiMs) (k := k + 5) (b := n0) (off := 1) (c := c)
      (st := { st with env := E0, heap := H1 }) rfiMs_free (rfiMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [heach]
    simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, wiNoneEqStop lo t u j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < L ∧ (∀ j < i, wiNoneEqStop lo t u j = false) ∧ ¬ 1 + (i : Int) > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, wiNoneEqStop lo t u j = false) ∧ 1 + (i : Int) > t
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_wi_chunkStopsE (W := fun _ => False) (k := k + 2) (a := w) (b := n0) (off := 1) (c := c) (h := H2)
        rfiMs_free (rfiMs_nodef _ (by simp)) hfuel hoff)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := k + 2) (a := w) (h := H2)
      (rfiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, fsA, hfA2, hrA, hmA⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := wiR_seq_get hR hp
        have hi' : i < L := by simpa using hi
        rw [rangeVals_getElem]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "x") E0 = E0 := by
          simp [E0, List.filter]
        simp only [hEf, show ("t" == "i") = false by decide, show ("t" == "x") = false by decide,
          E0, List.lookup, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide,
          show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
            show ("u" == "i") = false by decide, show ("u" == "x") = false by decide,
            show ("u" == "lo") = false by decide, show ("u" == "hi") = false by decide,
            show ("u" == "t") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], hi', hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ lo + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [wiNoneEqStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiL, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiL, he, hpre, hgt⟩, -⟩
    · have hval : wiIdxVal lo hi t u = .nil := firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : wiIdxVal lo hi t u = .int i := by
        rw [wiIdxVal, firstStopVal_of_some hiL hpre (by simp [wiNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : wiIdxVal lo hi t u = .nil := by
        rw [wiIdxVal, firstStopVal_of_some hiL hpre (by simp [wiNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeEwiFindIndexBreak.«range_wi_index_eq») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeEwiFindIndexBreak
