import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeSliceConsWiCountNone
import SpinelSem.Specs.ArrRangeSliceConsWiOff

/-!
# tests/programs/arr_range_slice_cons_wi_count_none.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeSliceConsWiCountNone.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeSliceConsWiCountNone.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeSliceConsWiCountNone.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeSliceConsWiCountNone

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_slice_cons_wi_count_none.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeSliceConsWiCountNone.program =
      { stdout := "3\n40\nfalse\ntrue\n1\nfalse\ntrue\n6\n3\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal firstStopVal firstStopVal_of_none firstStopVal_of_some)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (arrIndex_window_range_zero)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (breakCntVal cntPos cntPos_succ)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (wiR_get)

/-- arr_range_slice_cons_wi_count_none.rb のメソッド表。 -/
def cnMs : Methods := [ArrRangeSliceConsWiCountNone.«arr_cons_wio_count», ArrRangeSliceConsWiCountNone.«arr_slice_ewi_none»,
  ArrRangeSliceConsWiCountNone.«range_cons_wio_none», ArrRangeSliceConsWiCountNone.«range_cons_ewi_count»]

theorem cnMs_free : EnumrFree cnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem cnMs_nodef (f : String)
    (hf : f ∈ ["Array#each_cons", "Array#each_slice", "Range#each_cons",
      "Array#each_cons&", "Array#each_slice&", "Range#each_cons&", "Enumerator#with_index", "Enumerator#with_index&",
      "Enumerator#each_with_index", "Enumerator#%each_pack&", "Enumerator#none?&", "Enumerator#count&"]) :
    NoDef cnMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 配列の `each_cons(n).with_index(off)` の `count` を利用者の `break` で抜ける

`arr_cons_wio_count(a, n, o, t, u)` は `a.each_cons(n).with_index(o).count { |w, i| break w[0] if w[0] > t; i < u }`。配列の `each_cons(n)` の
Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE`）を `enumr_count_twoTX` に重ねる。
-/

/-- **`arr_cons_wio_count` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_wio_count(ys, n, o, t, u)`
（`0 < n < 2^62`）は、長さ `n` の窓を `o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓に出会わなければ番号が `u` より
小さい窓の数を、出会えば最初のその先頭を（`break w[0]`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと、要素の数までの整数と、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem arr_cons_wio_count_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int))
    (hfito : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ∃ st', table cnMs (kk + 8) "arr_cons_wio_count" [.ref "Array" pa, .int n, .int o, .int t, .int u] c st =
      (.ok (breakCntVal (ys.length + 1 - n.toNat) (fun j => decide (vf j > t)) (fun j => decide (o + j < u)) (fun j => .int (vf j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hb : ∃ S2, denote (table cnMs (kk + 7)) ArrRangeSliceConsWiCountNone.«arr_cons_wio_count».body c
        { st with env := ["a", "n", "o", "t", "u"].zip [Value.ref "Array" pa, .int K, .int o, .int t, .int u] } =
        (.ok (breakCntVal S (fun j => decide (vf j > t)) (fun j => decide (o + j < u)) (fun j => .int (vf j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWiCountNone.Code.«arr_cons_wio_count_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrRangeSliceConsWiCountNone.Code.«arr_cons_wio_count», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := cnMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) cnMs_free (cnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := cnMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) cnMs_free (cnMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp only [bindO_ok]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, decide (vf j > t) = false) ∧ m = cntPos i (fun j => decide (o + j < u))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (vf i)) ∧ (∀ j < i, decide (vf j > t) = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := o) (c := c) (h := H2)
        cnMs_free (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel
        (fun j hj => hfito j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := w) (h := H2)
      (cnMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp only [bindO_ok, hidx, hval]
        simp only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf i > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok,
            Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simpa using hgt
          · rw [hm, cntPos_succ]
            by_cases hl : o + (i : Int) < u <;> simp [hl])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakCntVal S (fun j => decide (vf j > t)) (fun j => decide (o + j < u)) (fun j => .int (vf j)) = .int (cntPos S (fun j => decide (o + j < u))) := firstStopVal_of_none hpre
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval, hm]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakCntVal S (fun j => decide (vf j > t)) (fun j => decide (o + j < u)) (fun j => .int (vf j)) = .int (vf i) := firstStopVal_of_some hiS hpre (by simpa using hgt)
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWiCountNone.«arr_cons_wio_count») rfl rfl hb, ho⟩

/-!
### 配列の `each_slice(n).each_with_index` の `none?` を利用者の `break` で抜ける

`arr_slice_ewi_none(a, n, t, u)` は `a.each_slice(n).each_with_index.none? { |s, i| break i if s[0] > t; i == u }`。配列の `each_slice(n)` の
Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`arr_slice_wi_chunkStopsE` の `off = 0`）を `enumr_pred_twoTXB` に重ねる。
`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- `arr_slice_ewi_none` で止まる区切り: 先頭 `g j` が `t` より大きいか、番号が `u`。 -/
def sliceNoneStop (g : Nat → Int) (t u : Int) (j : Nat) : Bool := decide (g j > t) || decide ((j : Int) = u)

/-- **`arr_slice_ewi_none` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_ewi_none(ys, n, t, u)`
（`0 < n < 2^62`）は、`n` 個ずつの区切りを 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りにも番号が `u` の区切りにも
出会わなければ true を、先に先頭が `t` より大きい区切り（`j` 番目）に出会えば `j` を（`break i`）、先に番号が `u` の区切りに出会えば
false を返す（`breakPredVal`。`j` 番目の区切りの先頭は `vf (j * n)`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem arr_slice_ewi_none_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table cnMs (kk + 8) "arr_slice_ewi_none" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (sliceLen ys.length n.toNat) (fun j => decide (vf (j * n.toNat) > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let g : Nat → Int := fun j => vf (j * K)
  let S := sliceLen ys.length K
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table cnMs (kk + 7)) ArrRangeSliceConsWiCountNone.«arr_slice_ewi_none».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (g j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j)), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWiCountNone.Code.«arr_slice_ewi_none_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrRangeSliceConsWiCountNone.Code.«arr_slice_ewi_none», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := cnMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) cnMs_free (cnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := cnMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) cnMs_free (cnMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp only [bindO_ok]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceNoneStop g t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceNoneStop g t u j = false) ∧ ¬ g i > t ∧ (i : Int) = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int i) ∧ (∀ j < i, sliceNoneStop g t u j = false) ∧ g i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_wi_chunkStopsE (W := fun _ => False) (k := kk + 2) (a := w) (b := n0) (p := pa) (off := 0) (c := c)
        (h := H2) cnMs_free (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) id id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel)
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := w) (h := H2) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (cnMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i * K < ys.length := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_zero (ys := ys) hK hiL
        have hval := hv (i * K) hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp only [bindO_ok, hidx, hval]
        simp only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf (i * K) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ (j : Int) = u := fun hc => by simp [hc] at ht
              simp [sliceNoneStop, g]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [sliceNoneStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j) = .int i := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [sliceNoneStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWiCountNone.«arr_slice_ewi_none») rfl rfl hb, ho⟩


/-!
### Range の `each_cons(n).with_index(off)` の `none?` を利用者の `break` で抜ける

`range_cons_wio_none(lo, hi, n, o, t, u)` は `(lo..hi).each_cons(n).with_index(o).none? { |w, i| break w[0] if w[0] > t; i == u }`。Range の
`each_cons(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE`）を `enumr_pred_twoTXB` に重ねる。
`j` 番目の窓の先頭は `lo + j`。
-/

/-- `range_cons_wio_none` で止まる窓: 先頭 `lo + j` が `t` より大きいか、`o` から数えた番号 `o + j` が `u`。 -/
def consNoneStop (lo o t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (o + j = u)

/-- **`range_cons_wio_none` の仕様**: `range_cons_wio_none(lo, hi, n, o, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
`o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも番号が `u` の窓にも出会わなければ true を、先に先頭が `t` より
大きい窓に出会えばその先頭を（`break w[0]`）、先に番号が `u` の窓に出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem range_cons_wio_none_call (kk : Nat) (lo hi n o t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfito : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (o + j)) :
    ∃ st', table cnMs (kk + 8) "range_cons_wio_none" [.int lo, .int hi, .int n, .int o, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + j > t)) (fun j => decide (o + j = u)) true (fun j => .int (lo + j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  have hb : ∃ S2, denote (table cnMs (kk + 7)) ArrRangeSliceConsWiCountNone.«range_cons_wio_none».body c
        { st with env := ["lo", "hi", "n", "o", "t", "u"].zip [Value.int lo, .int hi, .int K, .int o, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (lo + j > t)) (fun j => decide (o + j = u)) true (fun j => .int (lo + j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWiCountNone.Code.«range_cons_wio_none_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrRangeSliceConsWiCountNone.Code.«range_cons_wio_none», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := cnMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) cnMs_free (cnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := cnMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) cnMs_free (cnMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp only [bindO_ok]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consNoneStop lo o t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consNoneStop lo o t u j = false) ∧ ¬ lo + (i : Int) > t ∧ o + (i : Int) = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (lo + i)) ∧ (∀ j < i, consNoneStop lo o t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := o) (c := c) (h := H2)
        cnMs_free (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => hfito j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := w) (h := H2) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (cnMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp only [bindO_ok, hidx]
        simp only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok,
            Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp only [bindO_ok, hidx, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ o + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [consNoneStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal S (fun j => decide (lo + j > t)) (fun j => decide (o + j = u)) true (fun j => .int (lo + j)) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal S (fun j => decide (lo + j > t)) (fun j => decide (o + j = u)) true (fun j => .int (lo + j)) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consNoneStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal S (fun j => decide (lo + j > t)) (fun j => decide (o + j = u)) true (fun j => .int (lo + j)) = .int (lo + i) := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [consNoneStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWiCountNone.«range_cons_wio_none») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(n).each_with_index` の `count` を利用者の `break` で抜ける

`range_cons_ewi_count(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).each_with_index.count { |w, i| break i if w[0] > t; w[0] < u }`。Range の
`each_cons(n)` の Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE` の `off = 0`）を
`enumr_count_twoTX` に重ねる。
-/

/-- **`range_cons_ewi_count` の仕様**: `range_cons_ewi_count(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓に出会わなければ先頭が `u` より小さい窓の数を、出会えば最初のその番号を
（`break i`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに
収まること。 -/
theorem range_cons_ewi_count_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table cnMs (kk + 8) "range_cons_ewi_count" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakCntVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + j > t)) (fun j => decide (lo + j < u)) (fun j => .int j)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  have hb : ∃ S2, denote (table cnMs (kk + 7)) ArrRangeSliceConsWiCountNone.«range_cons_ewi_count».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakCntVal S (fun j => decide (lo + j > t)) (fun j => decide (lo + j < u)) (fun j => .int j)), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWiCountNone.Code.«range_cons_ewi_count_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrRangeSliceConsWiCountNone.Code.«range_cons_ewi_count», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := cnMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) cnMs_free (cnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := cnMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) cnMs_free (cnMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp only [bindO_ok]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, decide (lo + (j : Int) > t) = false) ∧ m = cntPos i (fun j => decide (lo + j < u))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int i) ∧ (∀ j < i, decide (lo + (j : Int) > t) = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        cnMs_free (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) (cnMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := w) (h := H2)
      (cnMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp only [bindO_ok, hidx]
        simp only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp only [bindO_ok, hidx]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simpa using hgt
          · rw [hm, cntPos_succ]
            by_cases hl : lo + (i : Int) < u <;> simp [hl])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakCntVal S (fun j => decide (lo + j > t)) (fun j => decide (lo + j < u)) (fun j => .int j) = .int (cntPos S (fun j => decide (lo + j < u))) := firstStopVal_of_none hpre
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval, hm]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakCntVal S (fun j => decide (lo + j > t)) (fun j => decide (lo + j < u)) (fun j => .int j) = .int i := firstStopVal_of_some hiS hpre (by simpa using hgt)
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWiCountNone.«range_cons_ewi_count») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrRangeSliceConsWiCountNone
