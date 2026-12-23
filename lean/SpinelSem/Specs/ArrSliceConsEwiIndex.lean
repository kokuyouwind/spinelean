import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrSliceConsEwiIndex
import SpinelSem.Specs.ArrRangeSliceConsWiOffFind

/-!
# tests/programs/arr_slice_cons_ewi_index.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrSliceConsEwiIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrSliceConsEwiIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrSliceConsEwiIndex.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrSliceConsEwiIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_slice_cons_ewi_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrSliceConsEwiIndex.program =
      { stdout := "2\nnil\nnil\n3\nnil\n0\nnil\n2\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (wiR_get)

/-- arr_slice_cons_ewi_index.rb のメソッド表。 -/
def aeiMs : Methods := [ArrSliceConsEwiIndex.«arr_cons_wio_index», ArrSliceConsEwiIndex.«arr_cons_ewi_index»,
  ArrSliceConsEwiIndex.«arr_slice_ewi_index»]

theorem aeiMs_free : EnumrFree aeiMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem aeiMs_nodef (f : String)
    (hf : f ∈ ["Array#each_cons", "Array#each_slice", "Array#each_cons&", "Array#each_slice&", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#each_with_index", "Enumerator#%each_pack&", "Enumerator#find_index&"]) :
    NoDef aeiMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 配列の `each_cons(n).with_index(off)` の `find_index` を利用者の `break` で抜ける

`arr_cons_wio_index(a, n, o, t, u)` は `a.each_cons(n).with_index(o).find_index { |w, i| break nil if w[0] > t; i >= u }`。
配列の `each_cons(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE`）を
`enumr_find_index_twoTXB` に重ねる。ブロックが見る番号は `o + i` だが、`find_index` が返すのは 0 から数えた位置 `i`。
-/

/-- **`arr_cons_wio_index` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_wio_index(ys, n, o, t, u)`（`0 < n < 2^62`）は、長さ `n` の窓を
`o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓（`i` 番目の窓の先頭は `vf i`）に出会う前に番号 `o + i` が `u` 以上の
窓に出会えば位置 `i` を、先に先頭が `t` より大きい窓に出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数と、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem arr_cons_wio_index_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (hfitI : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table aeiMs (kk + 8) "arr_cons_wio_index" [.ref "Array" pa, .int n, .int o, .int t, .int u] c st =
      (.ok (breakIdxVal (ys.length + 1 - n.toNat) (fun j => decide (vf j > t))
        (fun j => decide (o + (j : Int) ≥ u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  let brk : Nat → Bool := fun j => decide (vf j > t)
  let hit : Nat → Bool := fun j => decide (o + (j : Int) ≥ u)
  have hb : ∃ S2, denote (table aeiMs (kk + 7)) ArrSliceConsEwiIndex.«arr_cons_wio_index».body c
        { st with env := ["a", "n", "o", "t", "u"].zip [Value.ref "Array" pa, .int K, .int o, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [ArrSliceConsEwiIndex.Code.«arr_cons_wio_index_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrSliceConsEwiIndex.Code.«arr_cons_wio_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := aeiMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) aeiMs_free (aeiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := aeiMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) aeiMs_free (aeiMs_nodef _ (by simp))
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
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := o) (c := c)
        (h := H2) aeiMs_free (aeiMs_nodef _ (by simp)) (aeiMs_nodef _ (by simp)) (aeiMs_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel (fun j hj => hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (aeiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfitI j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf i > t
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
  exact ⟨_, table_call (m := ArrSliceConsEwiIndex.«arr_cons_wio_index») rfl rfl hb, ho⟩


/-!
### 配列の `each_cons(n).each_with_index` の `find_index` を利用者の `break` で抜ける

`arr_cons_ewi_index(a, n, t, u)` は `a.each_cons(n).each_with_index.find_index { |w, i| break nil if i > t; w[0] == u }`。
配列の `each_cons(n)` の Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE` の
`off = 0`）を `enumr_find_index_twoTXB` に重ねる。
-/

/-- **`arr_cons_ewi_index` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_ewi_index(ys, n, t, u)`（`0 < n < 2^62`）は、長さ `n` の窓を
0 から数えた番号と組にして先頭から見て、番号が `t` より大きくなる前に先頭 `vf i` が `u` の窓（`i` 番目）に出会えば位置 `i` を、
先に番号が `t` より大きくなれば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_cons_ewi_index_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table aeiMs (kk + 8) "arr_cons_ewi_index" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakIdxVal (ys.length + 1 - n.toNat) (fun j => decide ((j : Int) > t))
        (fun j => decide (vf j = u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  let brk : Nat → Bool := fun j => decide ((j : Int) > t)
  let hit : Nat → Bool := fun j => decide (vf j = u)
  have hb : ∃ S2, denote (table aeiMs (kk + 7)) ArrSliceConsEwiIndex.«arr_cons_ewi_index».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [ArrSliceConsEwiIndex.Code.«arr_cons_ewi_index_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrSliceConsEwiIndex.Code.«arr_cons_ewi_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := aeiMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) aeiMs_free (aeiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := aeiMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) aeiMs_free (aeiMs_nodef _ (by simp))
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
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := 0) (c := c)
        (h := H2) aeiMs_free (aeiMs_nodef _ (by simp)) (aeiMs_nodef _ (by simp)) (aeiMs_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel
        (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (aeiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨rfl, ⟨q, rfl, hqg⟩, -⟩ := wiR_get hR hp
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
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
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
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
            · have hne : ¬ vf j = u := fun hc => by simp [hc] at ht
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
  exact ⟨_, table_call (m := ArrSliceConsEwiIndex.«arr_cons_ewi_index») rfl rfl hb, ho⟩

/-!
### 配列の `each_slice(n).each_with_index` の `find_index` を利用者の `break` で抜ける

`arr_slice_ewi_index(a, n, t, u)` は `a.each_slice(n).each_with_index.find_index { |s, i| break nil if s[0] > t; i == u }`。
配列の `each_slice(n)` の Enumerator に `each_with_index` を重ねた Enumerator の `%each_pack`（`arr_slice_wi_chunkStopsE` の
`off = 0`）を `enumr_find_index_twoTXB` に重ねる。
-/

/-- **`arr_slice_ewi_index` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_ewi_index(ys, n, t, u)`（`0 < n < 2^62`）は、`n` 個ずつに
区切って 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りに出会う前に番号が `u` の区切り（`u` 番目）に出会えば
位置 `u` を、先に先頭が `t` より大きい区切りに出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_slice_ewi_index_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table aeiMs (kk + 8) "arr_slice_ewi_index" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakIdxVal (sliceLen ys.length n.toNat) (fun j => decide (vf (j * n.toNat) > t))
        (fun j => decide ((j : Int) = u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  let brk : Nat → Bool := fun j => decide (vf (j * K) > t)
  let hit : Nat → Bool := fun j => decide ((j : Int) = u)
  have hb : ∃ S2, denote (table aeiMs (kk + 7)) ArrSliceConsEwiIndex.«arr_slice_ewi_index».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakIdxVal S brk hit), S2) ∧ S2.out = st.out := by
    rw [ArrSliceConsEwiIndex.Code.«arr_slice_ewi_index_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrSliceConsEwiIndex.Code.«arr_slice_ewi_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := aeiMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) aeiMs_free (aeiMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := aeiMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) aeiMs_free (aeiMs_nodef _ (by simp))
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
      (arr_slice_wi_chunkStopsE (W := fun _ => False) (k := kk + 2) (a := w) (b := n0) (p := pa) (off := 0) (c := c)
        (h := H2) aeiMs_free (aeiMs_nodef _ (by simp)) (aeiMs_nodef _ (by simp)) id id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel)
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (aeiMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK)))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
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
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf (i * K) > t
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
  exact ⟨_, table_call (m := ArrSliceConsEwiIndex.«arr_slice_ewi_index») rfl rfl hb, ho⟩


end SpinelSem.Specs.ArrSliceConsEwiIndex
