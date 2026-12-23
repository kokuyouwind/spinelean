import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeSliceConsWi0Find
import SpinelSem.EnumrFindBreakLemmas
import SpinelSem.Specs.ArrRangeSliceConsWi0

/-!
# tests/programs/arr_range_slice_cons_wi0_find.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeSliceConsWi0Find.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeSliceConsWi0Find.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeSliceConsWi0Find.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeSliceConsWi0Find

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_slice_cons_wi0_find.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeSliceConsWi0Find.program =
      { stdout := "[[2, 7], 2]\nnil\nnil\n[[1, 9], 1]\nnil\nnil\n[[4, 5], 3]\nnil\nnil\n[[7, 8, 9], 2]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (consAnyStop sliceIdxStop consAllStop)

/-- arr_range_slice_cons_wi0_find.rb のメソッド表。 -/
def wfMs : Methods := [ArrRangeSliceConsWi0Find.«arr_cons_wi_find», ArrRangeSliceConsWi0Find.«arr_slice_wi_find»,
  ArrRangeSliceConsWi0Find.«range_cons_wi_find», ArrRangeSliceConsWi0Find.«range_slice_wi_find»]

theorem wfMs_free : EnumrFree wfMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wfMs_nodef (f : String)
    (hf : f ∈ ["Array#each_cons", "Array#each_slice", "Range#each_cons", "Range#each_slice", "Array#each_cons&",
      "Range#each_cons&", "Range#each_slice&", "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#%each_pack&",
      "Enumerator#find&"]) :
    NoDef wfMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[窓・区切り, i]` で、窓・区切りは番地 `q` の配列 `xs`。 -/
def WiPairAt (H : Heap) (r : Value) (i : Nat) (xs : List Value) : Prop :=
  ∃ p q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" q, .int i] ∧ arrGet H q = some xs

/-- 組はヒープの書き換えを受けない番地にあれば保たれる。 -/
theorem WiPairAt.upd {H H' : Heap} {r : Value} {i : Nat} {xs : List Value} (hu : HeapUpd (fun _ => False) H H')
    (h : WiPairAt H r i xs) : WiPairAt H' r i xs := by
  obtain ⟨p, q, hr, hp, hq⟩ := h
  exact ⟨p, q, hr, hu.arrGet id hp, hu.arrGet id hq⟩

/-!
### 配列の `each_cons(n).with_index` の `find` を利用者の `break` で抜ける

`arr_cons_wi_find(a, n, t)` は `a.each_cons(n).with_index.find { |w, i| break nil if w[0] > t; w[0] == i }`。配列の `each_cons(n)` の
Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE`、番号は 0 から）を `enumr_find_TXB`
に重ねる。`find` は組 `[窓, 番号]` の配列を1つの値として受け取り、ブロックの引数 `|w, i|` に分ける。
-/

/-- **`arr_cons_wi_find` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_wi_find(ys, n, t)`（`0 < n < 2^62`）は、
長さ `n` の窓を 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも先頭が番号と等しい窓にも出会わないか、先に先頭が
`t` より大きい窓に出会えば（`break nil`）nil を返す。先に先頭が番号と等しい `i` 番目の窓に出会えば、組 `[窓, i]`（窓は `ys` の `i` 番目
からの `n` 個）の配列を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_cons_wi_find_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ r st', table wfMs (kk + 8) "arr_cons_wi_find" [.ref "Array" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < ys.length + 1 - n.toNat, consAnyStop vf t j = false) ∨
          ∃ i < ys.length + 1 - n.toNat, (∀ j < i, consAnyStop vf t j = false) ∧ vf i > t)) ∨
        ∃ i < ys.length + 1 - n.toNat, (∀ j < i, consAnyStop vf t j = false) ∧ ¬ vf i > t ∧ vf i = i ∧
          WiPairAt st'.heap r i ((ys.drop i).take n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, consAnyStop vf t j = false) ∨ ∃ i < S, (∀ j < i, consAnyStop vf t j = false) ∧ vf i > t)) ∨
      ∃ i < S, (∀ j < i, consAnyStop vf t j = false) ∧ ¬ vf i > t ∧ vf i = i ∧ WiPairAt H r i ((ys.drop i).take K)
  have hb : ∃ r S2, denote (table wfMs (kk + 7)) ArrRangeSliceConsWi0Find.«arr_cons_wi_find».body c
        { st with env := ["a", "n", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWi0Find.Code.«arr_cons_wi_find_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0Find.Code.«arr_cons_wi_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := wfMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wfMs_free (wfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wfMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfMs_free (wfMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consAnyStop vf t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAnyStop vf t j = false) ∧ ¬ vf i > t ∧ vf i = i ∧ WiPairAt s.heap v i ((ys.drop i).take K)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, consAnyStop vf t j = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := 0) (c := c) (h := H2)
        wfMs_free (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel
        (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wfMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int i] := by simpa using hpg
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide,
          show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf i > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          refine ⟨_, _, _, rfl, by simp, fun _ => ?_⟩
          exact ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩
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
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_, pp, q, rfl, hpg', hqg⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ vf j = j := fun hc => by simp [hc] at ht
              simp [consAnyStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq, hw⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hgt, heq, hw⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hgt⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWi0Find.«arr_cons_wi_find») rfl rfl hb, ho, hspec⟩

/-!
### 配列の `each_slice(n).with_index` の `find` を利用者の `break` で抜ける

`arr_slice_wi_find(a, n, t)` は `a.each_slice(n).with_index.find { |s, i| break nil if i > t; s[0] == i }`。配列の `each_slice(n)` の
Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`arr_slice_wi_chunkStopsE`）を `enumr_find_TXB` に重ねる。
`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- **`arr_slice_wi_find` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_wi_find(ys, n, t)`（`0 < n < 2^62`）は、
`n` 個ずつの区切りを 0 から数えた番号と組にして先頭から見て、番号が `t` より大きくなる前に先頭が番号と等しい `i` 番目の区切りに出会えば、
組 `[区切り, i]`（区切りは `sliceAt ys n i`）の配列を返す。出会う前に番号が `t` より大きくなれば（`break nil`）、またはどちらもなければ
nil を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_slice_wi_find_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ r st', table wfMs (kk + 8) "arr_slice_wi_find" [.ref "Array" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < sliceLen ys.length n.toNat, sliceIdxStop (fun j => vf (j * n.toNat)) t j = false) ∨
          ∃ i < sliceLen ys.length n.toNat, (∀ j < i, sliceIdxStop (fun j => vf (j * n.toNat)) t j = false) ∧ (i : Int) > t)) ∨
        ∃ i < sliceLen ys.length n.toNat, (∀ j < i, sliceIdxStop (fun j => vf (j * n.toNat)) t j = false) ∧ ¬ (i : Int) > t ∧ vf (i * n.toNat) = i ∧
          WiPairAt st'.heap r i (sliceAt ys n.toNat i)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let g : Nat → Int := fun j => vf (j * K)
  let S := sliceLen ys.length K
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, sliceIdxStop g t j = false) ∨ ∃ i < S, (∀ j < i, sliceIdxStop g t j = false) ∧ (i : Int) > t)) ∨
      ∃ i < S, (∀ j < i, sliceIdxStop g t j = false) ∧ ¬ (i : Int) > t ∧ g i = i ∧ WiPairAt H r i (sliceAt ys K i)
  have hb : ∃ r S2, denote (table wfMs (kk + 7)) ArrRangeSliceConsWi0Find.«arr_slice_wi_find».body c
        { st with env := ["a", "n", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWi0Find.Code.«arr_slice_wi_find_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0Find.Code.«arr_slice_wi_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := wfMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wfMs_free (wfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wfMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfMs_free (wfMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceIdxStop g t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceIdxStop g t j = false) ∧ ¬ (i : Int) > t ∧ g i = i ∧ WiPairAt s.heap v i (sliceAt ys K i)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceIdxStop g t j = false) ∧ (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_wi_chunkStopsE (W := fun _ => False) (k := kk + 2) (a := w) (b := n0) (p := pa) (off := 0) (c := c)
        (h := H2) wfMs_free (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) id id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel)
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wfMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int i] := by simpa using hpg
        have hiL : i * K < ys.length := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_zero (ys := ys) hK hiL
        have hval := hv (i * K) hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide,
          show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          refine ⟨_, _, _, rfl, by simp, fun _ => ?_⟩
          exact ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_, pp, q, rfl, hpg', hqg⟩
            exact Decidable.byContradiction fun hc => by simp [g, hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ g j = j := fun hc => by simp [g] at hc; simp [hc] at ht
              simp [sliceIdxStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq, hw⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hgt, heq, hw⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hgt⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWi0Find.«arr_slice_wi_find») rfl rfl hb, ho, hspec⟩

/-!
### Range の `each_cons(n).with_index` の `find` を利用者の `break` で抜ける

`range_cons_wi_find(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).with_index.find { |w, i| break nil if w[0] > t; i == u }`。Range の
`each_cons(n)` の Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE`）を
`enumr_find_TXB` に重ねる。
-/

/-- **`range_cons_wi_find` の仕様**: `range_cons_wi_find(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を 0 から
数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも番号が `u` の窓にも出会わないか、先に先頭が `t` より大きい窓に出会えば
（`break nil`）nil を返す。先に番号が `u` の窓（`i` 番目）に出会えば、組 `[窓, i]`（窓は `lo + i` からの `n` 個）の配列を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_cons_wi_find_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ r st', table wfMs (kk + 8) "range_cons_wi_find" [.int lo, .int hi, .int n, .int t, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < rangeLen lo hi false + 1 - n.toNat, consAllStop lo t u j = false) ∨
          ∃ i < rangeLen lo hi false + 1 - n.toNat, (∀ j < i, consAllStop lo t u j = false) ∧ lo + (i : Int) > t)) ∨
        ∃ i < rangeLen lo hi false + 1 - n.toNat, (∀ j < i, consAllStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧
          (i : Int) = u ∧ WiPairAt st'.heap r i (((rangeVals lo hi false).drop i).take n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, consAllStop lo t u j = false) ∨
        ∃ i < S, (∀ j < i, consAllStop lo t u j = false) ∧ lo + (i : Int) > t)) ∨
      ∃ i < S, (∀ j < i, consAllStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ (i : Int) = u ∧
        WiPairAt H r i (((rangeVals lo hi false).drop i).take K)
  have hb : ∃ r S2, denote (table wfMs (kk + 7)) ArrRangeSliceConsWi0Find.«range_cons_wi_find».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWi0Find.Code.«range_cons_wi_find_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0Find.Code.«range_cons_wi_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := wfMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfMs_free (wfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wfMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfMs_free (wfMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consAllStop lo t u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAllStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ (i : Int) = u ∧
        WiPairAt s.heap v i (((rangeVals lo hi false).drop i).take K)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, consAllStop lo t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wfMs_free (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wfMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int i] := by simpa using hpg
        have hjL : i < L := by omega
        have hidx := arrIndex_window_range_zero (lo := lo) (hi := hi) hK hjL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          refine ⟨_, _, _, rfl, by simp, fun _ => ?_⟩
          exact ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_, pp, q, rfl, hpg', hqg⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : (j : Int) ≠ u := fun hc => by simp [hc] at ht
              simp [consAllStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq, hw⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hgt, heq, hw⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hgt⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWi0Find.«range_cons_wi_find») rfl rfl hb, ho, hspec⟩

/-!
### Range の `each_slice(n).with_index` の `find` を利用者の `break` で抜ける

`range_slice_wi_find(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).with_index.find { |s, i| break nil if s[0] > t; i >= u }`。Range の
`each_slice(n)` の Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`range_slice_wi_chunkStopsE`）を
`enumr_find_TXB` に重ねる。`i` 番目の区切りの先頭は `sliceHead lo n i`（`lo + i * n`）。
-/

/-- `range_slice_wi_find` で止まる区切り: 先頭が `t` より大きいか、番号が `u` 以上。 -/
def sliceFindStop (lo : Int) (K : Nat) (t u : Int) (j : Nat) : Bool := decide (sliceHead lo K j > t) || decide ((j : Int) ≥ u)

/-- **`range_slice_wi_find` の仕様**: `range_slice_wi_find(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに区切って
0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りにも番号が `u` 以上の区切りにも出会わないか、先に先頭が `t` より
大きい区切りに出会えば（`break nil`）nil を返す。先に番号が `u` 以上の区切り（`i` 番目）に出会えば、組 `[区切り, i]`（区切りは
`sliceAt (rangeVals lo hi false) n i`）の配列を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_slice_wi_find_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ r st', table wfMs (kk + 8) "range_slice_wi_find" [.int lo, .int hi, .int n, .int t, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < sliceLen (rangeLen lo hi false) n.toNat, sliceFindStop lo n.toNat t u j = false) ∨
          ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStop lo n.toNat t u j = false) ∧ sliceHead lo n.toNat i > t)) ∨
        ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStop lo n.toNat t u j = false) ∧ ¬ sliceHead lo n.toNat i > t ∧
          (i : Int) ≥ u ∧ WiPairAt st'.heap r i (sliceAt (rangeVals lo hi false) n.toNat i)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := sliceLen L K
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, sliceFindStop lo K t u j = false) ∨
        ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ sliceHead lo K i > t)) ∨
      ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ (i : Int) ≥ u ∧
        WiPairAt H r i (sliceAt (rangeVals lo hi false) K i)
  have hb : ∃ r S2, denote (table wfMs (kk + 7)) ArrRangeSliceConsWi0Find.«range_slice_wi_find».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWi0Find.Code.«range_slice_wi_find_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0Find.Code.«range_slice_wi_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := wfMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wfMs_free (wfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wfMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wfMs_free (wfMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceFindStop lo K t u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceFindStop lo K t u j = false) ∧ ¬ sliceHead lo K i > t ∧ (i : Int) ≥ u ∧
        WiPairAt s.heap v i (sliceAt (rangeVals lo hi false) K i)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceFindStop lo K t u j = false) ∧ sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wfMs_free (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) (wfMs_nodef _ (by simp)) id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wfMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int i] := by simpa using hpg
        have hiL : i * K < L := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_range_zero (lo := lo) (hi := hi) hK hiL
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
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
          refine ⟨_, _, _, rfl, by simp, fun _ => ?_⟩
          exact ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_, pp, q, rfl, hpg', hqg⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ (j : Int) ≥ u := fun hc => by simp [hc] at ht
              simp [sliceFindStop]
              omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq, hw⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hgt, heq, hw⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hgt⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWi0Find.«range_slice_wi_find») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.ArrRangeSliceConsWi0Find
