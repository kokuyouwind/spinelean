import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeSliceConsWiOffFind
import SpinelSem.Specs.ArrRangeSliceConsWiOff

/-!
# tests/programs/arr_range_slice_cons_wi_off_find.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeSliceConsWiOffFind.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeSliceConsWiOffFind.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeSliceConsWiOffFind.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeSliceConsWiOffFind

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_slice_cons_wi_off_find.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeSliceConsWiOffFind.program =
      { stdout := "[[4, 7], 4]\nnil\nnil\n1\n2\nnil\n[[3, 4], 12]\nnil\nnil\n[[7, 8, 9], 6]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (wiR_get)
open SpinelSem.Specs.ArrRangeSliceConsWiOff (consAnyStop)

/-- arr_range_slice_cons_wi_off_find.rb のメソッド表。 -/
def wofMs : Methods := [ArrRangeSliceConsWiOffFind.«arr_cons_wio_find», ArrRangeSliceConsWiOffFind.«arr_slice_wio_index»,
  ArrRangeSliceConsWiOffFind.«range_cons_wio_find», ArrRangeSliceConsWiOffFind.«range_slice_wio_find»]

theorem wofMs_free : EnumrFree wofMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wofMs_nodef (f : String)
    (hf : f ∈ ["Array#each_cons", "Array#each_slice", "Range#each_cons", "Range#each_slice", "Array#each_cons&",
      "Range#each_cons&", "Range#each_slice&", "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#%each_pack&",
      "Enumerator#find&", "Enumerator#find_index&"]) :
    NoDef wofMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[窓・区切り, m]` で、窓・区切りは番地 `q` の配列 `xs`。番号 `m` は `with_index(o)` が
`o` から数えた値なので負でもよい（`WiPairAt` は番号が 0 から数えた自然数の場合）。 -/
def WiPairAtO (H : Heap) (r : Value) (m : Int) (xs : List Value) : Prop :=
  ∃ p q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" q, .int m] ∧ arrGet H q = some xs

/-- 組はヒープの書き換えを受けない番地にあれば保たれる。 -/
theorem WiPairAtO.upd {H H' : Heap} {r : Value} {m : Int} {xs : List Value} (hu : HeapUpd (fun _ => False) H H')
    (h : WiPairAtO H r m xs) : WiPairAtO H' r m xs := by
  obtain ⟨p, q, hr, hp, hq⟩ := h
  exact ⟨p, q, hr, hu.arrGet id hp, hu.arrGet id hq⟩

/-- 番号が 0 から数えた自然数なら `WiPairAt` と同じ。 -/
theorem wiPairAtO_zero {H : Heap} {r : Value} {i : Nat} {xs : List Value} :
    WiPairAtO H r (0 + i) xs ↔ SpinelSem.Specs.ArrRangeSliceConsWi0Find.WiPairAt H r i xs := by
  simp [WiPairAtO, SpinelSem.Specs.ArrRangeSliceConsWi0Find.WiPairAt]

/-- `arr_slice_wio_index` で止まる区切り: `o` から数えた番号が `t` より大きいか、先頭が番号と等しい。 -/
def sliceIdxStopO (g : Nat → Int) (o t : Int) (j : Nat) : Bool := decide (o + (j : Int) > t) || decide (g j = o + j)

/-- `range_cons_wio_find` で止まる窓: 先頭が `t` より大きいか、`o` から数えた番号が `u`。 -/
def consFindStopO (lo o t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (o + (j : Int) = u)

/-- `range_slice_wio_find` で止まる区切り: 先頭が `t` より大きいか、`o` から数えた番号が `u` 以上。 -/
def sliceFindStopO (lo : Int) (K : Nat) (o t u : Int) (j : Nat) : Bool :=
  decide (sliceHead lo K j > t) || decide (o + (j : Int) ≥ u)

/-!
### 配列の `each_cons(n).with_index(off)` の `find` を利用者の `break` で抜ける

`arr_cons_wio_find(a, n, o, t)` は `a.each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; w[0] == i }`。配列の `each_cons(n)` の
Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE`、番号は `o` から）を `enumr_find_TXB`
に重ねる。返す組の番号は `o + i`（`WiPairAtO`）。
-/

/-- **`arr_cons_wio_find` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_wio_find(ys, n, o, t)`（`0 < n < 2^62`）は、
長さ `n` の窓を `o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも先頭が番号と等しい窓にも出会わないか、先に先頭が
`t` より大きい窓に出会えば（`break nil`）nil を返す。先に先頭が番号 `o + i` と等しい `i` 番目の窓に出会えば、組 `[窓, o + i]`（窓は `ys` の
`i` 番目からの `n` 個）の配列を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、`o` に要素の数までを足した整数がモードに
収まること。 -/
theorem arr_cons_wio_find_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ∃ r st', table wofMs (kk + 8) "arr_cons_wio_find" [.ref "Array" pa, .int n, .int o, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < ys.length + 1 - n.toNat, consAnyStop vf o t j = false) ∨
          ∃ i < ys.length + 1 - n.toNat, (∀ j < i, consAnyStop vf o t j = false) ∧ vf i > t)) ∨
        ∃ i < ys.length + 1 - n.toNat, (∀ j < i, consAnyStop vf o t j = false) ∧ ¬ vf i > t ∧ vf i = o + i ∧
          WiPairAtO st'.heap r (o + i) ((ys.drop i).take n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, consAnyStop vf o t j = false) ∨ ∃ i < S, (∀ j < i, consAnyStop vf o t j = false) ∧ vf i > t)) ∨
      ∃ i < S, (∀ j < i, consAnyStop vf o t j = false) ∧ ¬ vf i > t ∧ vf i = o + i ∧ WiPairAtO H r (o + i) ((ys.drop i).take K)
  have hb : ∃ r S2, denote (table wofMs (kk + 7)) ArrRangeSliceConsWiOffFind.«arr_cons_wio_find».body c
        { st with env := ["a", "n", "o", "t"].zip [Value.ref "Array" pa, .int K, .int o, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWiOffFind.Code.«arr_cons_wio_find_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWiOffFind.Code.«arr_cons_wio_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := wofMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wofMs_free (wofMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wofMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wofMs_free (wofMs_nodef _ (by simp))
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
      ∀ j < i, consAnyStop vf o t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAnyStop vf o t j = false) ∧ ¬ vf i > t ∧ vf i = o + i ∧ WiPairAtO s.heap v (o + i) ((ys.drop i).take K)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, consAnyStop vf o t j = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := o) (c := c) (h := H2)
        wofMs_free (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel
        (fun j hj => hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wofMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int (o + i)] := by simpa using hpg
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
          show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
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
            · have hne : ¬ vf j = o + j := fun hc => by simp [hc] at ht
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
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWiOffFind.«arr_cons_wio_find») rfl rfl hb, ho, hspec⟩

/-!
### 配列の `each_slice(n).with_index(off)` の `find_index` を利用者の `break` で抜ける

`arr_slice_wio_index(a, n, o, t)` は `a.each_slice(n).with_index(o).find_index { |s, i| break nil if i > t; s[0] == i }`。配列の
`each_slice(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`arr_slice_wi_chunkStopsE`）を
`enumr_find_index_twoTXB` に重ねる。`i` 番目の区切りの先頭は `ys` の `i * n` 番目。ブロックが見る番号は `o + i` だが、
`find_index` が返すのは 0 から数えた位置 `i`。
-/

/-- **`arr_slice_wio_index` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_wio_index(ys, n, o, t)`
（`0 < n < 2^62`）は、`n` 個ずつの区切りを `o` から数えた番号と組にして先頭から見て、番号が `t` より大きくなる前に先頭が番号と等しい
区切り（`j` 番目、番号は `o + j`）に出会えば位置 `j` を、出会う前に番号が `t` より大きくなれば nil を（`break nil`）、どちらもなければ
nil を返す（`breakIdxVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数と、`o` に要素の数までを
足した整数がモードに収まること。 -/
theorem arr_slice_wio_index_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (hfitI : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table wofMs (kk + 8) "arr_slice_wio_index" [.ref "Array" pa, .int n, .int o, .int t] c st =
      (.ok (breakIdxVal (sliceLen ys.length n.toNat) (fun j => decide (o + j > t)) (fun j => decide ((vf (j * n.toNat)) = o + j))), st')
        ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table wofMs (kk + 7)) ArrRangeSliceConsWiOffFind.«arr_slice_wio_index».body c
        { st with env := ["a", "n", "o", "t"].zip [Value.ref "Array" pa, .int K, .int o, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (o + j > t)) (fun j => decide (g j = o + j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWiOffFind.Code.«arr_slice_wio_index_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWiOffFind.Code.«arr_slice_wio_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := wofMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wofMs_free (wofMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wofMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wofMs_free (wofMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, sliceIdxStopO g o t j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, sliceIdxStopO g o t j = false) ∧ ¬ o + (i : Int) > t ∧ g i = o + i
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceIdxStopO g o t j = false) ∧ o + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_wi_chunkStopsE (W := fun _ => False) (k := kk + 2) (a := w) (b := n0) (p := pa) (off := o) (c := c)
        (h := H2) wofMs_free (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) id id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel)
        (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wofMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfitI j (Nat.le_trans hj (sliceLen_le hK)))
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
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "s") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide,
          show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : o + (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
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
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [g, hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ g j = o + j := fun hc => by simp [g] at hc; simp [hc] at ht
              simp [sliceIdxStopO]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre (by simp; omega) (by simp; omega)]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre (by simp; omega)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWiOffFind.«arr_slice_wio_index») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(n).with_index(off)` の `find` を利用者の `break` で抜ける

`range_cons_wio_find(lo, hi, n, o, t, u)` は `(lo..hi).each_cons(n).with_index(o).find { |w, i| break nil if w[0] > t; i == u }`。Range の
`each_cons(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE`）を
`enumr_find_TXB` に重ねる。
-/

/-- **`range_cons_wio_find` の仕様**: `range_cons_wio_find(lo, hi, n, o, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を
`o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも番号が `u` の窓にも出会わないか、先に先頭が `t` より大きい窓に
出会えば（`break nil`）nil を返す。先に番号 `o + i` が `u` の窓（`i` 番目）に出会えば、組 `[窓, o + i]`（窓は `lo + i` からの `n` 個）の
配列を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem range_cons_wio_find_call (kk : Nat) (lo hi n o t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (o + j)) :
    ∃ r st', table wofMs (kk + 8) "range_cons_wio_find" [.int lo, .int hi, .int n, .int o, .int t, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < rangeLen lo hi false + 1 - n.toNat, consFindStopO lo o t u j = false) ∨
          ∃ i < rangeLen lo hi false + 1 - n.toNat, (∀ j < i, consFindStopO lo o t u j = false) ∧ lo + (i : Int) > t)) ∨
        ∃ i < rangeLen lo hi false + 1 - n.toNat, (∀ j < i, consFindStopO lo o t u j = false) ∧ ¬ lo + (i : Int) > t ∧
          o + (i : Int) = u ∧ WiPairAtO st'.heap r (o + i) (((rangeVals lo hi false).drop i).take n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, consFindStopO lo o t u j = false) ∨
        ∃ i < S, (∀ j < i, consFindStopO lo o t u j = false) ∧ lo + (i : Int) > t)) ∨
      ∃ i < S, (∀ j < i, consFindStopO lo o t u j = false) ∧ ¬ lo + (i : Int) > t ∧ o + (i : Int) = u ∧
        WiPairAtO H r (o + i) (((rangeVals lo hi false).drop i).take K)
  have hb : ∃ r S2, denote (table wofMs (kk + 7)) ArrRangeSliceConsWiOffFind.«range_cons_wio_find».body c
        { st with env := ["lo", "hi", "n", "o", "t", "u"].zip [Value.int lo, .int hi, .int K, .int o, .int t, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWiOffFind.Code.«range_cons_wio_find_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWiOffFind.Code.«range_cons_wio_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := wofMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wofMs_free (wofMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wofMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wofMs_free (wofMs_nodef _ (by simp))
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
      ∀ j < i, consFindStopO lo o t u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consFindStopO lo o t u j = false) ∧ ¬ lo + (i : Int) > t ∧ o + (i : Int) = u ∧
        WiPairAtO s.heap v (o + i) (((rangeVals lo hi false).drop i).take K)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, consFindStopO lo o t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := o) (c := c) (h := H2)
        wofMs_free (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wofMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int (o + i)] := by simpa using hpg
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
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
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
            · have hne : o + (j : Int) ≠ u := fun hc => by simp [hc] at ht
              simp [consFindStopO]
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
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWiOffFind.«range_cons_wio_find») rfl rfl hb, ho, hspec⟩

/-!
### Range の `each_slice(n).with_index(off)` の `find` を利用者の `break` で抜ける

`range_slice_wio_find(lo, hi, n, o, t, u)` は `(lo..hi).each_slice(n).with_index(o).find { |s, i| break nil if s[0] > t; i >= u }`。Range の
`each_slice(n)` の Enumerator に `with_index(o)` を重ねた Enumerator の `%each_pack`（`range_slice_wi_chunkStopsE`）を
`enumr_find_TXB` に重ねる。`i` 番目の区切りの先頭は `sliceHead lo n i`（`lo + i * n`）。
-/

/-- **`range_slice_wio_find` の仕様**: `range_slice_wio_find(lo, hi, n, o, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに
区切って `o` から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りにも番号が `u` 以上の区切りにも出会わないか、先に先頭が
`t` より大きい区切りに出会えば（`break nil`）nil を返す。先に番号 `o + i` が `u` 以上の区切り（`i` 番目）に出会えば、組
`[区切り, o + i]`（区切りは `sliceAt (rangeVals lo hi false) n i`）の配列を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、`o` に要素の数までを足した整数がモードに収まること。 -/
theorem range_slice_wio_find_call (kk : Nat) (lo hi n o t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (o + j)) :
    ∃ r st', table wofMs (kk + 8) "range_slice_wio_find" [.int lo, .int hi, .int n, .int o, .int t, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < sliceLen (rangeLen lo hi false) n.toNat, sliceFindStopO lo n.toNat o t u j = false) ∨
          ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStopO lo n.toNat o t u j = false) ∧ sliceHead lo n.toNat i > t)) ∨
        ∃ i < sliceLen (rangeLen lo hi false) n.toNat, (∀ j < i, sliceFindStopO lo n.toNat o t u j = false) ∧ ¬ sliceHead lo n.toNat i > t ∧
          o + (i : Int) ≥ u ∧ WiPairAtO st'.heap r (o + i) (sliceAt (rangeVals lo hi false) n.toNat i)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := sliceLen L K
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, sliceFindStopO lo K o t u j = false) ∨
        ∃ i < S, (∀ j < i, sliceFindStopO lo K o t u j = false) ∧ sliceHead lo K i > t)) ∨
      ∃ i < S, (∀ j < i, sliceFindStopO lo K o t u j = false) ∧ ¬ sliceHead lo K i > t ∧ o + (i : Int) ≥ u ∧
        WiPairAtO H r (o + i) (sliceAt (rangeVals lo hi false) K i)
  have hb : ∃ r S2, denote (table wofMs (kk + 7)) ArrRangeSliceConsWiOffFind.«range_slice_wio_find».body c
        { st with env := ["lo", "hi", "n", "o", "t", "u"].zip [Value.int lo, .int hi, .int K, .int o, .int t, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsWiOffFind.Code.«range_slice_wio_find_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWiOffFind.Code.«range_slice_wio_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("o", Value.int o), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := wofMs) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wofMs_free (wofMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wofMs) (k := kk + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wofMs_free (wofMs_nodef _ (by simp))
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
      ∀ j < i, sliceFindStopO lo K o t u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, sliceFindStopO lo K o t u j = false) ∧ ¬ sliceHead lo K i > t ∧ o + (i : Int) ≥ u ∧
        WiPairAtO s.heap v (o + i) (sliceAt (rangeVals lo hi false) K i)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceFindStopO lo K o t u j = false) ∧ sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := o) (c := c) (h := H2)
        wofMs_free (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) (wofMs_nodef _ (by simp)) id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := w) (h := H2)
      (wofMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hw⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, hw.upd hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨pp, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        have hpg' : arrGet s.heap pp = some [.ref "Array" q, .int (o + i)] := by simpa using hpg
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
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "o") = false by decide, show ("t" == "t") = true by decide]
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
            · have hne : ¬ o + (j : Int) ≥ u := fun hc => by simp [hc] at ht
              simp [sliceFindStopO]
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
  exact ⟨r, _, table_call (m := ArrRangeSliceConsWiOffFind.«range_slice_wio_find») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.ArrRangeSliceConsWiOffFind
