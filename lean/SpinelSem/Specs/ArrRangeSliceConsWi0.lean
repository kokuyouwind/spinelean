import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeSliceConsWi0
import SpinelSem.SliceConsWiLemmas
import SpinelSem.WithIndexNoArgLemmas
import SpinelSem.EnumrTwoFindIndexBreakLemmas
import SpinelSem.EnumrTwoCountLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak
import SpinelSem.Specs.RangeSliceConsAllNoneBreak

/-!
# tests/programs/arr_range_slice_cons_wi0.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeSliceConsWi0.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeSliceConsWi0.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeSliceConsWi0.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeSliceConsWi0

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_slice_cons_wi0.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeSliceConsWi0.program =
      { stdout := "true\nfalse\n12\nfalse\n1\nnil\nnil\nfalse\ntrue\n2\n2\n7\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal_brk breakPredVal_hit
  breakPredVal_none)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero arrIndex_window_range_zero)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (breakCntVal cntPos cntPos_succ breakCntVal_brk breakCntVal_none)

/-- arr_range_slice_cons_wi0.rb のメソッド表。 -/
def wi0Ms : Methods := [ArrRangeSliceConsWi0.«arr_cons_wi_any», ArrRangeSliceConsWi0.«arr_slice_wi_index»,
  ArrRangeSliceConsWi0.«range_cons_wi_all», ArrRangeSliceConsWi0.«range_slice_wi_count»]

theorem wi0Ms_free : EnumrFree wi0Ms := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wi0Ms_nodef (f : String)
    (hf : f ∈ ["Array#each_cons", "Array#each_slice", "Range#each_cons", "Range#each_slice", "Array#each_cons&",
      "Range#each_cons&", "Range#each_slice&", "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#%each_pack&",
      "Enumerator#any?&", "Enumerator#all?&", "Enumerator#find_index&", "Enumerator#count&"]) :
    NoDef wi0Ms f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `with_index` の組 `[x0, x1]`（番地 `p`）は、番号 `off + i` と、中の Enumerator が渡す値 `x0` の組。 -/
theorem wiR_get {R0 : Nat → Heap → Value → Prop} {off : Int} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : wiR R0 off lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) : x1 = .int (off + i) ∧ R0 i H x0 := by
  obtain ⟨q, x, hq, -, hg, hx⟩ := hR
  cases hq
  rw [hp] at hg
  simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hg
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, hx⟩

/-!
### 配列の `each_cons(n).with_index` の `any?` を利用者の `break` で抜ける

`arr_cons_wi_any(a, n, t)` は `a.each_cons(n).with_index.any? { |w, i| break w[0] if w[0] > t; w[0] == i }`。配列の `each_cons(n)` の
Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`arr_cons_wi_chunkStopsE`、番号は 0 から）を
`enumr_pred_twoTXB` に重ねる。
-/

/-- `arr_cons_wi_any` で止まる窓: 先頭が `t` より大きいか、番号と等しい。 -/
def consAnyStop (vf : Nat → Int) (t : Int) (j : Nat) : Bool := decide (vf j > t) || decide (vf j = j)

/-- **`arr_cons_wi_any` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_wi_any(ys, n, t)`（`0 < n < 2^62`）は、
長さ `n` の窓を 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも先頭が番号と等しい窓にも出会わなければ false を、
先に先頭が `t` より大きい窓に出会えばその先頭を（`break w[0]`）、先に先頭が番号と等しい窓に出会えば true を返す（`breakPredVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_cons_wi_any_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table wi0Ms (kk + 8) "arr_cons_wi_any" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (vf j > t)) (fun j => decide (vf j = j)) false (fun j => .int (vf j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hb : ∃ S2, denote (table wi0Ms (kk + 7)) ArrRangeSliceConsWi0.«arr_cons_wi_any».body c
        { st with env := ["a", "n", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf j > t)) (fun j => decide (vf j = j)) false (fun j => .int (vf j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWi0.Code.«arr_cons_wi_any_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0.Code.«arr_cons_wi_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := wi0Ms) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wi0Ms_free (wi0Ms_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wi0Ms) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wi0Ms_free (wi0Ms_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consAnyStop vf t j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAnyStop vf t j = false) ∧ ¬ vf i > t ∧ vf i = i
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (vf i)) ∧ (∀ j < i, consAnyStop vf t j = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (p := pa) (off := 0) (c := c) (h := H2)
        wi0Ms_free (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) id id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK hK' hfuel
        (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := w) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (wi0Ms_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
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
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok,
            Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ vf j = j := fun hc => by simp [hc] at ht
              simp [consAnyStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hiS hpre (by simpa using hgt) (by simp; omega)]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hiS hpre (by simpa using hgt)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWi0.«arr_cons_wi_any») rfl rfl hb, ho⟩

/-!
### 配列の `each_slice(n).with_index` の `find_index` を利用者の `break` で抜ける

`arr_slice_wi_index(a, n, t)` は `a.each_slice(n).with_index.find_index { |s, i| break nil if i > t; s[0] == i }`。配列の
`each_slice(n)` の Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`arr_slice_wi_chunkStopsE`）を
`enumr_find_index_twoTXB` に重ねる。`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- `arr_slice_wi_index` で止まる区切り: 番号が `t` より大きいか、先頭が番号と等しい。 -/
def sliceIdxStop (g : Nat → Int) (t : Int) (j : Nat) : Bool := decide ((j : Int) > t) || decide (g j = j)

/-- **`arr_slice_wi_index` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_wi_index(ys, n, t)`
（`0 < n < 2^62`）は、`n` 個ずつの区切りを 0 から数えた番号と組にして先頭から見て、番号が `t` より大きくなる前に先頭が番号と等しい
区切り（`j` 番目）に出会えば `j` を、出会う前に番号が `t` より大きくなれば nil を（`break nil`）、どちらもなければ nil を返す
（`breakIdxVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem arr_slice_wi_index_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table wi0Ms (kk + 8) "arr_slice_wi_index" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (breakIdxVal (sliceLen ys.length n.toNat) (fun j => decide ((j : Int) > t)) (fun j => decide ((vf (j * n.toNat)) = j))), st')
        ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table wi0Ms (kk + 7)) ArrRangeSliceConsWi0.«arr_slice_wi_index».body c
        { st with env := ["a", "n", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (breakIdxVal S (fun j => decide ((j : Int) > t)) (fun j => decide (g j = j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWi0.Code.«arr_slice_wi_index_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0.Code.«arr_slice_wi_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := wi0Ms) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) wi0Ms_free (wi0Ms_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wi0Ms) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wi0Ms_free (wi0Ms_nodef _ (by simp))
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
      ∀ j < i, sliceIdxStop g t j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, sliceIdxStop g t j = false) ∧ ¬ (i : Int) > t ∧ g i = i
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, sliceIdxStop g t j = false) ∧ (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_wi_chunkStopsE (W := fun _ => False) (k := kk + 2) (a := w) (b := n0) (p := pa) (off := 0) (c := c)
        (h := H2) wi0Ms_free (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) id id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list ha _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel)
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := w) (h := H2)
      (wi0Ms_nodef _ (by simp)) hW0.obj.valsTwo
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
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide,
          show ("t" == "a") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : (i : Int) > t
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
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [g, hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ g j = j := fun hc => by simp [g] at hc; simp [hc] at ht
              simp [sliceIdxStop]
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
  exact ⟨_, table_call (m := ArrRangeSliceConsWi0.«arr_slice_wi_index») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(n).with_index` の `all?` を利用者の `break` で抜ける

`range_cons_wi_all(lo, hi, n, t, u)` は `(lo..hi).each_cons(n).with_index.all? { |w, i| break i if w[0] > t; i != u }`。Range の
`each_cons(n)` の Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`range_cons_wi_chunkStopsE`）を
`enumr_pred_twoTXB` に重ねる。
-/

/-- `range_cons_wi_all` で止まる窓: 先頭が `t` より大きいか、番号が `u` と等しい。 -/
def consAllStop (lo t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide ((j : Int) = u)

/-- **`range_cons_wi_all` の仕様**: `range_cons_wi_all(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` の長さ `n` の窓を 0 から
数えた番号と組にして先頭から見て、先頭が `t` より大きい窓にも番号が `u` の窓にも出会わなければ true を、先に先頭が `t` より大きい窓
（`j` 番目）に出会えば `j` を（`break i`）、先に番号が `u` の窓に出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_cons_wi_all_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wi0Ms (kk + 8) "range_cons_wi_all" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false + 1 - n.toNat) (fun j => decide (lo + j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := L + 1 - K
  have hb : ∃ S2, denote (table wi0Ms (kk + 7)) ArrRangeSliceConsWi0.«range_cons_wi_all».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (lo + j > t)) (fun j => decide ((j : Int) = u)) true (fun j => .int j)), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWi0.Code.«range_cons_wi_all_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0.Code.«range_cons_wi_all», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := wi0Ms) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wi0Ms_free (wi0Ms_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wi0Ms) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wi0Ms_free (wi0Ms_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, consAllStop lo t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, consAllStop lo t u j = false) ∧ ¬ lo + (i : Int) > t ∧ (i : Int) = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int i) ∧ (∀ j < i, consAllStop lo t u j = false) ∧ lo + (i : Int) > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wi0Ms_free (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) id (fun _ _ h => h)
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel (fun j hj => by simpa using hfit j (by omega)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := w) (h := H2) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (wi0Ms_nodef _ (by simp [blockName])) hW0.obj.valsTwo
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
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("w" == "i") = false by decide]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "w") E0 = E0 := by simp [E0, List.filter]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (by rfl) hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx]
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "w") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide, show ("t" == "u") = false by decide,
          show ("u" == "i") = false by decide, show ("u" == "w") = false by decide, show ("u" == "lo") = false by decide, show ("u" == "hi") = false by decide, show ("u" == "n") = false by decide, show ("u" == "t") = false by decide, show ("u" == "u") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_ne, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : (j : Int) ≠ u := fun hc => by simp [hc] at ht
              simp [consAllStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hiS hpre (by simpa using hgt) (by simp; omega)]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hiS hpre (by simpa using hgt)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWi0.«range_cons_wi_all») rfl rfl hb, ho⟩

/-!
### Range の `each_slice(n).with_index` の `count` を利用者の `break` で抜ける

`range_slice_wi_count(lo, hi, n, t, u)` は `(lo..hi).each_slice(n).with_index.count { |s, i| break s[0] if s[0] > t; i < u }`。Range の
`each_slice(n)` の Enumerator に引数なしの `with_index` を重ねた Enumerator の `%each_pack`（`range_slice_wi_chunkStopsE`）を
`enumr_count_twoTX` に重ねる。`i` 番目の区切りの先頭は `sliceHead lo n i`（`lo + i * n`）。
-/

/-- **`range_slice_wi_count` の仕様**: `range_slice_wi_count(lo, hi, n, t, u)`（`0 < n < 2^62`）は、Range `lo..hi` を `n` 個ずつに
区切って 0 から数えた番号と組にして先頭から見て、先頭が `t` より大きい区切りに出会わなければ番号が `u` より小さい区切りの数を、出会えば
最初のその先頭を（`break s[0]`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの
整数がモードに収まること。 -/
theorem range_slice_wi_count_call (kk : Nat) (lo hi n t u : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (j : Int)) :
    ∃ st', table wi0Ms (kk + 8) "range_slice_wi_count" [.int lo, .int hi, .int n, .int t, .int u] c st =
      (.ok (breakCntVal (sliceLen (rangeLen lo hi false) n.toNat) (fun j => decide (sliceHead lo n.toNat j > t)) (fun j => decide ((j : Int) < u)) (fun j => .int (sliceHead lo n.toNat j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let S := sliceLen L K
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table wi0Ms (kk + 7)) ArrRangeSliceConsWi0.«range_slice_wi_count».body c
        { st with env := ["lo", "hi", "n", "t", "u"].zip [Value.int lo, .int hi, .int K, .int t, .int u] } =
        (.ok (breakCntVal S (fun j => decide (sliceHead lo K j > t)) (fun j => decide ((j : Int) < u)) (fun j => .int (sliceHead lo K j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsWi0.Code.«range_slice_wi_count_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsWi0.Code.«range_slice_wi_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("n", Value.int K), ("t", Value.int t),
      ("u", Value.int u)] : Env) = E0 from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hhi, bindO_ok, rangeM_run, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := wi0Ms) (k := kk + 5) (lo := lo) (up := hi)
      (x := false) (c := c) (st := { st with env := E0 }) (n := K) wi0Ms_free (wi0Ms_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := wi0Ms) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) wi0Ms_free (wi0Ms_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, decide (sliceHead lo K j > t) = false) ∧ m = cntPos i (fun j => decide ((j : Int) < u))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (sliceHead lo K i)) ∧ (∀ j < i, decide (sliceHead lo K j > t) = false) ∧
        sliceHead lo K i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_wi_chunkStopsE (W := fun _ => False) (k := kk) (a := w) (b := n0) (off := 0) (c := c) (h := H2)
        wi0Ms_free (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) (wi0Ms_nodef _ (by simp)) id
        (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hK hK' hfuel
        (fun j hj => by simpa using hfit j (Nat.le_trans hj (sliceLen_le hK))))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := w) (h := H2)
      (wi0Ms_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j (Nat.le_trans hj (sliceLen_le hK)))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm⟩ _ hR hp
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
        simp -implicitDefEqProofs only [hEf, E0, List.lookup, show ("t" == "i") = false by decide, show ("t" == "s") = false by decide, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide, show ("t" == "n") = false by decide, show ("t" == "t") = true by decide, show ("t" == "u") = false by decide,
          show ("u" == "i") = false by decide, show ("u" == "s") = false by decide, show ("u" == "lo") = false by decide, show ("u" == "hi") = false by decide, show ("u" == "n") = false by decide, show ("u" == "t") = false by decide, show ("u" == "u") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : sliceHead lo K i > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok,
            Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "i") = false by decide,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (by rfl) hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, List.filter, E0], i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_lt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, List.lookup, List.filter, E0], ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simpa using hgt
          · rw [hm, cntPos_succ]
            by_cases hl : (i : Int) < u <;> simp [hl])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_none hpre, hm]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre (by simpa using hgt)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsWi0.«range_slice_wi_count») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrRangeSliceConsWi0
