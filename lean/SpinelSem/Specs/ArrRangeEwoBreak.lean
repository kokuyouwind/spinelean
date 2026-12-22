import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeEwoBreak
import SpinelSem.Specs.EwoTwoApply
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak
import SpinelSem.Specs.RangeSliceConsWiOffIndex

/-!
# tests/programs/arr_range_ewo_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeEwoBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeEwoBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeEwoBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeEwoBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_ewo_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeEwoBreak.program =
      { stdout := "true\nfalse\n-4\nfalse\n2\n-1\n0\n2\nnil\nnil\ntrue\nfalse\n0\ntrue\n3\n2\n2\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.EwoTwoApply (ewoR_get)

/-- arr_range_ewo_break.rb のメソッド表。 -/
def ebMs : Methods := [ArrRangeEwoBreak.«arr_ewo_any_brk», ArrRangeEwoBreak.«arr_ewo_count_brk»,
  ArrRangeEwoBreak.«range_ewo_index_brk», ArrRangeEwoBreak.«range_ewo_all_brk», ArrRangeEwoBreak.«collect_until»]

theorem ebMs_free : EnumrFree ebMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ebMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_object", "Range#each_with_object", "Enumerator#any?&", "Enumerator#all?&",
      "Enumerator#count&", "Enumerator#find_index&", "Enumerator#%each_pack&", "Array#<<", "Array#size"]) :
    NoDef ebMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 配列の `each_with_object(k)` の Enumerator の `any?` を利用者の `break` で抜ける

`arr_ewo_any_brk(xs, k)` は `xs.each_with_object(k).any? { |x, m| break x if x < 0; x > m }`。配列の `each_with_object(k)` の
Enumerator の `%each_pack`（`arr_ewo_pack_stopsE`。`i` 番目に組 `[xs[i], k]` を渡す）を、利用者のブロックの `break` を通す
`enumr_pred_twoTXB` に重ねる（配列はヒープを戻す必要がないので `B`・`X` は偽）。
-/

/-- **`arr_ewo_any_brk` の仕様**: 番地 `pa` の整数の配列 `xs` について、`arr_ewo_any_brk(xs, k)` は、要素を先頭から見て、負の要素にも
`k` より大きい要素にも出会わなければ false を、先に負の要素に出会えばその要素を（`break x`）、先に `k` より大きい要素に出会えば true を
返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_ewo_any_brk_call (kk pa : Nat) (xs : List Int) (k : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ebMs (kk + 8) "arr_ewo_any_brk" [.ref "Array" pa, .int k] c st =
      (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > k)) false
        (fun j => .int (xs.getD j 0))), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ebMs (kk + 7)) ArrRangeEwoBreak.«arr_ewo_any_brk».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int k] } =
        (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > k)) false
          (fun j => .int (xs.getD j 0))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoBreak.Code.«arr_ewo_any_brk_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int k)]
    simp only [ArrRangeEwoBreak.Code.«arr_ewo_any_brk», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("k", Value.int k)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int k) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ebMs) (k := kk + 5) (b := pa) (g := .int k) (c := c)
      (st := { st with env := E0 }) ebMs_free (ebMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
    let hit : Nat → Bool := fun j => decide (xs.getD j 0 > k)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (xs.getD i 0)) ∧ (∀ j < i, (brk j || hit j) = false) ∧
        brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun _ => False) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        ebMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ebMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hgd : xs.getD i 0 = xs[i] := by simp [hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "m") = false by decide, evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error,
            show ("x" == "m") = false by decide]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi', by rw [hgd], hJ,
            by simp [brk, List.getElem?_eq_getElem hi', hneg]⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg], ?_⟩
            by_cases hk : k < xs[i]
            · simpa [hit, List.getElem?_eq_getElem hi'] using hk
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : k < xs[j]
              · simp [hk] at ht
              · simp [brk, hit, List.getElem?_eq_getElem hi']; omega)
    have hS : (xs.map Value.int).length = xs.length := by simp
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j (by rw [hS]; exact hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoBreak.«arr_ewo_any_brk») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(k)` の Enumerator の `count` を利用者の `break` で抜ける

`arr_ewo_count_brk(xs, k)` は `xs.each_with_object(k).count { |x, m| break -1 if x == 0; x > m }`。`arr_ewo_pack_stopsE` を
`enumr_count_twoTX` に重ねる。
-/

/-- **`arr_ewo_count_brk` の仕様**: 番地 `pa` の整数の配列 `xs` について、`arr_ewo_count_brk(xs, k)` は、0 の要素がなければ `k` より
大きい要素の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem arr_ewo_count_brk_call (kk pa : Nat) (xs : List Int) (k : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table ebMs (kk + 8) "arr_ewo_count_brk" [.ref "Array" pa, .int k] c st =
      (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 = 0)) (fun j => decide (xs.getD j 0 > k))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ebMs (kk + 7)) ArrRangeEwoBreak.«arr_ewo_count_brk».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int k] } =
        (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 = 0)) (fun j => decide (xs.getD j 0 > k))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoBreak.Code.«arr_ewo_count_brk_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int k)]
    simp only [ArrRangeEwoBreak.Code.«arr_ewo_count_brk», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("k", Value.int k)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int k) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ebMs) (k := kk + 5) (b := pa) (g := .int k) (c := c)
      (st := { st with env := E0 }) ebMs_free (ebMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 = 0)
    let hit : Nat → Bool := fun j => decide (xs.getD j 0 > k)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun _ => False) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        ebMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (ebMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "m") = false by decide, evalBinOp_eq, liftE, bindO_ok]
        by_cases hz : xs[i] = 0
        · right; left
          simp only [decide_eq_true hz, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi', rfl, hJ,
            by simp [brk, List.getElem?_eq_getElem hi', hz]⟩⟩
        · left
          simp only [decide_eq_false hz, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, List.lookup, E0], ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, List.getElem?_eq_getElem hi', hz]
          · rw [hm, cntPos_succ]
            by_cases hk : k < xs[i] <;> simp [hk, hit, List.getElem?_eq_getElem hi'])
    have hS : (xs.map Value.int).length = xs.length := by simp
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j (by rw [hS]; exact hj)), hm, hS]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoBreak.«arr_ewo_count_brk») rfl rfl hb, ho⟩

/-!
### Range の `each_with_object(k)` の Enumerator の `find_index` を利用者の `break` で抜ける

`range_ewo_index_brk(lo, up, k)` は `(lo..up).each_with_object(k).find_index { |x, m| break nil if x < 0; x == m }`。Range の
`each_with_object(k)` の Enumerator の `%each_pack`（`range_ewo_pack_stopsE`。`i` 番目に組 `[lo + i, k]` を渡す）を
`enumr_find_index_twoTXB` に重ねる。
-/

/-- **`range_ewo_index_brk` の仕様**: `range_ewo_index_brk(lo, up, k)` は、Range `lo..up` の値を先頭から見て、負の値に出会う前に `k`
（`i` 番目）に出会えば位置 `i` を、先に負の値に出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_ewo_index_brk_call (kk : Nat) (lo up k : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table ebMs (kk + 8) "range_ewo_index_brk" [.int lo, .int up, .int k] c st =
      (.ok (breakIdxVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) < 0))
        (fun j => decide (lo + (j : Int) = k))), st') ∧ st'.out = st.out := by
  let L := rangeLen lo up false
  let brk : Nat → Bool := fun j => decide (lo + (j : Int) < 0)
  let hit : Nat → Bool := fun j => decide (lo + (j : Int) = k)
  have hb : ∃ S2, denote (table ebMs (kk + 7)) ArrRangeEwoBreak.«range_ewo_index_brk».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int k] } =
        (.ok (breakIdxVal L brk hit), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoBreak.Code.«range_ewo_index_brk_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k)]
    simp only [ArrRangeEwoBreak.Code.«range_ewo_index_brk», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hk : E0.lookup "k" = .int k := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k)] : Env) = E0 from rfl, hlo, hup, hk,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := ebMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .int k) (c := c) (st := { st with env := E0 }) ebMs_free (ebMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < L ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun _ => False) (k := kk + 4) (p := H1.length) (c := c) (h := H1)
        ebMs_free id hA.obj hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (ebMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "m") = false by decide, evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : lo + (i : Int) < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, E0], i, hiL, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], hiL, hJ, by simp [brk, hneg], ?_⟩
            by_cases he : lo + (i : Int) = k
            · simp [hit, he]
            · simp [he] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases he : lo + (j : Int) = k
              · simp [he] at ht
              · simp [brk, hit, he]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hb, hh⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hb⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j (by simpa using hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hb hh]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hb]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoBreak.«range_ewo_index_brk») rfl rfl hb, ho⟩

/-!
### Range の `each_with_object(k)` の Enumerator の `all?` を利用者の `break` で抜ける

`range_ewo_all_brk(lo, up, k)` は `(lo..up).each_with_object(k).all? { |x, m| break x if x == 0; x < m }`。`range_ewo_pack_stopsE` を
`enumr_pred_twoTXB` に重ねる。
-/

/-- **`range_ewo_all_brk` の仕様**: `range_ewo_all_brk(lo, up, k)` は、Range `lo..up` の値を先頭から見て、0 にも `k` 以上の値にも
出会わなければ true を、先に 0 に出会えば 0 を（`break x`）、先に `k` 以上の値に出会えば false を返す（`breakPredVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewo_all_brk_call (kk : Nat) (lo up k : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table ebMs (kk + 8) "range_ewo_all_brk" [.int lo, .int up, .int k] c st =
      (.ok (breakPredVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) = 0))
        (fun j => !decide (lo + (j : Int) < k)) true (fun j => .int (lo + j))), st') ∧ st'.out = st.out := by
  let L := rangeLen lo up false
  let brk : Nat → Bool := fun j => decide (lo + (j : Int) = 0)
  let hit : Nat → Bool := fun j => !decide (lo + (j : Int) < k)
  have hb : ∃ S2, denote (table ebMs (kk + 7)) ArrRangeEwoBreak.«range_ewo_all_brk».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int k] } =
        (.ok (breakPredVal L brk hit true (fun j => .int (lo + j))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoBreak.Code.«range_ewo_all_brk_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k)]
    simp only [ArrRangeEwoBreak.Code.«range_ewo_all_brk», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hk : E0.lookup "k" = .int k := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k)] : Env) = E0 from rfl, hlo, hup, hk,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := ebMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .int k) (c := c) (st := { st with env := E0 }) ebMs_free (ebMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, (brk j || hit j) = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (lo + i)) ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun _ => False) (k := kk + 4) (p := H1.length) (c := c) (h := H1)
        ebMs_free id hA.obj hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (ebMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "m") = false by decide, evalBinOp_eq, liftE, bindO_ok]
        by_cases hz : lo + (i : Int) = 0
        · right; left
          simp only [decide_eq_true hz, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error,
            show ("x" == "m") = false by decide]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hiL, rfl, hJ,
            by simp [brk, hz]⟩⟩
        · left
          simp only [decide_eq_false hz, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_lt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hiL, hJ, by simp [brk, hz], ?_⟩
            by_cases hk : lo + (i : Int) < k
            · simp [hk] at ht
            · simp [hit, hk]
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : lo + (j : Int) < k
              · simp [brk, hit, hk, hz]
              · simp [hk] at ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j (by simpa using hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoBreak.«range_ewo_all_brk») rfl rfl hb, ho⟩

/-!
### memo の配列を書き換えるブロックを `break` で抜ける

`collect_until(xs, t)` は `m = []` のあと `xs.each_with_object(m).any? { |x, w| break nil if x < 0; w << x; x > t }` を呼び、`m.size` を
返す。`%each_pack`（`arr_ewo_pack_stopsE`）は書き換えてよい番地 `W` に memo の配列の番地 `q` を入れて使う（受け手の配列と
Enumerator の番地は `q` と違う）。繰り返しの不変条件に「`i` 回目までに memo の中身が `xs` の先頭 `i` 個」を入れ、`any?` の約束
`enumr_pred_twoTXB` の、ブロックが `W` の番地だけを書き換えてよい形を使う。止まったときの memo の中身も決まるので、`break` で抜けても
`any?` が true で止まっても、足した数がわかる。
-/

/-- **`collect_until` の仕様**: 番地 `pa` の整数の配列 `xs` について、`collect_until(xs, t)` は、要素を先頭から memo に足していき、
負の要素に出会えばそれを足さずに（`break nil`）、`t` より大きい要素に出会えばそれを足してから止まり、memo の要素の数を返す。
どちらにも出会わなければ全部足して `xs` の長さを返す（`firstStopVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと。 -/
theorem collect_until_call (kk pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ebMs (kk + 8) "collect_until" [.ref "Array" pa, .int t] c st =
      (.ok (firstStopVal xs.length (fun j => decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) (.int xs.length)
        (fun j => .int (if xs.getD j 0 < 0 then j else j + 1))), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ebMs (kk + 7)) ArrRangeEwoBreak.«collect_until».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } =
        (.ok (firstStopVal xs.length (fun j => decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) (.int xs.length)
          (fun j => .int (if xs.getD j 0 < 0 then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoBreak.Code.«collect_until_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp only [ArrRangeEwoBreak.Code.«collect_until», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ebMs) (k := kk + 5) (b := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) ebMs_free (ebMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
    let hit : Nat → Bool := fun j => decide (xs.getD j 0 > t)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some ((xs.take j).map .int)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        ebMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_self _ _)]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ebMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp only [hEf]
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg], hq⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨("w", Value.ref "Array" q) :: ("x", Value.int xs[i]) :: E1,
            s.out, s.heap, st.frames⟩) rfl hq (.int xs[i])
          simp only [hsh, bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr ((xs.take i).map .int ++ [.int xs[i]]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql]
            rw [List.take_succ_eq_append_getElem hi', List.map_append]; rfl
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi', hJ,
              by simp [brk, List.getElem?_eq_getElem hi', hneg], ?_, hm1⟩
            by_cases hk : t < xs[i]
            · simp [hit, List.getElem?_eq_getElem hi', hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < xs[j]
              · simp [hk] at ht
              · simp [brk, hit, List.getElem?_eq_getElem hi']; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      have hi' : i < xs.length := by simpa using hi
      simp only [brk, decide_eq_false_iff_not, List.getD_eq_getElem?_getD] at hb
      simp only [List.getD_eq_getElem?_getD, hb, ite_false, List.length_map, List.length_take]
      rw [Nat.min_eq_left (by omega)]; rfl
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      have hi' : i < xs.length := by simpa using hi
      simp only [brk, decide_eq_true_eq, List.getD_eq_getElem?_getD] at hb
      simp only [List.getD_eq_getElem?_getD, hb, ite_true, List.length_map, List.length_take]
      rw [Nat.min_eq_left (by omega)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoBreak.«collect_until») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrRangeEwoBreak
