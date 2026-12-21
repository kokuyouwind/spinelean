import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeEwoMemo
import SpinelSem.Specs.EwoTwoApply
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak
import SpinelSem.Specs.RangeSliceConsWiOffIndex

/-!
# tests/programs/arr_range_ewo_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeEwoMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeEwoMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeEwoMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeEwoMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_ewo_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeEwoMemo.program =
      { stdout := "5\n3\n0\n0\n2\n-1\n0\n4\n2\n3\nnil\n[7, [1, 7]]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.EwoTwoApply (ewoR_get)

/-- arr_range_ewo_memo.rb のメソッド表。 -/
def emMs : Methods := [ArrRangeEwoMemo.«range_collect_until», ArrRangeEwoMemo.«count_over_first»,
  ArrRangeEwoMemo.«range_collect_index», ArrRangeEwoMemo.«collect_find»]

theorem emMs_free : EnumrFree emMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem emMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_object", "Range#each_with_object", "Enumerator#any?&", "Enumerator#count&",
      "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&", "Array#<<", "Array#size", "Array#[]"]) :
    NoDef emMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Range の `each_with_object(m)` の Enumerator の `any?` で memo に値を足していく

`range_collect_until(lo, up, t)` は `m = []` のあと `(lo..up).each_with_object(m).any? { |x, w| break nil if x < 0; w << x; x > t }` を
呼び、`m.size` を返す。配列の `collect_until`（`Specs/ArrRangeEwoBreak`）と同じく、`range_ewo_pack_stopsE` の書き換えてよい番地 `W` に
memo の配列の番地 `q` を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身が Range の先頭 `i` 個」を入れる。
-/

/-- **`range_collect_until` の仕様**: `range_collect_until(lo, up, t)` は、Range `lo..up` の値を先頭から memo に足していき、負の値に
出会えばそれを足さずに（`break nil`）、`t` より大きい値に出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも出会わなければ
全部足して Range の長さを返す（`firstStopVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_collect_until_call (kk : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table emMs (kk + 8) "range_collect_until" [.int lo, .int up, .int t] c st =
      (.ok (firstStopVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t))
        (.int (rangeLen lo up false)) (fun j => .int (if lo + (j : Int) < 0 then j else j + 1))), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo up false
  let ys := rangeVals lo up false
  have hb : ∃ S2, denote (table emMs (kk + 7)) ArrRangeEwoMemo.«range_collect_until».body c
        { st with env := ["lo", "up", "t"].zip [Value.int lo, .int up, .int t] } =
        (.ok (firstStopVal L (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t)) (.int L)
          (fun j => .int (if lo + (j : Int) < 0 then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoMemo.Code.«range_collect_until_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)]
    simp only [ArrRangeEwoMemo.Code.«range_collect_until», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, show ([("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlo, hup, hlm, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := emMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .ref "Array" q) (c := c) (st := { st with env := E1, heap := H0 }) emMs_free (emMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (lo + (j : Int) < 0)
    let hit : Nat → Bool := fun j => decide (lo + (j : Int) > t)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (ys.take j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (p := H1.length) (c := c) (h := H1)
        emMs_free (by simp [n0, H0, q]) hA.obj hfuel)))
    have hq0 : memo 0 H1 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_self _ _)]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (emMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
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
        by_cases hneg : lo + (i : Int) < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hiL, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨("w", Value.ref "Array" q) :: ("x", Value.int (lo + i)) :: E1,
            s.out, s.heap, st.frames⟩) rfl hq (.int (lo + i))
          simp only [hsh, bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (ys.take i ++ [.int (lo + i)]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql]
            rw [List.take_succ_eq_append_getElem hi, rangeVals_getElem]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hiL, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk : t < lo + (i : Int)
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < lo + (j : Int)
              · simp [hk] at ht
              · simp [brk, hit]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp [ys, L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      have hi' : i < L := by simpa using hi
      simp only [brk, decide_eq_false_iff_not] at hb
      simp only [hb, ite_false, List.length_take, ys, rangeVals_length]
      rw [Nat.min_eq_left (by omega)]; rfl
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      have hi' : i < L := by simpa using hi
      simp only [brk, decide_eq_true_eq] at hb
      simp only [hb, ite_true, List.length_take, ys, rangeVals_length]
      rw [Nat.min_eq_left (by omega)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoMemo.«range_collect_until») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `count` で、ブロックが memo に足してから memo を読む

`count_over_first(xs)` は `m = []` のあと `xs.each_with_object(m).count { |x, w| break -1 if x < 0; w << x; x > w[0] }`。
ブロックは足したばかりの memo の先頭を読む。不変条件の「`i` 回目までの memo の中身が `xs` の先頭 `i` 個」から、`i` 回目の `w[0]` は
`xs` の先頭の要素になる。
-/

theorem arrIndex_take_snoc_zero (xs : List Int) (i : Nat) (hi : i < xs.length) :
    arrIndex ((xs.take i).map Value.int ++ [.int xs[i]]) 0 = .int (xs.getD 0 0) := by
  cases xs with
  | nil => simp at hi
  | cons a as => cases i <;> simp [arrIndex, normIndex] <;> omega

/-- **`count_over_first` の仕様**: 番地 `pa` の整数の配列 `xs` について、`count_over_first(xs)` は、負の要素がなければ先頭の要素より
大きい要素の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem count_over_first_call (kk pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table emMs (kk + 8) "count_over_first" [.ref "Array" pa] c st =
      (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > xs.getD 0 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table emMs (kk + 7)) ArrRangeEwoMemo.«count_over_first».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > xs.getD 0 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoMemo.Code.«count_over_first_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [ArrRangeEwoMemo.Code.«count_over_first», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := emMs) (k := kk + 5) (b := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) emMs_free (emMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
    let hit : Nat → Bool := fun j => decide (xs.getD j 0 > xs.getD 0 0)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some ((xs.take j).map .int)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        emMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_self _ _)]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (emMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet id a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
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
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg]⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨("w", Value.ref "Array" q) :: ("x", Value.int xs[i]) :: E1,
            s.out, s.heap, st.frames⟩) rfl hq (.int xs[i])
          simp only [hsh, bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide, lit_run (fits_zero' c.mode), dispatch_array]
          have hq1 : arrGet (s.heap.set q (.arr ((xs.take i).map .int ++ [.int xs[i]]))) q =
              some ((xs.take i).map .int ++ [.int xs[i]]) := arrGet_set_self hql _
          erw [arr_index_run rfl hq1]
          simp only [bindO_ok, arrIndex_take_snoc_zero xs i hi']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, List.getElem?_eq_getElem hi', hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : xs[0]?.getD 0 < xs[i] <;> simp [hk, hit, List.getElem?_eq_getElem hi']
          · show arrGet _ q = _
            rw [arrGet_set_self hql, List.take_succ_eq_append_getElem hi', List.map_append]; rfl)
    have hS : (xs.map Value.int).length = xs.length := by simp
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j (by rw [hS]; exact hj)), hm, hS]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoMemo.«count_over_first») rfl rfl hb, ho⟩

/-!
### Range の `each_with_object(m)` の Enumerator の `find_index` で memo に値を足していく

`range_collect_index(lo, up, u, t)` は `m = []` のあと
`(lo..up).each_with_object(m).find_index { |x, w| break nil if x > t; w << x; x == u }` を呼び、`m.size` を返す。
`range_collect_until` と同じ不変条件を `enumr_find_index_twoTXB` に渡す。
-/

/-- **`range_collect_index` の仕様**: `range_collect_index(lo, up, u, t)` は、Range `lo..up` の値を先頭から memo に足していき、`t` より
大きい値に出会えばそれを足さずに（`break nil`）、`u` に出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも出会わなければ
全部足して Range の長さを返す（`firstStopVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数が
モードに収まること。 -/
theorem range_collect_index_call (kk : Nat) (lo up u t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table emMs (kk + 8) "range_collect_index" [.int lo, .int up, .int u, .int t] c st =
      (.ok (firstStopVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) > t) || decide (lo + (j : Int) = u))
        (.int (rangeLen lo up false)) (fun j => .int (if lo + (j : Int) > t then j else j + 1))), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo up false
  let ys := rangeVals lo up false
  have hb : ∃ S2, denote (table emMs (kk + 7)) ArrRangeEwoMemo.«range_collect_index».body c
        { st with env := ["lo", "up", "u", "t"].zip [Value.int lo, .int up, .int u, .int t] } =
        (.ok (firstStopVal L (fun j => decide (lo + (j : Int) > t) || decide (lo + (j : Int) = u)) (.int L)
          (fun j => .int (if lo + (j : Int) > t then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwoMemo.Code.«range_collect_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("u", Value.int u), ("t", Value.int t)]
    simp only [ArrRangeEwoMemo.Code.«range_collect_index», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("u", Value.int u), ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlo, hup, hlm, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := emMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .ref "Array" q) (c := c) (st := { st with env := E1, heap := H0 }) emMs_free (emMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (lo + (j : Int) > t)
    let hit : Nat → Bool := fun j => decide (lo + (j : Int) = u)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (ys.take j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < L ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (p := H1.length) (c := c) (h := H1)
        emMs_free (by simp [n0, H0, q]) hA.obj hfuel)))
    have hq0 : memo 0 H1 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_self _ _)]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (emMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.arrGet id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" E1 = some (.int u) := by simp [E1, E0, Env.set, List.lookup]
        simp only [hEf, show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < lo + (i : Int)
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hiL, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨("w", Value.ref "Array" q) :: ("x", Value.int (lo + i)) :: E1,
            s.out, s.heap, st.frames⟩) rfl hq (.int (lo + i))
          simp only [hsh, bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          simp only [show ("u" == "w") = false by decide, show ("u" == "x") = false by decide, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (ys.take i ++ [.int (lo + i)]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql]
            rw [List.take_succ_eq_append_getElem hi, rangeVals_getElem]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], hiL, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk : lo + (i : Int) = u
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : lo + (j : Int) = u
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, -, ho, hfr, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp [ys, L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      have hi' : i < L := by simpa using hi
      simp only [brk, decide_eq_false_iff_not] at hb
      simp only [hb, ite_false, List.length_take, ys, rangeVals_length]
      rw [Nat.min_eq_left (by omega)]; rfl
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      have hi' : i < L := by simpa using hi
      simp only [brk, decide_eq_true_eq] at hb
      simp only [hb, ite_true, List.length_take, ys, rangeVals_length]
      rw [Nat.min_eq_left (by omega)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwoMemo.«range_collect_index») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `find` で memo に値を足していく

`collect_find(xs, t)` は `m = []` のあと `xs.each_with_object(m).find { |x, w| break nil if x < 0; w << x; x > t }` を返す。
`find` は組 `[x, memo]` の配列を1つの値として受け取り、ブロックの引数 `|x, w|` に分ける（`enumr_find_TXB`）。見つけたときに返す組の
2つ目は memo の配列そのものなので、その中身は止まるまでに足した要素になる。組の配列はブロックが書き換える memo の番地より後ろにある。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[x, memo]` で、memo は番地 `q` の配列 `ms`。 -/
def MemoPairAt (H : Heap) (r : Value) (x : Int) (ms : List Value) : Prop :=
  ∃ p q, r = .ref "Array" p ∧ arrGet H p = some [.int x, .ref "Array" q] ∧ arrGet H q = some ms

/-- **`collect_find` の仕様**: 番地 `pa` の整数の配列 `xs` について、`collect_find(xs, t)` は、要素を先頭から memo に足していき、負の
要素にも `t` より大きい要素にも出会わないか、先に負の要素に出会えば（`break nil`）nil を返す。先に `t` より大きい `i` 番目の要素に
出会えば、それを足してから組 `[xs[i], memo]` の配列を返す。memo の中身は `xs` の先頭 `i + 1` 個。出力は変えない。前提は、要素の数が
繰り返しの上限より小さいこと。 -/
theorem collect_find_call (kk pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ r st', table emMs (kk + 8) "collect_find" [.ref "Array" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < xs.length, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∨
          ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
            xs.getD i 0 < 0)) ∨
        ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
          ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧ MemoPairAt st'.heap r (xs.getD i 0) ((xs.take (i + 1)).map .int)) := by
  let stop : Nat → Bool := fun j => decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < xs.length, stop j = false) ∨ ∃ i < xs.length, (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0)) ∨
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        MemoPairAt H r (xs.getD i 0) ((xs.take (i + 1)).map .int)
  have hb : ∃ r S2, denote (table emMs (kk + 7)) ArrRangeEwoMemo.«collect_find».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeEwoMemo.Code.«collect_find_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp only [ArrRangeEwoMemo.Code.«collect_find», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := emMs) (k := kk + 5) (b := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) emMs_free (emMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some ((xs.take j).map .int)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        MemoPairAt s.heap v (xs.getD i 0) ((xs.take (i + 1)).map .int)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        emMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_self _ _)]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (emMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, h1, h2⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, hu.arrGet id h1, hu.arrGet id h2⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, rfl, hlo, hi, hpg⟩ := hR
        have hi' : i < xs.length := by simpa using hi
        have hpg' : arrGet s.heap pp = some [.int xs[i], .ref "Array" q] := by simpa using hpg
        have hql : q < s.heap.length := arrGet_lt hq
        have hqp : pp ≠ q := by
          have : q < H1.length := by simp [H1, H0, q]
          omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp only [hEf]
        have hgi : xs.getD i 0 = xs[i] := by simp [List.getElem?_eq_getElem hi']
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by rw [hgi]; exact hneg⟩⟩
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
              by rw [hgi]; exact hneg, ?_, pp, q, rfl, ?_, hm1⟩
            · rw [hgi]; exact Decidable.byContradiction fun hc => by simp [hc] at ht
            · rw [hgi]; show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg'
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < xs[j] := fun hc => by simp [hc] at ht
              simp [stop, List.getElem?_eq_getElem hi']; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, -, ho, hfr, hT⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl (fun j hj => hJn j (by simpa using hj))⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr hT⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeEwoMemo.«collect_find») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.ArrRangeEwoMemo
