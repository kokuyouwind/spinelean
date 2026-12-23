import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeArrEwoHashMemo
import SpinelSem.ElemsEachSetLemmas
import SpinelSem.EnumrTwoFindIndexBreakLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak
import SpinelSem.Specs.HashSliceConsSetHash

/-!
# tests/programs/range_arr_ewo_hash_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeArrEwoHashMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeArrEwoHashMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeArrEwoHashMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeArrEwoHashMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_arr_ewo_hash_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeArrEwoHashMemo.program =
      { stdout := "5\n3\n0\n0\n2\n-1\n0\n4\n2\n3\nnil\n[7, {0 => 1, 1 => 7}]\nnil\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.EwoTwoApply (ewoR_get)
open SpinelSem.Specs.HashSliceConsSetHash (hashLookup_int_map_none)

/-- range_arr_ewo_hash_memo.rb のメソッド表。 -/
def hmMs : Methods := [RangeArrEwoHashMemo.«range_mark_until», RangeArrEwoHashMemo.«count_over_first_h»,
  RangeArrEwoHashMemo.«range_mark_index», RangeArrEwoHashMemo.«collect_find_h»]

theorem hmMs_free : EnumrFree hmMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hmMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_object", "Range#each_with_object", "Enumerator#any?&", "Enumerator#count&",
      "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&", "Hash#[]=", "Hash#size", "Hash#[]"]) :
    NoDef hmMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### memo の Hash の組

memo の Hash は、`i` 回目までに組 `(f j, w j)`（`j < i`）を足した順に持つ。キー `f j` がどれも違うので、`w[f i] = w i` は
`hashInsert` で末尾に足すだけになる。
-/

/-- `i` 回目までに足した組の列。 -/
def memoPairs (f : Nat → Int) (w : Nat → Value) (i : Nat) : List (Value × Value) :=
  (List.range i).map fun j => (Value.int (f j), w j)

@[simp] theorem memoPairs_length (f : Nat → Int) (w : Nat → Value) (i : Nat) : (memoPairs f w i).length = i := by
  simp [memoPairs]

/-- 新しいキーの `hashInsert` は末尾に足す。 -/
theorem memoPairs_succ (f : Nat → Int) (w : Nat → Value) (i : Nat) (hf : ∀ j < i, f j ≠ f i) :
    hashInsert (memoPairs f w i) (.int (f i)) (w i) = memoPairs f w (i + 1) := by
  have hn := hashLookup_int_map_none f w i (f i) hf
  simp -implicitDefEqProofs only [memoPairs] at hn ⊢
  simp [hashInsert, hn, List.range_succ]

/-!
### Range の `each_with_object(m)` の Enumerator の `any?` で memo の Hash に組を足していく

`range_mark_until(lo, up, t)` は `m = {}` のあと `(lo..up).each_with_object(m).any? { |x, w| break nil if x < 0; w[x] = true; x > t }`
を呼び、最後に `m.size` を返す。配列の memo の形（`ArrRangeEwoMemo.range_collect_until_call`）と同じく、memo の番地 `q` を書き換えてよい
番地に入れ、不変条件に「`i` 回目までの memo の組が Range の先頭 `i` 個の値から `true` への対応」を入れる。
-/

/-- **`range_mark_until` の仕様**: `range_mark_until(lo, up, t)` は、Range `lo..up` の値を先頭からキーにして memo の Hash に足していき、
負の値に出会えばそれを足さずに（`break nil`）、`t` より大きい値に出会えばそれを足してから止まり、memo の組の数を返す。どちらにも
出会わなければ全部足して Range の長さを返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_mark_until_call (kk : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table hmMs (kk + 8) "range_mark_until" [.int lo, .int up, .int t] c st =
      (.ok (firstStopVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t))
        (.int (rangeLen lo up false)) (fun j => .int (if lo + (j : Int) < 0 then j else j + 1))), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo up false
  have hb : ∃ S2, denote (table hmMs (kk + 7)) RangeArrEwoHashMemo.«range_mark_until».body c
        { st with env := ["lo", "up", "t"].zip [Value.int lo, .int up, .int t] } =
        (.ok (firstStopVal L (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t)) (.int L)
          (fun j => .int (if lo + (j : Int) < 0 then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemo.Code.«range_mark_until_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemo.Code.«range_mark_until», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlo, hup, hlm, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := hmMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .ref "Hash" q) (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (lo + (j : Int) < 0)
    let hit : Nat → Bool := fun j => decide (lo + (j : Int) > t)
    let memo : Nat → Heap → Prop := fun j H => hashGet H q = some (memoPairs (fun j => lo + j) (fun _ => .bool true) j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (p := H1.length) (c := c) (h := H1)
        hmMs_free (by simp [n0, H0, q]) hA.obj hfuel)))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hmMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : lo + (i : Int) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hiL, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int (lo + i)) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs (fun j => lo + j) (fun _ => .bool true) i)
              (.int (lo + i)) (.bool true)) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, memoPairs_succ (fun j => lo + (j : Int)) (fun _ => .bool true) i (fun j hj => by omega)]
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
    have hsz : ∀ (i : Nat) (H : Heap) (o : List String), memo i H →
        dispatch (table hmMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int i), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm]
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp [L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hb, ite_false]; rfl
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp -implicitDefEqProofs only [hb, ite_true]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeArrEwoHashMemo.«range_mark_until») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `count` で、ブロックが memo の Hash の数と 0 番を読む

`count_over_first_h(xs)` は `m = {}` のあと `xs.each_with_object(m).count { |x, w| break -1 if x < 0; w[w.size] = x; x > w[0] }`。
`i` 回目の `w.size` は `i` なので、memo は番号 `j` から `xs[j]` への対応になり、`w[0]` は `xs` の先頭の要素になる。
-/

/-- 番号をキーにした memo の 0 番は、最初に足した値。 -/
theorem memoPairs_lookup_zero (w : Nat → Value) (i : Nat) :
    (memoPairs (fun j => (j : Int)) w (i + 1)).lookup (.int 0) = some (w 0) := by
  simp [memoPairs, List.range_succ_eq_map]

/-- **`count_over_first_h` の仕様**: 番地 `pa` の整数の配列 `xs` について、`count_over_first_h(xs)` は、負の要素がなければ先頭の要素
より大きい要素の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem count_over_first_h_call (kk pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table hmMs (kk + 8) "count_over_first_h" [.ref "Array" pa] c st =
      (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > xs.getD 0 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table hmMs (kk + 7)) RangeArrEwoHashMemo.«count_over_first_h».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 > xs.getD 0 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemo.Code.«count_over_first_h_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemo.Code.«count_over_first_h», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := hmMs) (k := kk + 5) (b := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
    let hit : Nat → Bool := fun j => decide (xs.getD j 0 > xs.getD 0 0)
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) j, .nil, 0)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        hmMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (hmMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.hashGet_of_not id a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : xs[i] < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_hash]
          have hsz : hashSendO q "size" [] ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩ = (.ok (.int i), ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩) := by
            have hq' : hashGet (⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩ : St).heap q = _ := hq
            simp [hashSendO, hq']
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : hashGet (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) i)
              (.int i) (.int xs[i])) .nil 0)) q =
              some (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) (i + 1), .nil, 0) := by
            rw [hashGet_set_same hql]
            have := memoPairs_succ (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) i (fun j hj => by omega)
            simp -implicitDefEqProofs only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at this ⊢
            rw [this]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide, lit_run (fits_zero' c.mode), dispatch_hash]
          rw [hash_get (st := ⟨_, _, _, _⟩) hm1 (by rfl)]
          simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, memoPairs_lookup_zero, Option.getD_some]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, hm1⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, List.getElem?_eq_getElem hi', hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : xs[0]?.getD 0 < xs[i] <;> simp [hk, hit, List.getElem?_eq_getElem hi'])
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
  exact ⟨_, table_call (m := RangeArrEwoHashMemo.«count_over_first_h») rfl rfl hb, ho⟩

/-!
### Range の `each_with_object(m)` の Enumerator の `find_index` で memo の Hash に組を足していく

`range_mark_index(lo, up, u, t)` は `m = {}` のあと
`(lo..up).each_with_object(m).find_index { |x, w| break nil if x > t; w[x] = x; x == u }` を呼び、`m.size` を返す。
`range_mark_until` と同じ形の不変条件（memo の組が Range の先頭 `i` 個の値からその値への対応）を `enumr_find_index_twoTXB` に渡す。
-/

/-- **`range_mark_index` の仕様**: `range_mark_index(lo, up, u, t)` は、Range `lo..up` の値を先頭からキーにして memo の Hash に足して
いき、`t` より大きい値に出会えばそれを足さずに（`break nil`）、`u` に出会えばそれを足してから止まり、memo の組の数を返す。どちらにも
出会わなければ全部足して Range の長さを返す（`firstStopVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数
までの整数がモードに収まること。 -/
theorem range_mark_index_call (kk : Nat) (lo up u t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table hmMs (kk + 8) "range_mark_index" [.int lo, .int up, .int u, .int t] c st =
      (.ok (firstStopVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) > t) || decide (lo + (j : Int) = u))
        (.int (rangeLen lo up false)) (fun j => .int (if lo + (j : Int) > t then j else j + 1))), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo up false
  have hb : ∃ S2, denote (table hmMs (kk + 7)) RangeArrEwoHashMemo.«range_mark_index».body c
        { st with env := ["lo", "up", "u", "t"].zip [Value.int lo, .int up, .int u, .int t] } =
        (.ok (firstStopVal L (fun j => decide (lo + (j : Int) > t) || decide (lo + (j : Int) = u)) (.int L)
          (fun j => .int (if lo + (j : Int) > t then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemo.Code.«range_mark_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemo.Code.«range_mark_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("u", Value.int u), ("t", Value.int t)] : Env) = E0 from rfl,
]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlo, hup, hlm, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := hmMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .ref "Hash" q) (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (lo + (j : Int) > t)
    let hit : Nat → Bool := fun j => decide (lo + (j : Int) = u)
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (memoPairs (fun j => lo + j) (fun j => .int (lo + j)) j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < L ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (p := H1.length) (c := c) (h := H1)
        hmMs_free (by simp [n0, H0, q]) hA.obj hfuel)))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (hmMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" E1 = some (.int u) := by simp [E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hEf, show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < lo + (i : Int)
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hiL, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int (lo + i)) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          simp -implicitDefEqProofs only [show ("u" == "w") = false by decide, show ("u" == "x") = false by decide, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs (fun j => lo + j) (fun j => .int (lo + j)) i)
              (.int (lo + i)) (.int (lo + i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, memoPairs_succ (fun j => lo + (j : Int)) (fun j => .int (lo + j)) i (fun j hj => by omega)]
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
    have hsz : ∀ (i : Nat) (H : Heap) (o : List String), memo i H →
        dispatch (table hmMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int i), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm]
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, -, ho, hfr, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp [L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      have hi' : i < L := by simpa using hi
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hb, ite_false]; rfl
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      have hi' : i < L := by simpa using hi
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp -implicitDefEqProofs only [hb, ite_true]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeArrEwoHashMemo.«range_mark_index») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `find` で memo の Hash に組を足していく

`collect_find_h(xs, t)` は `m = {}` のあと `xs.each_with_object(m).find { |x, w| break nil if x < 0; w[w.size] = x; x > t }` を返す。
見つけたときに返す組の2つ目は memo の Hash そのものなので、その組は止まるまでに足した番号から要素への対応になる。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[x, memo]` で、memo は番地 `q` の Hash（組 `es`、既定値 nil）。 -/
def HashMemoPairAt (H : Heap) (r : Value) (x : Int) (es : List (Value × Value)) : Prop :=
  ∃ p q, r = .ref "Array" p ∧ arrGet H p = some [.int x, .ref "Hash" q] ∧ hashGet H q = some (es, .nil, 0)

/-- **`collect_find_h` の仕様**: 番地 `pa` の整数の配列 `xs` について、`collect_find_h(xs, t)` は、要素を先頭から番号をキーにして
memo の Hash に足していき、負の要素にも `t` より大きい要素にも出会わないか、先に負の要素に出会えば（`break nil`）nil を返す。先に
`t` より大きい `i` 番目の要素に出会えば、それを足してから組 `[xs[i], memo]` の配列を返す。memo の組は番号 `j`（`j ≤ i`）から `xs[j]`
への対応。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem collect_find_h_call (kk pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ r st', table hmMs (kk + 8) "collect_find_h" [.ref "Array" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < xs.length, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∨
          ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
            xs.getD i 0 < 0)) ∨
        ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
          ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧ HashMemoPairAt st'.heap r (xs.getD i 0) (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) (i + 1))) := by
  let stop : Nat → Bool := fun j => decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < xs.length, stop j = false) ∨ ∃ i < xs.length, (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0)) ∨
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        HashMemoPairAt H r (xs.getD i 0) (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) (i + 1))
  have hb : ∃ r S2, denote (table hmMs (kk + 7)) RangeArrEwoHashMemo.«collect_find_h».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [RangeArrEwoHashMemo.Code.«collect_find_h_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemo.Code.«collect_find_h», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl,
]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := hmMs) (k := kk + 5) (b := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        HashMemoPairAt s.heap v (xs.getD i 0) (memoPairs (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        hmMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (hmMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, h1, h2⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, hu.arrGet id h1, hu.hashGet_of_not id h2⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, rfl, hlo, hi, hpg⟩ := hR
        have hi' : i < xs.length := by simpa using hi
        have hpg' : arrGet s.heap pp = some [.int xs[i], .ref "Hash" q] := by simpa using hpg
        have hql : q < s.heap.length := hashGet_lt_length hq
        have hqp : pp ≠ q := by
          have : q < H1.length := by simp [H1, H0, q]
          omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        have hgi : xs.getD i 0 = xs[i] := by simp [List.getElem?_eq_getElem hi']
        by_cases hneg : xs[i] < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by rw [hgi]; exact hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_hash]
          have hsz : hashSendO q "size" [] ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩ = (.ok (.int i), ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩) := by
            have hq' : hashGet (⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap,
              st.frames⟩ : St).heap q = _ := hq
            simp [hashSendO, hq']
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int))
              (fun j => .int (xs.getD j 0)) i) (.int i) (.int xs[i])) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql]
            have := memoPairs_succ (fun j => (j : Int)) (fun j => .int (xs.getD j 0)) i (fun j hj => by omega)
            simp -implicitDefEqProofs only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at this ⊢
            rw [this]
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
  exact ⟨r, _, table_call (m := RangeArrEwoHashMemo.«collect_find_h») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.RangeArrEwoHashMemo
