import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeSliceConsEwoMemo
import SpinelSem.EwoEnumrLemmas
import SpinelSem.Specs.ArrRangeEwoMemo
import SpinelSem.Specs.ArrHashSliceConsAnyBreak
import SpinelSem.Specs.RangeSliceConsAllNoneBreak

/-!
# tests/programs/arr_range_slice_cons_ewo_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeSliceConsEwoMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeSliceConsEwoMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeSliceConsEwoMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeSliceConsEwoMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_slice_cons_ewo_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeSliceConsEwoMemo.program =
      { stdout := "3\n2\n1\n0\n2\n-1\n0\n3\n1\n2\nnil\n[[2, 3], [2, 3]]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero)
open SpinelSem.Specs.RangeSliceConsAllNoneBreak (sliceHead arrIndex_sliceAt_range_zero)

/-- arr_range_slice_cons_ewo_memo.rb のメソッド表。 -/
def scMs : Methods := [ArrRangeSliceConsEwoMemo.«slice_collect_until», ArrRangeSliceConsEwoMemo.«cons_count_over_first»,
  ArrRangeSliceConsEwoMemo.«range_slice_collect_index», ArrRangeSliceConsEwoMemo.«range_cons_find»]

theorem scMs_free : EnumrFree scMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem scMs_nodef (f : String)
    (hf : f ∈ ["Array#each_slice", "Array#each_cons", "Range#each_slice", "Range#each_cons", "Array#each_cons&",
      "Range#each_slice&", "Range#each_cons&", "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#size", "Array#[]"]) :
    NoDef scMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `ewoRF` の組の配列 `[x0, x1]` は、中の Enumerator の `i` 番目の値と memo。 -/
theorem ewoRF_get {R0 : Nat → Heap → Value → Prop} {g : Value} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : ewoRF R0 g lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) : R0 i H x0 ∧ x1 = g := by
  obtain ⟨q, x, hq, -, hg, hR0⟩ := hR
  cases hq
  rw [hp] at hg
  simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hg
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨hR0, rfl⟩

/-- 先頭 `i` 個の区切り・窓の値 `g j` を並べた memo の中身。 -/
def memoVals (g : Nat → Int) (i : Nat) : List Value := (List.range i).map (fun j => .int (g j))

theorem memoVals_succ (g : Nat → Int) (i : Nat) : memoVals g (i + 1) = memoVals g i ++ [.int (g i)] := by
  simp [memoVals, List.range_succ]

@[simp] theorem memoVals_length (g : Nat → Int) (i : Nat) : (memoVals g i).length = i := by simp [memoVals]

/-!
### 配列の `each_slice(k)` の Enumerator に重ねた `each_with_object(m)` の `any?` で memo に区切りの先頭を足していく

`slice_collect_until(xs, k, t)` は `m = []` のあと
`xs.each_slice(k).each_with_object(m).any? { |s, w| break nil if s[0] < 0; w << s[0]; s[0] > t }` を呼び、`m.size` を返す。
`arr_slice_ewo_chunkStopsE` の書き換えてよい番地 `W` に memo の番地 `q` を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身が
先頭 `i` 個の区切りの先頭」を入れる。`i` 番目の区切りの先頭は `xs` の `i * k` 番目。
-/

/-- **`slice_collect_until` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`slice_collect_until(ys, k, t)`
（`0 < k < 2^62`）は、`k` 個ずつの区切りの先頭を順に memo に足していき、先頭が負の区切りに出会えばそれを足さずに（`break nil`）、
先頭が `t` より大きい区切りに出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも出会わなければ区切りの数を返す
（`firstStopVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem slice_collect_until_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table scMs (kk + 8) "slice_collect_until" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (firstStopVal (sliceLen ys.length n.toNat)
        (fun j => decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) (.int (sliceLen ys.length n.toNat))
        (fun j => .int (if vf (j * n.toNat) < 0 then j else j + 1))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table scMs (kk + 7)) ArrRangeSliceConsEwoMemo.«slice_collect_until».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j < 0) || decide (g j > t)) (.int S)
          (fun j => .int (if g j < 0 then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsEwoMemo.Code.«slice_collect_until_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsEwoMemo.Code.«slice_collect_until», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlk]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := scMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := K) scMs_free (scMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := scMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) scMs_free (scMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > t)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hf1' : fieldsGet H2 n0 = some fs1 := fieldsGet_append_list hf1 _
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_ewo_chunkStopsE (W := fun j => j = q) (k := kk + 2) (g := .ref "Array" q) (a := n1) (b := n0) (p := pa) (c := c) (h := H2)
        scMs_free (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (by simp [n0, H0, q]) (by omega)
        hf1' hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list (arrGet_append_list ha _) _) _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel))))
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (scMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨⟨⟨q0, rfl, hqg⟩, q0', hq0e, hq0l⟩, rfl⟩ := ewoRF_get hR hp
        cases hq0e
        have hqq0 : q ≠ q0 := by
          have : q < H2.length := by simp [H2, H1, H0, q]
          omega
        have hiL : i * K < ys.length := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_zero (ys := ys) hK hiL
        have hval := hv (i * K) hiL
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : vf (i * K) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf (i * K)))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap, 
]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) q0 = some (sliceAt ys K i) := by
            rw [arrGet_set_ne hqq0]; exact hqg
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ,
              by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : t < vf (i * K)
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j hj)]
      simp [S]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp [hb]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp [hb]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsEwoMemo.«slice_collect_until») rfl rfl hb, ho⟩

/-!
### 配列の `each_cons(2)` の Enumerator に重ねた `each_with_object(m)` の `count` で、ブロックが memo に足してから memo を読む

`cons_count_over_first(xs)` は `m = []` のあと
`xs.each_cons(2).each_with_object(m).count { |s, w| break -1 if s[0] < 0; w << s[0]; s[1] > w[0] }`。不変条件の「`i` 回目までの memo の
中身が先頭 `i` 個の窓の先頭」から、`i` 回目の `w[0]` は最初の窓の先頭（`xs` の先頭）になる。
-/

theorem arrIndex_window_one {ys : List Value} {i : Nat} (hi : i + 1 < ys.length) :
    arrIndex ((ys.drop i).take 2) 1 = ys[i + 1] := by
  have hlen : 1 < ((ys.drop i).take 2).length := by
    simp [List.length_take, List.length_drop]; omega
  have := arrIndex_of_lt ((ys.drop i).take 2) hlen
  simp -implicitDefEqProofs only [Int.natCast_one] at this
  rw [this]
  simp -implicitDefEqProofs only [List.getElem_take, List.getElem_drop]

theorem memoVals_snoc_zero (g : Nat → Int) (i : Nat) : arrIndex (memoVals g i ++ [.int (g i)]) 0 = .int (g 0) := by
  cases i with
  | zero => simp [memoVals, arrIndex, normIndex]
  | succ n => simp [memoVals, List.range_succ_eq_map, arrIndex, normIndex]; omega

/-- **`cons_count_over_first` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`cons_count_over_first(ys)` は、
2つずつの窓を先頭から見て、先頭が負の窓がなければ、2つ目が `ys` の先頭より大きい窓の数を、あれば -1 を（`break -1`）返す
（`breakCntVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、窓の数までの整数がモードに収まること。 -/
theorem cons_count_over_first_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j)) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - 2 → Fits c.mode (j : Int)) :
    ∃ st', table scMs (kk + 8) "cons_count_over_first" [.ref "Array" pa] c st =
      (.ok (breakCntVal (ys.length + 1 - 2) (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out := by
  let L := ys.length + 1 - 2
  have hb : ∃ S2, denote (table scMs (kk + 7)) ArrRangeSliceConsEwoMemo.«cons_count_over_first».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsEwoMemo.Code.«cons_count_over_first_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsEwoMemo.Code.«cons_count_over_first», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, bindO_ok,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := scMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := 2) scMs_free (scMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := scMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) scMs_free (scMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let g : Nat → Int := fun j => vf j
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf (j + 1) > vf 0)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hf1' : fieldsGet H2 n0 = some fs1 := fieldsGet_append_list hf1 _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_ewo_chunkStopsE (W := fun j => j = q) (k := kk) (g := .ref "Array" q) (a := n1) (b := n0) (p := pa) (n := 2)
        (c := c) (h := H2)
        scMs_free (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (by simp [n0, H0, q])
        (by omega) (fun j hj => by omega)
        hf1' hr1 hm1 ha1 (arrGet_append_list (arrGet_append_list (arrGet_append_list ha _) _) _) (by omega) (by omega)
        hfuel)))
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n1) (h := H2)
      (scMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet id a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨⟨⟨q0, rfl, hqg⟩, q0', hq0e, hq0l⟩, rfl⟩ := ewoRF_get hR hp
        cases hq0e
        have hqq0 : q ≠ q0 := by omega
        have hil' : i < ys.length + 1 - 2 := hil
        have hi1 : i + 1 < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) (K := 2) (by omega) (show i < ys.length by omega)
        have hidx1 := arrIndex_window_one (ys := ys) hi1
        have hval := hv i (by omega)
        have hval1 := hv (i + 1) hi1
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hil, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap, 
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))) q0 = some ((ys.drop i).take 2) := by
            rw [arrGet_set_ne hqq0]; exact hqg
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx1, hval1, dispatch_array, Ex, List.lookup, beq_self_eq_true]
          have hq1 : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))) q =
              some (memoVals g i ++ [.int (vf i)]) := arrGet_set_self hql _
          erw [arr_index_run rfl hq1]
          have hz : arrIndex (memoVals g i ++ [.int (vf i)]) 0 = .int (vf 0) := memoVals_snoc_zero g i
          simp -implicitDefEqProofs only [bindO_ok, hz]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : vf 0 < vf (i + 1) <;> simp [hk, hit]
          · show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j hj), hm]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsEwoMemo.«cons_count_over_first») rfl rfl hb, ho⟩

/-!
### Range の `each_slice(k)` の Enumerator に重ねた `each_with_object(m)` の `find_index` で memo に区切りの先頭を足していく

`range_slice_collect_index(lo, up, k, u, t)` は `m = []` のあと
`(lo..up).each_slice(k).each_with_object(m).find_index { |s, w| break nil if s[0] > t; w << s[0]; s[0] == u }` を呼び、`m.size` を
返す。`i` 番目の区切りの先頭は `sliceHead lo k i`（`lo + i * k`）。
-/

/-- **`range_slice_collect_index` の仕様**: `range_slice_collect_index(lo, up, k, u, t)`（`0 < k < 2^62`）は、Range `lo..up` の `k` 個ずつの
区切りの先頭を順に memo に足していき、先頭が `t` より大きい区切りに出会えばそれを足さずに（`break nil`）、先頭が `u` の区切りに
出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも出会わなければ区切りの数を返す（`firstStopVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、区切りの数までの整数がモードに収まること。 -/
theorem range_slice_collect_index_call (kk : Nat) (lo up n u t : Int) (c : Ctx) (st : St) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen (rangeLen lo up false) n.toNat → Fits c.mode (j : Int)) :
    ∃ st', table scMs (kk + 8) "range_slice_collect_index" [.int lo, .int up, .int n, .int u, .int t] c st =
      (.ok (firstStopVal (sliceLen (rangeLen lo up false) n.toNat)
        (fun j => decide (sliceHead lo n.toNat j > t) || decide (sliceHead lo n.toNat j = u))
        (.int (sliceLen (rangeLen lo up false) n.toNat))
        (fun j => .int (if sliceHead lo n.toNat j > t then j else j + 1))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let L := rangeLen lo up false
  let S := sliceLen L K
  let g : Nat → Int := fun j => sliceHead lo K j
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table scMs (kk + 7)) ArrRangeSliceConsEwoMemo.«range_slice_collect_index».body c
        { st with env := ["lo", "up", "k", "u", "t"].zip [Value.int lo, .int up, .int K, .int u, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j > t) || decide (g j = u)) (.int S)
          (fun j => .int (if g j > t then j else j + 1))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeSliceConsEwoMemo.Code.«range_slice_collect_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsEwoMemo.Code.«range_slice_collect_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env)
        = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlo, hup, hlk, bindO_ok, rangeM_run]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_slice_enumr (ms := scMs) (k := kk + 5) (lo := lo) (up := up)
      (x := false) (c := c) (st := { st with env := E1, heap := H0 }) (n := K) scMs_free (scMs_nodef _ (by simp))
      (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := scMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) scMs_free (scMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j > t)
    let hit : Nat → Bool := fun j => decide (g j = u)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hf1' : fieldsGet H2 n0 = some fs1 := fieldsGet_append_list hf1 _
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_slice_ewo_chunkStopsE (W := fun j => j = q) (k := kk) (g := .ref "Array" q) (a := n1) (b := n0) (n := K)
        (c := c) (h := H2)
        scMs_free (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (by simp [n0, H0, q])
        hf1' hr1 hm1 ha1 hK hK' hfuel)))
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n1) (h := H2)
      (scMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.arrGet id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨⟨⟨q0, rfl, hqg⟩, q0', hq0e, hq0l⟩, rfl⟩ := ewoRF_get hR hp
        cases hq0e
        have hqq0 : q ≠ q0 := by
          have : q < H2.length := by simp [H2, H1, H0, q]
          omega
        have hjL : i * K < L := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_range_zero (lo := lo) (hi := up) hK hjL
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" E1 = some (.int u) := by simp [E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hEf, List.lookup, show ("t" == "w") = false by decide, show ("t" == "s") = false by decide,
          hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : t < sliceHead lo K i
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (sliceHead lo K i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap, 
]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (sliceHead lo K i)]))) q0 =
              some (sliceAt (rangeVals lo up false) K i) := by
            rw [arrGet_set_ne hqq0]; exact hqg
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx, 
]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (sliceHead lo K i)]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], hil, hJ,
              by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : sliceHead lo K i = u
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : sliceHead lo K j = u
              · simp [hk] at ht
              · simp [brk, hit, g, hk]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, -, ho, hfr, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j hj)]
      simp [S, L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp [hb]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp [hb]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeSliceConsEwoMemo.«range_slice_collect_index») rfl rfl hb, ho⟩

/-!
### Range の `each_cons(2)` の Enumerator に重ねた `each_with_object(m)` の `find` で memo に窓の2つ目を足していく

`range_cons_find(lo, up, t)` は `m = []` のあと
`(lo..up).each_cons(2).each_with_object(m).find { |s, w| break nil if s[0] < 0; w << s[1]; s[1] > t }` を返す。`find` は組
`[窓, memo]` の配列を1つの値として受け取り、ブロックの引数 `|s, w|` に分ける（`enumr_find_TXB`）。見つけたときに返す組の1つ目は窓の
配列、2つ目は memo の配列そのもので、その中身は止まるまでに足した窓の2つ目になる。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[窓, memo]` で、窓は番地 `w` の配列 `[x, x + 1]`、memo は番地 `q` の配列 `ms`。 -/
def WinMemoAt (H : Heap) (r : Value) (x : Int) (ms : List Value) : Prop :=
  ∃ p w q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" w, .ref "Array" q] ∧
    arrGet H w = some [.int x, .int (x + 1)] ∧ arrGet H q = some ms

/-- **`range_cons_find` の仕様**: `range_cons_find(lo, up, t)` は、Range `lo..up` の2つずつの窓の2つ目を先頭から memo に足していき、
先頭が負の窓にも2つ目が `t` より大きい窓にも出会わないか、先に先頭が負の窓に出会えば（`break nil`）nil を返す。先に2つ目が `t` より
大きい `i` 番目の窓に出会えば、その2つ目を足してから組 `[窓, memo]` の配列を返す。窓は `[lo + i, lo + i + 1]`、memo の中身は先頭
`i + 1` 個の窓の2つ目。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_cons_find_call (kk : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ r st', table scMs (kk + 8) "range_cons_find" [.int lo, .int up, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < rangeLen lo up false + 1 - 2,
            (decide (lo + (j : Int) < 0) || decide (lo + (j : Int) + 1 > t)) = false) ∨
          ∃ i < rangeLen lo up false + 1 - 2,
            (∀ j < i, (decide (lo + (j : Int) < 0) || decide (lo + (j : Int) + 1 > t)) = false) ∧ lo + (i : Int) < 0)) ∨
        ∃ i < rangeLen lo up false + 1 - 2,
          (∀ j < i, (decide (lo + (j : Int) < 0) || decide (lo + (j : Int) + 1 > t)) = false) ∧
          ¬ lo + (i : Int) < 0 ∧ lo + (i : Int) + 1 > t ∧
          WinMemoAt st'.heap r (lo + i) (memoVals (fun j => lo + (j : Int) + 1) (i + 1))) := by
  let L := rangeLen lo up false + 1 - 2
  let ys := rangeVals lo up false
  let g : Nat → Int := fun j => lo + (j : Int) + 1
  let stop : Nat → Bool := fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) + 1 > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ lo + (i : Int) < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ lo + (i : Int) < 0 ∧ lo + (i : Int) + 1 > t ∧
        WinMemoAt H r (lo + i) (memoVals g (i + 1))
  have hb : ∃ r S2, denote (table scMs (kk + 7)) ArrRangeSliceConsEwoMemo.«range_cons_find».body c
        { st with env := ["lo", "up", "t"].zip [Value.int lo, .int up, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeSliceConsEwoMemo.Code.«range_cons_find_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeSliceConsEwoMemo.Code.«range_cons_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("lo", Value.int lo), ("up", Value.int up), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlo, hup, bindO_ok, rangeM_run,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := range_each_cons_enumr (ms := scMs) (k := kk + 5) (lo := lo) (up := up)
      (x := false) (c := c) (st := { st with env := E1, heap := H0 }) (n := 2) scMs_free (scMs_nodef _ (by simp))
      (by decide) (by decide)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := scMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) scMs_free (scMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ lo + (i : Int) < 0 ∧ lo + (i : Int) + 1 > t ∧
        WinMemoAt s.heap v (lo + i) (memoVals g (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ lo + (i : Int) < 0
    have hf1' : fieldsGet H2 n0 = some fs1 := fieldsGet_append_list hf1 _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_cons_ewo_chunkStopsE (W := fun j => j = q) (k := kk) (g := .ref "Array" q) (a := n1) (b := n0) (n := 2)
        (c := c) (h := H2)
        scMs_free (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (scMs_nodef _ (by simp)) (by simp [n0, H0, q])
        (fun j hj => by omega) hf1' hr1 hm1 ha1 (by omega) (by omega) hfuel)))
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (scMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet id a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, w, q', hv, h1, h2, h3⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, w, q', hv, hu.arrGet id h1, hu.arrGet id h2, hu.arrGet id h3⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, x, rfl, hlop, hpg, ⟨⟨q0, rfl, hqg⟩, q0', hq0e, hq0l⟩⟩ := hR
        cases hq0e
        have hil' : i < rangeLen lo up false + 1 - 2 := hil
        have hi1 : i + 1 < ys.length := by simp [ys]; omega
        have hidx : arrIndex (((rangeVals lo up false).drop i).take 2) 0 = .int (lo + (i : Int)) := by
          rw [arrIndex_window_zero (K := 2) (by omega) (show i < ys.length by omega)]; simp [ys]
        have hidx1 : arrIndex (((rangeVals lo up false).drop i).take 2) 1 = .int (lo + ((i + 1 : Nat) : Int)) := by
          rw [arrIndex_window_one hi1]; simp [ys]
        have hql : q < s.heap.length := arrGet_lt hq
        have hqp : pp ≠ q := by omega
        have hqq0 : q ≠ q0 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : lo + (i : Int) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hil, rfl, hJ, hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq
            (.int (lo + ((i + 1 : Nat) : Int)))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap, 
]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (lo + ((i + 1 : Nat) : Int))]))) q0 =
              some (((rangeVals lo up false).drop i).take 2) := by
            rw [arrGet_set_ne hqq0]; exact hqg
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, 
]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hgi : lo + ((i + 1 : Nat) : Int) = g i := by simp [g]; omega
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (lo + ((i + 1 : Nat) : Int))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ, hgi]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ, hneg, ?_, pp,
              q0, q, rfl, ?_, ?_, hm1⟩
            · by_cases hk : t < lo + ((i : Int) + 1)
              · omega
              · simp [hk] at ht
            · show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg
            · rw [hqg']
              congr 1
              apply List.ext_getElem (by simp; omega)
              intro j h1 h2
              simp -implicitDefEqProofs only [List.length_cons, List.length_nil] at h2
              rcases j with _ | _ | j
              · simp
              · simp; omega
              · omega
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < lo + ((j : Nat) : Int) + 1 := fun hc => by
                simp [show t < lo + ((j : Int) + 1) by omega] at ht
              simp [stop, hneg]; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, -, ho, hfr, hT⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr hT⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeSliceConsEwoMemo.«range_cons_find») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.ArrRangeSliceConsEwoMemo
