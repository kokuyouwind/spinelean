import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoEwiWi
import SpinelSem.HashEwoEwiWiLemmas
import SpinelSem.Specs.HashSliceConsEwoWi

/-!
# tests/programs/hash_ewo_ewi_wi.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoEwiWi.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoEwiWi.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoEwiWi.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoEwiWi

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_ewi_wi.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoEwiWi.program =
      { stdout := "1\n5\n2\n2\n-1\n5\n2\n[[[3, 4], [3, 1, 4]], 2]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.ArrRangeSliceConsEwoMemo (ewoRF_get memoVals memoVals_succ memoVals_length)
open SpinelSem.Specs.ArrRangeSliceConsWi0 (wiR_get)
open SpinelSem.Specs.ArrRangeSliceConsEwoWi (ewoRF_get' memoVals_snoc_at)

/-- hash_ewo_ewi_wi.rb のメソッド表。 -/
def hxMs : Methods := [HashEwoEwiWi.«hash_ewo_wi_collect», HashEwoEwiWi.«hash_ewi_ewo_count»,
  HashEwoEwiWi.«hash_wi_ewo_index», HashEwoEwiWi.«hash_ewo_ewi_find»]

theorem hxMs_free : EnumrFree hxMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hxMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Hash#each_with_index", "Hash#each_with_index&",
      "Hash#each", "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#each_with_index",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#size", "Array#[]"]) :
    NoDef hxMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hashGet_append3 {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat} (o1 o2 o3 : HeapObj)
    (hh : hashGet h a = some (es, d, m)) : hashGet (h ++ [o1] ++ [o2] ++ [o3]) a = some (es, d, m) :=
  hashGet_append_left (hashGet_append_left (hashGet_append_left hh))

/-- `es[i]? = some kv` の `kv` は `es[i]`。 -/
theorem getElem?_some_eq {es : List (Value × Value)} {i : Nat} {kv : Value × Value} (hi : i < es.length)
    (h : es[i]? = some kv) : kv = es[i] := by
  rw [List.getElem?_eq_getElem hi] at h; exact (Option.some.inj h).symm

/-!
### Hash の `each_with_object(m).with_index(1)` の `any?`

`hash_ewo_wi_collect(h, t)` は `m = []` のあと
`h.each_with_object(m).with_index(1).any? { |(kv, w), i| break nil if kv[1] < 0; w << kv[1]; kv[1] > t + i }` を呼び、
`m.size` を返す。`hash_ewo_wi_chunkStopsETX` の `%each_pack` は `j` 番目に組 `[[組, memo], 1 + j]` を渡す。
-/

/-- **`hash_ewo_wi_collect` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_wi_collect(h, t)` は、組の値を順に memo に足していき、値が負の組に出会えばそれを足さずに（`break nil`）、
`t + (1 + j)`（`j` は 0 から数えた組の位置）より大きい組に出会えばそれを足してから止まり、memo の要素の数を返す。
どちらにも出会わなければ組の数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より
小さいこと、`t + 1` に組の数までを足した整数がモードに収まること。 -/
theorem hash_ewo_wi_collect_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (1 + j) ∧ Fits c.mode (t + (1 + j))) :
    ∃ st', table hxMs (kk + 10) "hash_ewo_wi_collect" [.ref "Hash" pa, .int t] c st =
      (.ok (firstStopVal es.length (fun j => decide (vf j < 0) || decide (vf j > t + (1 + j)))
        (.int es.length) (fun j => .int (if vf j < 0 then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  let S := es.length
  have hb : ∃ S2, denote (table hxMs (kk + 9)) HashEwoEwiWi.«hash_ewo_wi_collect».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (firstStopVal S (fun j => decide (vf j < 0) || decide (vf j > t + (1 + j))) (.int S)
          (fun j => .int (if vf j < 0 then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoEwiWi.Code.«hash_ewo_wi_collect_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoEwiWi.Code.«hash_ewo_wi_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hxMs) (k := kk + 7) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hxMs_free (hxMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := hxMs) (k := kk + 7) (b := n0) (off := 1) (c := c)
      (st := { st with env := E1, heap := H1 }) hxMs_free (hxMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf j > t + (1 + j))
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals vf j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_wi_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2)
      (g := .ref "Array" q) (off := 1) (a := n1) (b := n0) (ha := pa) (L0 := H2.length) (c := c) (h := H2)
      hxMs_free (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (hA.obj.append [.fields fs2]) (hashGet_append3 _ _ _ hh) hfuel
      (fun j hj => (hfit j hj).1)
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 4) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hxMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨rfl, hR0⟩ := wiR_get hR hp
        obtain ⟨pe, q0, kv, hkv, rfl, hpeL, hq0L, hpe, hq0g⟩ := hR0
        obtain rfl := getElem?_some_eq hil hkv
        have hval : es[i].2 = .int (vf i) := hv _ hil
        have hqq0 : q ≠ q0 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        have hfi := hfit i (Nat.le_of_lt hil)
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "i") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["kv", "w"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("kv", Value.ref "Array" q0) :: ("i", Value.int (1 + (i : Int))) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("i", Value.int (1 + (i : Int))) :: ("%d0", Value.ref "Array" pe) :: E1) "kv"
            (Value.ref "Array" q0)).set "w" (Value.ref "Array" q)) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "kv" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hli : List.lookup "i" Ex = some (.int (1 + (i : Int))) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hq0g' : arrGet (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) q0 = some [es[i].1, es[i].2] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlt, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_add hfi.2, liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk : t + (1 + (i : Int)) < vf i
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t + (1 + (j : Int)) < vf j
              · simp [hk] at ht
              · simp [brk, hit]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ hu⟩
      rw [firstStopVal_of_none (fun j hj => hJn j hj)]
      simp [S]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh'])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp [hb]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp [hb]
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoEwiWi.«hash_ewo_wi_collect») rfl rfl hb, ho, hg⟩

theorem memoVals_snoc_zero (g : Nat → Int) (i : Nat) :
    arrIndex (memoVals g i ++ [.int (g i)]) 0 = .int (g 0) := by
  rw [← memoVals_succ, show (0 : Int) = ((0 : Nat) : Int) from rfl, arrIndex_of_lt _ (by simp [memoVals])]
  simp [memoVals]

/-!
### Hash の `each_with_index.each_with_object(m)` の `count` で、memo の先頭を読む

`hash_ewi_ewo_count(h)` は `m = []` のあと
`h.each_with_index.each_with_object(m).count { |(kv, i), w| break -1 if kv[1] < 0; w << kv[1]; kv[1] > w[0] }` を返す。
`hash_ewi_ewo_chunkStopsETX` の `%each_pack` は `j` 番目に組 `[[組, j], memo]` を渡す。不変条件の「`i` 回目までの memo の中身が
先頭 `i` 個の値」から、足したあとの `w[0]` は最初の組の値になる。
-/

/-- **`hash_ewi_ewo_count` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewi_ewo_count(h)` は、組を先頭から見て、値が負の組がなければ、値が最初の組の値より大きい組の数を、あれば -1 を
（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、
組の数までの整数がモードに収まること。 -/
theorem hash_ewi_ewo_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hxMs (kk + 10) "hash_ewi_ewo_count" [.ref "Hash" pa] c st =
      (.ok (breakCntVal es.length (fun j => decide (vf j < 0)) (fun j => decide (vf j > vf 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  have hb : ∃ S2, denote (table hxMs (kk + 9)) HashEwoEwiWi.«hash_ewi_ewo_count».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => decide (vf j > vf 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoEwiWi.Code.«hash_ewi_ewo_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashEwoEwiWi.Code.«hash_ewi_ewo_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hA0⟩ := hash_each_with_index_enumr (ms := hxMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) hxMs_free (hxMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlm]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hxMs) (k := kk + 7) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hxMs_free (hxMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf j > vf 0)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals vf j)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewi_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (L0 := H2.length) (c := c) (h := H2)
      hxMs_free (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (hA0.obj.append [.fields fs2]) (hashGet_append3 _ _ _ hh) hfuel hfit
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 4) (a := n1) (h := H2)
      (hxMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨hR0, rfl⟩ := ewoRF_get hR hp
        obtain ⟨pe, q0, kv, hkv, rfl, hpeL, hq0L, hpe, hq0g⟩ := hR0
        obtain rfl := getElem?_some_eq hil hkv
        have hval : es[i].2 = .int (vf i) := hv _ hil
        have hqq0 : q ≠ q0 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "w") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["kv", "i"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("i", Value.int (i : Int)) :: ("kv", Value.ref "Array" q0) :: ("w", Value.ref "Array" q) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("w", Value.ref "Array" q) :: ("%d0", Value.ref "Array" pe) :: E1) "kv"
            (Value.ref "Array" q0)).set "i" (Value.int (i : Int))) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "kv" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hq0g' : arrGet (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) q0 = some [es[i].1, es[i].2] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, dispatch_array, hlw, lit_run (fits_zero' c.mode)]
          have hq1 : arrGet (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) q =
              some (memoVals vf i ++ [.int (vf i)]) := arrGet_set_self hql _
          erw [arr_index_run rfl hq1]
          simp -implicitDefEqProofs only [bindO_ok, memoVals_snoc_zero]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : vf 0 < vf i <;> simp [hk, hit]
          · show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ])
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j hj), hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoEwiWi.«hash_ewi_ewo_count») rfl rfl hb, ho, hg⟩

theorem hashGet_append4 {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat} (o1 o2 o3 o4 : HeapObj)
    (hh : hashGet h a = some (es, d, m)) : hashGet (h ++ [o1] ++ [o2] ++ [o3] ++ [o4]) a = some (es, d, m) :=
  hashGet_append_left (hashGet_append3 _ _ _ hh)

/-!
### Hash の `each.with_index(o).each_with_object(m)` の `find_index` で memo に番号を足していく

`hash_wi_ewo_index(h, o, u, t)` は `m = []` のあと
`h.each.with_index(o).each_with_object(m).find_index { |(kv, i), w| break nil if kv[1] > t; w << i; kv[1] == u }` を呼び、
`m.size` を返す。`hash_wi_ewo_chunkStopsETX` の `%each_pack` は `j` 番目に組 `[[組, o + j], memo]` を渡す。
-/

/-- **`hash_wi_ewo_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_wi_ewo_index(h, o, u, t)` は、組の番号（`o` から数える）を順に memo に足していき、値が `t` より大きい組に出会えばその番号を
足さずに（`break nil`）、値が `u` の組に出会えばその番号を足してから止まり、memo の要素の数を返す。どちらにも出会わなければ組の数を
返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数と、`o` に
組の数までを足した整数がモードに収まること。 -/
theorem hash_wi_ewo_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int)
    (o u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int) ∧ Fits c.mode (o + j)) :
    ∃ st', table hxMs (kk + 10) "hash_wi_ewo_index" [.ref "Hash" pa, .int o, .int u, .int t] c st =
      (.ok (firstStopVal es.length (fun j => decide (vf j > t) || decide (vf j = u)) (.int es.length)
        (fun j => .int (if vf j > t then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  let S := es.length
  let mg : Nat → Int := fun j => o + j
  have hb : ∃ S2, denote (table hxMs (kk + 9)) HashEwoEwiWi.«hash_wi_ewo_index».body c
        { st with env := ["h", "o", "u", "t"].zip [Value.ref "Hash" pa, .int o, .int u, .int t] } =
        (.ok (firstStopVal S (fun j => decide (vf j > t) || decide (vf j = u)) (.int S)
          (fun j => .int (if vf j > t then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoEwiWi.Code.«hash_wi_ewo_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoEwiWi.Code.«hash_wi_ewo_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("o", Value.int o), ("u", Value.int u), ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlo' : E1.lookup "o" = .int o := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1⟩ := hash_each_enumr (ms := hxMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) hxMs_free (hxMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo']
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := hxMs) (k := kk + 7) (b := n0) (off := o) (c := c)
      (st := { st with env := E1, heap := H1 }) hxMs_free (hxMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok, hlm]
    obtain ⟨fs3, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hxMs) (k := kk + 7) (b := n1) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H2 }) hxMs_free (hxMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j > t)
    let hit : Nat → Bool := fun j => decide (vf j = u)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals mg j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hf1' : fieldsGet H3 n0 = some fs1 := fieldsGet_append_list (fieldsGet_append_list hf1 _) _
    have hqH3 : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hW0' := (hW0.append [.fields fs3]).wiRecv
    have hpack := hash_wi_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2)
      (g := .ref "Array" q) (off := o) (a := n2) (a' := n1) (b := n0) (ha := pa) (L0 := H3.length) (c := c) (h := H3)
      hxMs_free (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega)
      hf1' hr1 hm1 (hashGet_append4 _ _ _ _ hh) hfuel (fun j hj => (hfit j hj).2)
    have hq0 : memo 0 H3 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2] ++ [.fields fs3]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 4) (a := n2) (h := H3)
      (hxMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, hW0', Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => (hfit j hj).1)
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hR0, rfl⟩ := ewoRF_get hR hp
        obtain ⟨pe, sv, rfl, hpel, hpe, hR1⟩ := hR0
        obtain ⟨q0, kv, hkv, rfl, hq0L, hq0g⟩ := hR1
        obtain rfl := getElem?_some_eq hil hkv
        have hval : es[i].2 = .int (vf i) := hv _ hil
        have hqq0 : q ≠ q0 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "w") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["kv", "i"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("i", Value.int (o + (i : Int))) :: ("kv", Value.ref "Array" q0) :: ("w", Value.ref "Array" q) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("w", Value.ref "Array" q) :: ("%d0", Value.ref "Array" pe) :: E1) "kv"
            (Value.ref "Array" q0)).set "i" (Value.int (o + (i : Int)))) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "kv" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hli : List.lookup "i" Ex = some (.int (o + (i : Int))) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" Ex = some (.int u) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < vf i
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hli, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (o + (i : Int)))
          erw [hsh]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          have hq0g' : arrGet (s.heap.set q (.arr (memoVals mg i ++ [.int (o + (i : Int))]))) q0 =
              some [es[i].1, es[i].2] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals mg i ++ [.int (o + (i : Int))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], hil, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk : vf i = u
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : vf j = u
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H3 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append4 _ _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh', hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ hu⟩
      rw [firstStopVal_of_none (fun j hj => hJn j hj)]
      simp [S]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh'])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp [hb]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm, dispatch_array]
      erw [arr_size_run (st := ⟨E1, s'.out, s'.heap, st.frames⟩) rfl hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp [hb]
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoEwiWi.«hash_wi_ewo_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m).each_with_index` の `find`

`hash_ewo_ewi_find(h, t)` は `m = []` のあと
`h.each_with_object(m).each_with_index.find { |(kv, w), i| break nil if kv[1] < 0; w << kv[1]; kv[1] > t }` を返す。
`each_with_index` は `with_index(0)` と同じ Enumerator なので `hash_ewo_wi_chunkStopsETX`（`off = 0`）の `%each_pack` が `j` 番目に
組 `[[組, memo], j]` を渡す。`find` はそれを1つの値として受け取り、ブロックの引数 `|(kv, w), i|` に分ける。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[e, i]` で、`e` は組 `[組の配列, memo]`、組の配列の中身は `[kv.1, kv.2]`、
memo の中身は `ms`。 -/
def HashKvMemoIdxAt (H : Heap) (r : Value) (kv : Value × Value) (i : Nat) (ms : List Value) : Prop :=
  ∃ p pe kq q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" pe, .int (i : Int)] ∧
    arrGet H pe = some [.ref "Array" kq, .ref "Array" q] ∧ arrGet H kq = some [kv.1, kv.2] ∧ arrGet H q = some ms

/-- **`hash_ewo_ewi_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_ewi_find(h, t)` は、組の値を先頭から memo に足していき、値が負の組にも `t` より大きい組にも出会わないか、先に値が負の組に
出会えば（`break nil`）nil を返す。先に値が `t` より大きい `i` 番目の組に出会えば、その値を足してから組 `[[組, memo], i]` の配列を返す。
組の配列の中身は `h` の `i` 番目の組、memo の中身は先頭 `i + 1` 個の値。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの
上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem hash_ewo_ewi_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ r st', table hxMs (kk + 10) "hash_ewo_ewi_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length, (decide (vf j < 0) || decide (vf j > t)) = false) ∨
          ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          ∃ kv, es[i]? = some kv ∧ HashKvMemoIdxAt st'.heap r kv i (memoVals vf (i + 1))) := by
  let L := es.length
  let stop : Nat → Bool := fun j => decide (vf j < 0) || decide (vf j > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ vf i < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        ∃ kv, es[i]? = some kv ∧ HashKvMemoIdxAt H r kv i (memoVals vf (i + 1)))
  have hb : ∃ r S2, denote (table hxMs (kk + 9)) HashEwoEwiWi.«hash_ewo_ewi_find».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwoEwiWi.Code.«hash_ewo_ewi_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoEwiWi.Code.«hash_ewo_ewi_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hxMs) (k := kk + 7) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hxMs_free (hxMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := hxMs) (k := kk + 7) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) hxMs_free (hxMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals vf j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        ∃ kv, es[i]? = some kv ∧ ∃ p pe kq, v = .ref "Array" p ∧ H2.length ≤ p ∧ H2.length ≤ pe ∧ H2.length ≤ kq ∧
          arrGet s.heap p = some [.ref "Array" pe, .int (i : Int)] ∧
          arrGet s.heap pe = some [.ref "Array" kq, .ref "Array" q] ∧
          arrGet s.heap kq = some [kv.1, kv.2] ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ vf i < 0
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_wi_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2)
      (g := .ref "Array" q) (off := 0) (a := n1) (b := n0) (ha := pa) (L0 := H2.length) (c := c) (h := H2)
      hxMs_free (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp)) (hxMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (hA.obj.append [.fields fs2]) (hashGet_append3 _ _ _ hh) hfuel
      (fun j hj => by simpa using hfit j hj)
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 4) (a := n1) (h := H2)
      (hxMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, kv, hkv, p, pe, kq, hv, hpl, hpel, hkql, h0, h1, h2, h3⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, kv, hkv, p, pe, kq, hv, hpl, hpel, hkql, hu.arrGet (by omega) h0,
          hu.arrGet (by omega) h1, hu.arrGet (by omega) h2, hu.arrGet hqa h3⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, x, rfl, hlop, hpg, hR0⟩ := hR
        obtain ⟨pe, q0, kv, hkv, rfl, hpel, hq0L, hpe, hq0g⟩ := hR0
        have hkv' := hkv
        obtain rfl := getElem?_some_eq hil hkv
        have hval : es[i].2 = .int (vf i) := hv _ hil
        have hql : q < s.heap.length := arrGet_lt hq
        have hqp : pp ≠ q := by omega
        have hqpe : pe ≠ q := by omega
        have hqq0 : q ≠ q0 := by omega
        rw [Int.zero_add] at hpg
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "i") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["kv", "w"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("kv", Value.ref "Array" q0) :: ("i", Value.int (i : Int)) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("i", Value.int (i : Int)) :: ("%d0", Value.ref "Array" pe) :: E1) "kv"
            (Value.ref "Array" q0)).set "w" (Value.ref "Array" q)) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "kv" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hq0g' : arrGet (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) q0 = some [es[i].1, es[i].2] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals vf i ++ [.int (vf i)]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ, hneg, ?_,
              es[i], hkv', pp, pe, q0, rfl, hlop, hpel, hq0L, ?_, ?_, hq0g', hm1⟩
            · by_cases hk : t < vf i
              · exact hk
              · simp [hk] at ht
            · show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg
            · show arrGet (s.heap.set q _) pe = _; rw [arrGet_set_ne (Ne.symm hqpe)]; exact hpe
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < vf j := fun hc => by simp [hc] at ht
              simp [stop, hneg]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ |
      ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hp, hn, hg, kv, hkv, p, pe, kq, rfl, -, -, -, h0, h1, h2, h3⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial),
        .inr ⟨i, hi, hp, hn, hg, kv, hkv, p, pe, kq, q, rfl, h0, h1, h2, h3⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoEwiWi.«hash_ewo_ewi_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoEwiWi
