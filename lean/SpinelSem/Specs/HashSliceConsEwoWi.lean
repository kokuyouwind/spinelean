import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsEwoWi
import SpinelSem.HashSliceConsEwoWiLemmas
import SpinelSem.Specs.HashSliceConsEwoMemo
import SpinelSem.Specs.ArrRangeSliceConsEwoWi

/-!
# tests/programs/hash_slice_cons_ewo_wi.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsEwoWi.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsEwoWi.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsEwoWi.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsEwoWi

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_ewo_wi.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsEwoWi.program =
      { stdout := "1\n3\n1\n2\n-1\n3\n1\n[[[[2, 1], [3, 4]], 2], [1, 4]]\nnil\nnil\n", error := none } := by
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

/-- hash_slice_cons_ewo_wi.rb のメソッド表。 -/
def hwMs : Methods := [HashSliceConsEwoWi.«hash_slice_wi_collect», HashSliceConsEwoWi.«hash_cons_ewi_count_up»,
  HashSliceConsEwoWi.«hash_slice_wio_ewo_index», HashSliceConsEwoWi.«hash_cons_wi_ewo_find»]

theorem hwMs_free : EnumrFree hwMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hwMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_slice", "Hash#each_cons", "Hash#each_slice&", "Hash#each_cons&",
      "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#each_with_index",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#size", "Array#[]"]) :
    NoDef hwMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hashGet_append4 {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat} (o1 o2 o3 o4 : HeapObj)
    (hh : hashGet h a = some (es, d, m)) : hashGet (h ++ [o1] ++ [o2] ++ [o3] ++ [o4]) a = some (es, d, m) :=
  hashGet_append_left (hashGet_append_left (hashGet_append_left (hashGet_append_left hh)))

/-!
### Hash の `each_slice(k)` の Enumerator に重ねた `each_with_object(m).with_index(1)` の `any?`

`hash_slice_wi_collect(h, k, t)` は `m = []` のあと
`h.each_slice(k).each_with_object(m).with_index(1).any? { |(s, w), i| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t + i }` を呼び、
`m.size` を返す。`hash_slice_ewo_wi_chunkStopsETX` の `%each_pack` は `j` 番目に組 `[[区切り, memo], 1 + j]` を渡す。ブロックの分解の引数
`(s, w)` は `%d0` で組 `[区切り, memo]` を受け取ってから多重代入 `s, w = %d0` をする形（`masgnM_vars_arr`）。`break` で抜けても
Hash は元に戻る（`B` を真にする）。
-/

/-- **`hash_slice_wi_collect` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_slice_wi_collect(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りの最初の値を順に memo に足していき、その値が負の区切りに
出会えばそれを足さずに（`break nil`）、`t + (1 + j)`（`j` は 0 から数えた区切りの位置）より大きい区切りに出会えばそれを足してから
止まり、memo の要素の数を返す。どちらにも出会わなければ区切りの数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。
前提は、組の数が繰り返しの上限より小さいこと、`t + 1` に組の数までを足した整数がモードに収まること。 -/
theorem hash_slice_wi_collect_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (1 + j) ∧ Fits c.mode (t + (1 + j))) :
    ∃ st', table hwMs (kk + 10) "hash_slice_wi_collect" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (firstStopVal (sliceLen es.length n.toNat)
        (fun j => decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t + (1 + j)))
        (.int (sliceLen es.length n.toNat))
        (fun j => .int (if vf (j * n.toNat) < 0 then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hwMs (kk + 9)) HashSliceConsEwoWi.«hash_slice_wi_collect».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j < 0) || decide (g j > t + (1 + j))) (.int S)
          (fun j => .int (if g j < 0 then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoWi.Code.«hash_slice_wi_collect_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoWi.Code.«hash_slice_wi_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlk]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hwMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := K) hwMs_free (hwMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hwMs) (k := kk + 7) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hwMs_free (hwMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hwMs) (k := kk + 7) (b := n1) (off := 1) (c := c)
      (st := { st with env := E1, heap := H2 }) hwMs_free (hwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > t + (1 + j))
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hf1' : fieldsGet H3 n0 = some fs1 := fieldsGet_append_list (fieldsGet_append_list hf1 _) _
    have hqH3 : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hA' := hA.obj.append [.fields fs3]
    have hpack := hash_slice_ewo_wi_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (off := 1) (a := n2) (a' := n1) (b := n0) (ha := pa) (c := c) (h := H3)
      hwMs_free (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append4 _ _ _ _ hh) hK hK' hfuel
      (fun j hj => (hfit j (Nat.le_trans hj (sliceLen_le hK))).1)
    have hq0 : memo 0 H3 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2] ++ [.fields fs3]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 4) (a := n2) (h := H3) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hwMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, hA', trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨rfl, hR0⟩ := wiR_get hR hp
        obtain ⟨pe, sv, rfl, hpe, hR1⟩ := ewoRF_get' hR0
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocSliceR_atL hR1 (t := 0) (by omega)
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        have hfi := hfit i (Nat.le_trans (Nat.le_of_lt hil) (sliceLen_le hK))
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "i") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["s", "w"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: ("i", Value.int (1 + (i : Int))) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("i", Value.int (1 + (i : Int))) :: ("%d0", Value.ref "Array" pe) :: E1) "s"
            (Value.ref "Array" q0)).set "w" (Value.ref "Array" q)) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "s" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hli : List.lookup "i" Ex = some (.int (1 + (i : Int))) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (i * K) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hls, dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf (i * K)))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) q0 = some ps := by
            rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) p0 =
              some [es[i * K].1, es[i * K].2] := by
            rw [arrGet_set_ne hqp0]; exact hpg
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlt, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_add hfi.2, liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ,
              by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : t + (1 + (i : Int)) < vf (i * K)
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t + (1 + (j : Int)) < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H3 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append4 _ _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hq⟩ |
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
  exact ⟨_, table_call (m := HashSliceConsEwoWi.«hash_slice_wi_collect») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_cons(2)` の Enumerator に重ねた `each_with_object(m).each_with_index` の `count` で、memo を番号で読む

`hash_cons_ewi_count_up(h)` は `m = []` のあと
`h.each_cons(2).each_with_object(m).each_with_index.count { |(s, w), i| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[i] }`。
不変条件の「`i` 回目までの memo の中身が先頭 `i` 個の窓の最初の値」から、足したあとの `w[i]` はいま足した窓の最初の値になる。
-/

/-- **`hash_cons_ewi_count_up` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_cons_ewi_count_up(h)` は、2組ずつの窓を先頭から見て、最初の値が負の窓がなければ、2つ目の値が1つ目の値より大きい窓の数を、
あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、
窓の数までの整数がモードに収まること。 -/
theorem hash_cons_ewi_count_up_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length + 1 - 2 → Fits c.mode (j : Int)) :
    ∃ st', table hwMs (kk + 10) "hash_cons_ewi_count_up" [.ref "Hash" pa] c st =
      (.ok (breakCntVal (es.length + 1 - 2) (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf j))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length + 1 - 2
  have hb : ∃ S2, denote (table hwMs (kk + 9)) HashSliceConsEwoWi.«hash_cons_ewi_count_up».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf j))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoWi.Code.«hash_cons_ewi_count_up_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashSliceConsEwoWi.Code.«hash_cons_ewi_count_up», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, bindO_ok,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hwMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := 2) hwMs_free (hwMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hwMs) (k := kk + 7) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hwMs_free (hwMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := each_with_index_enumr (ms := hwMs) (k := kk + 7) (b := n1) (c := c)
      (st := { st with env := E1, heap := H2 }) hwMs_free (hwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let g : Nat → Int := fun j => vf j
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf (j + 1) > vf j)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hf1' : fieldsGet H3 n0 = some fs1 := fieldsGet_append_list (fieldsGet_append_list hf1 _) _
    have hqH3 : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hA' := hA.obj.append [.fields fs3]
    have hpack := hash_cons_ewo_wi_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (off := 0) (a := n2) (a' := n1) (b := n0) (ha := pa) (n := 2) (c := c) (h := H3)
      hwMs_free (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append4 _ _ _ _ hh) (by omega) (by omega) hfuel
      (fun j hj => by simpa using hfit j hj)
    have hq0 : memo 0 H3 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2] ++ [.fields fs3]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 4) (a := n2) (h := H3)
      (hwMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, hA', trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨rfl, hR0⟩ := wiR_get hR hp
        obtain ⟨pe, sv, rfl, hpe, hR1⟩ := ewoRF_get' hR0
        have hil' : i < es.length + 1 - 2 := hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocConsR_atL hR1 (t := 0) (by omega)
        obtain ⟨q1, ps1, p1, hq1e, -, hqg1, hidx1, hp1l, hjt1, hpg1⟩ := assocConsR_atL hR1 (t := 1) (by omega)
        cases hq1e
        obtain rfl := Option.some.inj (hqg.symm.trans hqg1)
        change arrIndex ps 0 = _ at hidx
        change arrIndex ps 1 = _ at hidx1
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval := hv i hjt
        have hval1 := hv (i + 1) hjt1
        have hqq0 : q ≠ q0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "i") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["s", "w"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: ("i", Value.int (i : Int)) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("i", Value.int (i : Int)) :: ("%d0", Value.ref "Array" pe) :: E1) "s"
            (Value.ref "Array" q0)).set "w" (Value.ref "Array" q)) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "s" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hli : List.lookup "i" Ex = some (.int (i : Int)) := by simp [Ex, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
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
            var_run, Env.lookup, hlw, hls, dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))) q0 = some ps := by
            rw [arrGet_set_ne hqq0]; exact hqg
          have hpg1' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))) p1 =
              some [es[i + 1].1, es[i + 1].2] := by
            rw [arrGet_set_ne hqp1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval1, bindO_ok, dispatch_array, hlw, hli]
          have hq1 : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))) q =
              some (memoVals g i ++ [.int (vf i)]) := arrGet_set_self hql _
          erw [arr_index_run rfl hq1]
          simp -implicitDefEqProofs only [bindO_ok, memoVals_snoc_at]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : vf i < vf (i + 1) <;> simp [hk, hit]
          · show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ])
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H3 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append4 _ _ _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j hj), hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsEwoWi.«hash_cons_ewi_count_up») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_slice(k)` の Enumerator に重ねた `with_index(o).each_with_object(m)` の `find_index` で memo に番号を足していく

`hash_slice_wio_ewo_index(h, k, o, u, t)` は `m = []` のあと
`h.each_slice(k).with_index(o).each_with_object(m).find_index { |(s, i), w| break nil if s[0][1] > t; w << i; s[0][1] == u }` を
呼び、`m.size` を返す。`hash_slice_wi_ewo_chunkStopsETX` の `%each_pack` は `j` 番目に組 `[[区切り, o + j], memo]` を渡す。
-/

/-- **`hash_slice_wio_ewo_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_slice_wio_ewo_index(h, k, o, u, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りの番号（`o` から数える）を順に memo に足していき、
最初の組の値が `t` より大きい区切りに出会えばその番号を足さずに（`break nil`）、その値が `u` の区切りに出会えばその番号を足してから
止まり、memo の要素の数を返す。どちらにも出会わなければ区切りの数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、
組の数が繰り返しの上限より小さいこと、区切りの数までの整数と、`o` に区切りの数までを足した整数がモードに収まること。 -/
theorem hash_slice_wio_ewo_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int)
    (n o u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n.toNat → Fits c.mode (j : Int) ∧ Fits c.mode (o + j)) :
    ∃ st', table hwMs (kk + 10) "hash_slice_wio_ewo_index" [.ref "Hash" pa, .int n, .int o, .int u, .int t] c st =
      (.ok (firstStopVal (sliceLen es.length n.toNat)
        (fun j => decide (vf (j * n.toNat) > t) || decide (vf (j * n.toNat) = u)) (.int (sliceLen es.length n.toNat))
        (fun j => .int (if vf (j * n.toNat) > t then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  let mg : Nat → Int := fun j => o + j
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hwMs (kk + 9)) HashSliceConsEwoWi.«hash_slice_wio_ewo_index».body c
        { st with env := ["h", "k", "o", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int o, .int u, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j > t) || decide (g j = u)) (.int S)
          (fun j => .int (if g j > t then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoWi.Code.«hash_slice_wio_ewo_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("o", Value.int o), ("u", Value.int u),
      ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoWi.Code.«hash_slice_wio_ewo_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("o", Value.int o), ("u", Value.int u),
        ("t", Value.int t)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlo' : E1.lookup "o" = .int o := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlk]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hwMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := K) hwMs_free (hwMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo']
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := hwMs) (k := kk + 7) (b := n0) (off := o) (c := c)
      (st := { st with env := E1, heap := H1 }) hwMs_free (hwMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs3, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hwMs) (k := kk + 7) (b := n1) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H2 }) hwMs_free (hwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j > t)
    let hit : Nat → Bool := fun j => decide (g j = u)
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
    have hpack := hash_slice_wi_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (off := o) (a := n2) (a' := n1) (b := n0) (ha := pa) (c := c) (h := H3)
      hwMs_free (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append4 _ _ _ _ hh) hK hK' hfuel (fun j hj => (hfit j hj).2)
    have hq0 : memo 0 H3 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2] ++ [.fields fs3]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 4) (a := n2) (h := H3)
      (hwMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, hW0', trivial⟩) hpack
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
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocSliceR_atL hR1 (t := 0) (by omega)
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "w") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["s", "i"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("i", Value.int (o + (i : Int))) :: ("s", Value.ref "Array" q0) :: ("w", Value.ref "Array" q) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("w", Value.ref "Array" q) :: ("%d0", Value.ref "Array" pe) :: E1) "s"
            (Value.ref "Array" q0)).set "i" (Value.int (o + (i : Int)))) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "s" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hli : List.lookup "i" Ex = some (.int (o + (i : Int))) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" Ex = some (.int u) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < vf (i * K)
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, hlw, hli, dispatch_array]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (o + (i : Int)))
          erw [hsh]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals mg i ++ [.int (o + (i : Int))]))) q0 = some ps := by
            rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet (s.heap.set q (.arr (memoVals mg i ++ [.int (o + (i : Int))]))) p0 =
              some [es[i * K].1, es[i * K].2] := by
            rw [arrGet_set_ne hqp0]; exact hpg
          simp -implicitDefEqProofs only [hls, dispatch_array, lit_run (fits_zero' c.mode), bindO_ok]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals mg i ++ [.int (o + (i : Int))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], hil, hJ,
              by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : vf (i * K) = u
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : vf (j * K) = u
              · simp [hk] at ht
              · simp [brk, hit, g, hk]; omega)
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
  exact ⟨_, table_call (m := HashSliceConsEwoWi.«hash_slice_wio_ewo_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_cons(2)` の Enumerator に重ねた `with_index(1).each_with_object(m)` の `find`

`hash_cons_wi_ewo_find(h, t)` は `m = []` のあと
`h.each_cons(2).with_index(1).each_with_object(m).find { |(s, i), w| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }` を返す。
`find` は組 `[[窓, 番号], memo]` の配列を1つの値として受け取り、ブロックの引数 `|(s, i), w|` に分ける。見つけたときに返すのはその組で、
窓は読み戻すと（`readPairs`）`h` の `i` 番目からの2組になる。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[e, memo]` で、`e` は組 `[窓, 1 + i]`、窓は読み戻すと組の列 `ps`、memo の中身は `ms`。 -/
def HashWiWinMemoAt (H : Heap) (r : Value) (ps : List (Value × Value)) (i : Nat) (ms : List Value) : Prop :=
  ∃ p pe w q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" pe, .ref "Array" q] ∧
    arrGet H pe = some [.ref "Array" w, .int (1 + (i : Int))] ∧ readPairs H (.ref "Array" w) = some ps ∧ arrGet H q = some ms

/-- **`hash_cons_wi_ewo_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_cons_wi_ewo_find(h, t)` は、2組ずつの窓の2つ目の値を先頭から memo に足していき、最初の値が負の窓にも2つ目の値が `t` より大きい
窓にも出会わないか、先に最初の値が負の窓に出会えば（`break nil`）nil を返す。先に2つ目の値が `t` より大きい `i` 番目の窓に出会えば、
その値を足してから組 `[[窓, 1 + i], memo]` の配列を返す。窓は `h` の `i` 番目からの2組、memo の中身は先頭 `i + 1` 個の窓の2つ目の値。
出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、1 に窓の数までを足した整数がモードに収まること。 -/
theorem hash_cons_wi_ewo_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length + 1 - 2 → Fits c.mode (1 + j)) :
    ∃ r st', table hwMs (kk + 10) "hash_cons_wi_ewo_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length + 1 - 2, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∨
          ∃ i < es.length + 1 - 2, (∀ j < i, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < es.length + 1 - 2, (∀ j < i, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∧
          ¬ vf i < 0 ∧ vf (i + 1) > t ∧
          HashWiWinMemoAt st'.heap r ((es.drop i).take 2) i (memoVals (fun j => vf (j + 1)) (i + 1))) := by
  let L := es.length + 1 - 2
  let g : Nat → Int := fun j => vf (j + 1)
  let stop : Nat → Bool := fun j => decide (vf j < 0) || decide (vf (j + 1) > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ vf i < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf (i + 1) > t ∧
        HashWiWinMemoAt H r ((es.drop i).take 2) i (memoVals g (i + 1)))
  have hb : ∃ r S2, denote (table hwMs (kk + 9)) HashSliceConsEwoWi.«hash_cons_wi_ewo_find».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashSliceConsEwoWi.Code.«hash_cons_wi_ewo_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoWi.Code.«hash_cons_wi_ewo_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, bindO_ok,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hwMs) (k := kk + 7) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := 2) hwMs_free (hwMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := hwMs) (k := kk + 7) (b := n0) (off := 1) (c := c)
      (st := { st with env := E1, heap := H1 }) hwMs_free (hwMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs3, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hwMs) (k := kk + 7) (b := n1) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H2 }) hwMs_free (hwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf (i + 1) > t ∧
        ∃ p pe w, v = .ref "Array" p ∧ H3.length ≤ p ∧ H3.length ≤ pe ∧
          arrGet s.heap p = some [.ref "Array" pe, .ref "Array" q] ∧
          arrGet s.heap pe = some [.ref "Array" w, .int (1 + (i : Int))] ∧
          assocConsR es 2 H3.length i s.heap (.ref "Array" w) ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ vf i < 0
    have hf1' : fieldsGet H3 n0 = some fs1 := fieldsGet_append_list (fieldsGet_append_list hf1 _) _
    have hqH3 : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hW0' := (hW0.append [.fields fs3]).wiRecv
    have hpack := hash_cons_wi_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (off := 1) (a := n2) (a' := n1) (b := n0) (ha := pa) (n := 2) (c := c) (h := H3)
      hwMs_free (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append4 _ _ _ _ hh) (by omega) (by omega) hfuel hfit
    have hq0 : memo 0 H3 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2] ++ [.fields fs3]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 4) (a := n2) (h := H3)
      (hwMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hA.obj, hW0', trivial⟩) hpack
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, pe, w, hv, hpl, hpel, h0, h1, h2, h3⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, pe, w, hv, hpl, hpel, hu.arrGet (by omega) h0, hu.arrGet (by omega) h1,
          assocConsR_stab (fun _ h => by omega) h2 hu, hu.arrGet hqa h3⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, x, rfl, hlop, hpg, hR0⟩ := hR
        obtain ⟨pe, sv, rfl, hpel, hpe, hR1⟩ := hR0
        have hil' : i < es.length + 1 - 2 := hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg0⟩ := assocConsR_atL hR1 (t := 0) (by omega)
        obtain ⟨q1, ps1, p1, hq1e, -, hqg1, hidx1, hp1l, hjt1, hpg1⟩ := assocConsR_atL hR1 (t := 1) (by omega)
        cases hq1e
        obtain rfl := Option.some.inj (hqg.symm.trans hqg1)
        change arrIndex ps 0 = _ at hidx
        change arrIndex ps 1 = _ at hidx1
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg0
        have hval := hv i hjt
        have hval1 := hv (i + 1) hjt1
        have hql : q < s.heap.length := arrGet_lt hq
        have hqp : pp ≠ q := by omega
        have hqpe : pe ≠ q := by omega
        have hqq0 : q ≠ q0 := by omega
        have hqp1 : q ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("%d0" == "w") = false by decide]
        erw [masgnM_vars_arr (st := ⟨_, s.out, s.heap, st.frames⟩) (c := c) ["s", "i"] hpe]
        simp -implicitDefEqProofs only [bindO_ok, setVars, List.headD, List.tail]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "%d0") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("i", Value.int (1 + (i : Int))) :: ("s", Value.ref "Array" q0) :: ("w", Value.ref "Array" q) ::
          ("%d0", Value.ref "Array" pe) :: E1
        have hEx : ((Env.set (("w", Value.ref "Array" q) :: ("%d0", Value.ref "Array" pe) :: E1) "s"
            (Value.ref "Array" q0)).set "i" (Value.int (1 + (i : Int)))) = Ex := by
          simp [Ex, E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEx]
        have hls : List.lookup "s" Ex = some (.ref "Array" q0) := by simp [Ex, List.lookup]
        have hlw : List.lookup "w" Ex = some (.ref "Array" q) := by simp [Ex, List.lookup]
        have hlt : List.lookup "t" Ex = some (.int t) := by simp [Ex, E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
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
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval1]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf (i + 1)))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          have hqg' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i + 1))]))) q0 = some ps := by
            rw [arrGet_set_ne hqq0]; exact hqg
          have hpg1' : arrGet (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i + 1))]))) p1 =
              some [es[i + 1].1, es[i + 1].2] := by
            rw [arrGet_set_ne hqp1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval1, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i + 1))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ, hneg, ?_, pp,
              pe, q0, rfl, hlop, hpel, ?_, ?_, assocConsR_stab (X := fun j => j = q) (fun _ h => by omega) hR1
                (HeapUpd.set (W := fun j => j = q) rfl _), hm1⟩
            · by_cases hk : t < vf (i + 1)
              · exact hk
              · simp [hk] at ht
            · show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg
            · show arrGet (s.heap.set q _) pe = _; rw [arrGet_set_ne (Ne.symm hqpe)]; exact hpe
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < vf (j + 1) := fun hc => by simp [hc] at ht
              simp [stop, hneg]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H3 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append4 _ _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ |
      ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hp, hn, hg, p, pe, w, rfl, -, -, h0, h1, h2, h3⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial),
        .inr ⟨i, hi, hp, hn, hg, p, pe, w, q, rfl, h0, h1, assocConsR_readPairs h2, h3⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashSliceConsEwoWi.«hash_cons_wi_ewo_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashSliceConsEwoWi
