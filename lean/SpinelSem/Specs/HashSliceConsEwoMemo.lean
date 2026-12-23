import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsEwoMemo
import SpinelSem.HashSliceConsEwoLemmas
import SpinelSem.ElemsEachSetLemmas
import SpinelSem.PairReadLemmas
import SpinelSem.Specs.ArrRangeSliceConsEwoMemo
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak

/-!
# tests/programs/hash_slice_cons_ewo_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsEwoMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsEwoMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsEwoMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsEwoMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_ewo_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsEwoMemo.program =
      { stdout := "3\n2\n1\n0\n2\n-1\n2\n1\n[[[2, 1], [3, 4]], [1, 4]]\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.ArrRangeSliceConsEwoMemo (ewoRF_get memoVals memoVals_succ memoVals_length memoVals_snoc_zero)

/-- hash_slice_cons_ewo_memo.rb のメソッド表。 -/
def hcMs : Methods := [HashSliceConsEwoMemo.«hash_slice_collect_until», HashSliceConsEwoMemo.«hash_cons_count_over_first»,
  HashSliceConsEwoMemo.«hash_slice_collect_index», HashSliceConsEwoMemo.«hash_cons_find»]

theorem hcMs_free : EnumrFree hcMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hcMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_slice", "Hash#each_cons", "Hash#each_slice&", "Hash#each_cons&",
      "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#size", "Array#[]"]) :
    NoDef hcMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hashGet_append3 {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat} (o1 o2 o3 : HeapObj)
    (hh : hashGet h a = some (es, d, m)) : hashGet (h ++ [o1] ++ [o2] ++ [o3]) a = some (es, d, m) :=
  hashGet_append_left (hashGet_append_left (hashGet_append_left hh))

/-!
### Hash の `each_slice(k)` の Enumerator に重ねた `each_with_object(m)` の `any?` で memo に区切りの最初の値を足していく

`hash_slice_collect_until(h, k, t)` は `m = []` のあと
`h.each_slice(k).each_with_object(m).any? { |s, w| break nil if s[0][1] < 0; w << s[0][1]; s[0][1] > t }` を呼び、`m.size` を返す。
`hash_slice_ewo_chunkStopsETX` の書き換えてよい番地 `W` に memo の番地 `q` を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身が
先頭 `i` 個の区切りの最初の値」を入れる。`i` 番目の区切りの最初の組は `h` の `i * k` 番目。回しているあいだだけ書き換わる Hash の
番地は memo と違うので、不変条件は Hash の書き換えに耐える。`break` で抜けても Hash は元に戻る（`B` を真にする）。
-/

/-- **`hash_slice_collect_until` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_slice_collect_until(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りの最初の値を順に memo に足していき、その値が負の区切りに
出会えばそれを足さずに（`break nil`）、`t` より大きい区切りに出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも
出会わなければ区切りの数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_slice_collect_until_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table hcMs (kk + 8) "hash_slice_collect_until" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (firstStopVal (sliceLen es.length n.toNat)
        (fun j => decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) (.int (sliceLen es.length n.toNat))
        (fun j => .int (if vf (j * n.toNat) < 0 then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashSliceConsEwoMemo.«hash_slice_collect_until».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j < 0) || decide (g j > t)) (.int S)
          (fun j => .int (if g j < 0 then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoMemo.Code.«hash_slice_collect_until_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoMemo.Code.«hash_slice_collect_until», RubyM.bind_run, var_run]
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
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hcMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hcMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hcMs_free (hcMs_nodef _ (by simp))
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
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_slice_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a' := n1) (b := n0) (a := pa) (c := c) (h := H2)
      hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (by simp [n0, H0, q])
      (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append3 _ _ _ hh) hK hK' hfuel
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hcMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hR0, rfl⟩ := ewoRF_get hR hp
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocSliceR_atL hR0 (t := 0) (by omega)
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
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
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
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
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
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok]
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
  exact ⟨_, table_call (m := HashSliceConsEwoMemo.«hash_slice_collect_until») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_cons(2)` の Enumerator に重ねた `each_with_object(m)` の `count` で、ブロックが memo に足してから memo を読む

`hash_cons_count_over_first(h)` は `m = []` のあと
`h.each_cons(2).each_with_object(m).count { |s, w| break -1 if s[0][1] < 0; w << s[0][1]; s[1][1] > w[0] }`。不変条件の「`i` 回目までの
memo の中身が先頭 `i` 個の窓の最初の値」から、`i` 回目の `w[0]` は最初の窓の最初の値（`h` の最初の値）になる。
-/

/-- **`hash_cons_count_over_first` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_cons_count_over_first(h)` は、2組ずつの窓を先頭から見て、最初の値が負の窓がなければ、2つ目の値が `h` の最初の値より大きい窓の
数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、
窓の数までの整数がモードに収まること。 -/
theorem hash_cons_count_over_first_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length + 1 - 2 → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_cons_count_over_first" [.ref "Hash" pa] c st =
      (.ok (breakCntVal (es.length + 1 - 2) (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length + 1 - 2
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashSliceConsEwoMemo.«hash_cons_count_over_first».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => decide (vf (j + 1) > vf 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoMemo.Code.«hash_cons_count_over_first_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashSliceConsEwoMemo.Code.«hash_cons_count_over_first», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa)] : Env) = E0 from rfl,
      bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, bindO_ok,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hcMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := 2) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hcMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hcMs_free (hcMs_nodef _ (by simp))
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
    have hqa : ¬ q = pa := by omega
    have hpack := hash_cons_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a' := n1) (b := n0) (a := pa) (n := 2) (c := c) (h := H2)
      hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (by simp [n0, H0, q])
      (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append3 _ _ _ hh) (by omega) (by omega) hfuel
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨hR0, rfl⟩ := ewoRF_get hR hp
        have hil' : i < es.length + 1 - 2 := hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocConsR_atL hR0 (t := 0) (by omega)
        obtain ⟨q1, ps1, p1, hq1e, -, hqg1, hidx1, hp1l, hjt1, hpg1⟩ := assocConsR_atL hR0 (t := 1) (by omega)
        cases hq1e
        obtain rfl := Option.some.inj (hqg.symm.trans hqg1)
        change arrIndex ps 0 = _ at hidx
        change arrIndex ps 1 = _ at hidx1
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval := hv i hjt
        have hval1 := hv (i + 1) hjt1
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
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
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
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
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval1, bindO_ok, dispatch_array, Ex, List.lookup, beq_self_eq_true]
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
  exact ⟨_, table_call (m := HashSliceConsEwoMemo.«hash_cons_count_over_first») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_slice(k)` の Enumerator に重ねた `each_with_object(m)` の `find_index` で memo に区切りの最初の値を足していく

`hash_slice_collect_index(h, k, u, t)` は `m = []` のあと
`h.each_slice(k).each_with_object(m).find_index { |s, w| break nil if s[0][1] > t; w << s[0][1]; s[0][1] == u }` を呼び、`m.size` を
返す。`hash_slice_collect_index` と同じ不変条件で、受け側を `enumr_find_index_twoTXB` にする。
-/

/-- **`hash_slice_collect_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_slice_collect_index(h, k, u, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りの最初の値を順に memo に足していき、その値が `t` より
大きい区切りに出会えばそれを足さずに（`break nil`）、`u` の区切りに出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも
出会わなければ区切りの数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、
区切りの数までの整数がモードに収まること。 -/
theorem hash_slice_collect_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n u t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n.toNat → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_slice_collect_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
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
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashSliceConsEwoMemo.«hash_slice_collect_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j > t) || decide (g j = u)) (.int S)
          (fun j => .int (if g j > t then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashSliceConsEwoMemo.Code.«hash_slice_collect_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoMemo.Code.«hash_slice_collect_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlk]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hcMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hcMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hcMs_free (hcMs_nodef _ (by simp))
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
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_slice_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a' := n1) (b := n0) (a := pa) (c := c) (h := H2)
      hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (by simp [n0, H0, q])
      (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append3 _ _ _ hh) hK hK' hfuel
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hR0, rfl⟩ := ewoRF_get hR hp
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := assocSliceR_atL hR0 (t := 0) (by omega)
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
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [hEf, List.lookup, show ("t" == "w") = false by decide, show ("t" == "s") = false by decide, hlt, evalBinOp_gt,
          liftE, bindO_ok]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : t < vf (i * K)
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_zero' c.mode)]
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
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i * K))]))) := by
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
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh', hq⟩ |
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
  exact ⟨_, table_call (m := HashSliceConsEwoMemo.«hash_slice_collect_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_cons(2)` の Enumerator に重ねた `each_with_object(m)` の `find` で memo に窓の2つ目の値を足していく

`hash_cons_find(h, t)` は `m = []` のあと
`h.each_cons(2).each_with_object(m).find { |s, w| break nil if s[0][1] < 0; w << s[1][1]; s[1][1] > t }` を返す。見つけたときに返す
組の1つ目は窓の配列で、読み戻すと（`readPairs`）`h` の `i` 番目からの2組、2つ目は memo の配列そのもので、その中身は止まるまでに
足した窓の2つ目の値になる。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[窓, memo]` で、窓は読み戻すと組の列 `ps`、memo は番地 `q` の配列 `ms`。 -/
def HashWinMemoAt (H : Heap) (r : Value) (ps : List (Value × Value)) (ms : List Value) : Prop :=
  ∃ p w q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" w, .ref "Array" q] ∧
    readPairs H (.ref "Array" w) = some ps ∧ arrGet H q = some ms

/-- **`hash_cons_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_cons_find(h, t)` は、2組ずつの窓の2つ目の値を先頭から memo に足していき、最初の値が負の窓にも2つ目の値が `t` より大きい窓にも
出会わないか、先に最初の値が負の窓に出会えば（`break nil`）nil を返す。先に2つ目の値が `t` より大きい `i` 番目の窓に出会えば、その値を
足してから組 `[窓, memo]` の配列を返す。窓は `h` の `i` 番目からの2組、memo の中身は先頭 `i + 1` 個の窓の2つ目の値。出力は変えず、
Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_cons_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hfuel : es.length < c.fuel) :
    ∃ r st', table hcMs (kk + 8) "hash_cons_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length + 1 - 2, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∨
          ∃ i < es.length + 1 - 2, (∀ j < i, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < es.length + 1 - 2, (∀ j < i, (decide (vf j < 0) || decide (vf (j + 1) > t)) = false) ∧
          ¬ vf i < 0 ∧ vf (i + 1) > t ∧
          HashWinMemoAt st'.heap r ((es.drop i).take 2) (memoVals (fun j => vf (j + 1)) (i + 1))) := by
  let L := es.length + 1 - 2
  let g : Nat → Int := fun j => vf (j + 1)
  let stop : Nat → Bool := fun j => decide (vf j < 0) || decide (vf (j + 1) > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ vf i < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf (i + 1) > t ∧
        HashWinMemoAt H r ((es.drop i).take 2) (memoVals g (i + 1)))
  have hb : ∃ r S2, denote (table hcMs (kk + 7)) HashSliceConsEwoMemo.«hash_cons_find».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashSliceConsEwoMemo.Code.«hash_cons_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashSliceConsEwoMemo.Code.«hash_cons_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, bindO_ok,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hcMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1, heap := H0 }) (n := 2) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hA⟩ := enumr_each_with_object_enumr (ms := hcMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) hcMs_free (hcMs_nodef _ (by simp))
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
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf (i + 1) > t ∧
        ∃ p w, v = .ref "Array" p ∧ H2.length ≤ p ∧ arrGet s.heap p = some [.ref "Array" w, .ref "Array" q] ∧
          assocConsR es 2 H2.length i s.heap (.ref "Array" w) ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ vf i < 0
    have hf1' : fieldsGet H2 n0 = some fs1 := fieldsGet_append_list hf1 _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_cons_ewo_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a' := n1) (b := n0) (a := pa) (n := 2) (c := c) (h := H2)
      hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (by simp [n0, H0, q])
      (by omega) (fun j hj => by omega)
      hf1' hr1 hm1 ha1 (hashGet_append3 _ _ _ hh) (by omega) (by omega) hfuel
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hA.obj, trivial⟩) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, w, hv, hpl, h1, h2, h3⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, w, hv, hpl, hu.arrGet (by omega) h1,
          assocConsR_stab (fun _ h => by omega) h2 hu, hu.arrGet hqa h3⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, x, rfl, hlop, hpg, hR0⟩ := hR
        have hil' : i < es.length + 1 - 2 := hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg0⟩ := assocConsR_atL hR0 (t := 0) (by omega)
        obtain ⟨q1, ps1, p1, hq1e, -, hqg1, hidx1, hp1l, hjt1, hpg1⟩ := assocConsR_atL hR0 (t := 1) (by omega)
        cases hq1e
        obtain rfl := Option.some.inj (hqg.symm.trans hqg1)
        change arrIndex ps 0 = _ at hidx
        change arrIndex ps 1 = _ at hidx1
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg0
        have hval := hv i hjt
        have hval1 := hv (i + 1) hjt1
        have hql : q < s.heap.length := arrGet_lt hq
        have hqp : pp ≠ q := by omega
        have hqq0 : q ≠ q0 := by omega
        have hqp1 : q ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "s") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        let Ex : Env := ("w", Value.ref "Array" q) :: ("s", Value.ref "Array" q0) :: E1
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hil, rfl, hJ, hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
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
          simp -implicitDefEqProofs only [Ex, List.lookup, beq_self_eq_true, show ("s" == "w") = false by decide, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          erw [arr_index_run (st := ⟨Ex, s.out, _, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval1, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.arr (memoVals g i ++ [.int (vf (i + 1))]))) := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], i, hil, hJ, hneg, ?_, pp,
              q0, rfl, hlop, ?_, assocConsR_stab (X := fun j => j = q) (fun _ h => by omega) hR0
                (HeapUpd.set (W := fun j => j = q) rfl _), hm1⟩
            · by_cases hk : t < vf (i + 1)
              · exact hk
              · simp [hk] at ht
            · show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg
          · intro ht
            refine ⟨ho, by simp [restoreVars, Ex, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < vf (j + 1) := fun hc => by simp [hc] at ht
              simp [stop, hneg]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hp, hn, hg, p, w, rfl, -, h1, h2, h3⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial),
        .inr ⟨i, hi, hp, hn, hg, p, w, q, rfl, h1, assocConsR_readPairs h2, h3⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashSliceConsEwoMemo.«hash_cons_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashSliceConsEwoMemo
