import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoConsMemo
import SpinelSem.EnumrConsFreshLemmas
import SpinelSem.Specs.HashEwoSliceMemo

/-!
# tests/programs/hash_ewo_cons_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoConsMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoConsMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoConsMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoConsMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_cons_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoConsMemo.program =
      { stdout := "4\n2\n1\n-1\n3\n[[[3, 4], [3, 1, 4]], [[4, 1], [3, 1, 4]]]\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.ArrRangeSliceConsEwoMemo (memoVals memoVals_succ memoVals_length memoVals_snoc_zero)
open SpinelSem.Specs.HashSliceConsEwoMemo (hashGet_append3)
open SpinelSem.Specs.HashEwoSliceMemo (HashSliceMemoAt HashSliceMemoAt.stab)

/-- hash_ewo_cons_memo.rb のメソッド表。 -/
def heMs : Methods := [HashEwoConsMemo.«hash_ewo_cons_collect_until», HashEwoConsMemo.«hash_ewo_cons_count_over_first»,
  HashEwoConsMemo.«hash_ewo_cons_collect_index», HashEwoConsMemo.«hash_ewo_cons_find»]

theorem heMs_free : EnumrFree heMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem heMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#size", "Array#[]"]) :
    NoDef heMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の `each_with_object(m)` の Enumerator に重ねた `each_cons(k)` の `any?` で、窓の中の memo に窓の最初の値を足していく

`hash_ewo_cons_collect_until(h, k, t)` は `m = []` のあと
`h.each_with_object(m).each_cons(k).any? { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }` を呼び、
`m.size` を返す。窓の値は `[組の配列, m]` なので、`s[0][1]` は memo そのもの。`hash_ewo_cons_chunkStopsETX` の書き換えてよい番地
`W` に memo の番地 `q` を入れ、繰り返しの不変条件に「`i` 回目までの memo の中身が先頭 `i` 個の窓の最初の値」を入れる。
窓にためた `[組の配列, m]` の配列は、窓を組み立てているあいだの memo への `<<` で崩れない（`heldConsR`）。
-/

/-- **`hash_ewo_cons_collect_until` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_collect_until(h, k, t)`（`0 < k < 2^62`）は、長さ `k` の窓の最初の値を順に memo に足していき、その値が負の窓に
出会えばそれを足さずに（`break nil`）、`t` より大きい窓に出会えばそれを足してから止まり、memo の要素の数を返す。どちらにも
出会わなければ窓の数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_cons_collect_until_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table heMs (kk + 8) "hash_ewo_cons_collect_until" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (firstStopVal ((es.length + 1 - n.toNat))
        (fun j => decide (vf j < 0) || decide (vf j > t)) (.int ((es.length + 1 - n.toNat : Nat) : Int))
        (fun j => .int (if vf j < 0 then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  let g : Nat → Int := fun j => vf j
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwoConsMemo.«hash_ewo_cons_collect_until».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j < 0) || decide (g j > t)) (.int S)
          (fun j => .int (if g j < 0 then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMemo.Code.«hash_ewo_cons_collect_until_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMemo.Code.«hash_ewo_cons_collect_until», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := heMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_cons_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun j hj => hj ▸ hqH2)
      (by simp [n1, H1, H0, q]; omega) (by simp [n0, H0, q]) (by omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (heMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          let Hs := s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))
          have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hqp0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [es[i].1, es[i].2] := by rw [arrGet_set_ne hqp1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) Hs := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : t < vf i
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf j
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
  exact ⟨_, table_call (m := HashEwoConsMemo.«hash_ewo_cons_collect_until») rfl rfl hb, ho, hg⟩

/-!
### 同じ Enumerator の `count` で、ブロックが memo に足してから memo の先頭を読む

`hash_ewo_cons_count_over_first(h, k)` は `m = []` のあと
`h.each_with_object(m).each_cons(k).count { |s| break -1 if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > s[0][1][0] }`。
不変条件の「`i` 回目までの memo の中身が先頭 `i` 個の窓の最初の値」から、`i` 回目の `s[0][1][0]` は最初の窓の最初の値
（`h` の最初の値）になる。
-/

/-- **`hash_ewo_cons_count_over_first` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）
について、`hash_ewo_cons_count_over_first(h, k)`（`0 < k < 2^62`）は、長さ `k` の窓を先頭から見て、最初の値が負の窓が
なければ、最初の値が `h` の最初の値より大きい窓の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は
元のまま。前提は、組の数が繰り返しの上限より小さいこと、窓の数までの整数がモードに収まること。 -/
theorem hash_ewo_cons_count_over_first_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ (es.length + 1 - n.toNat) → Fits c.mode (j : Int)) :
    ∃ st', table heMs (kk + 8) "hash_ewo_cons_count_over_first" [.ref "Hash" pa, .int n] c st =
      (.ok (breakCntVal ((es.length + 1 - n.toNat)) (fun j => decide (vf j < 0))
        (fun j => decide (vf j > vf 0)) (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := (es.length + 1 - K)
  let g : Nat → Int := fun j => vf j
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwoConsMemo.«hash_ewo_cons_count_over_first».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int K] } =
        (.ok (breakCntVal S (fun j => decide (g j < 0)) (fun j => decide (g j > vf 0)) (fun _ => .int (-1))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMemo.Code.«hash_ewo_cons_count_over_first_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K)]
    simp -implicitDefEqProofs only [HashEwoConsMemo.Code.«hash_ewo_cons_count_over_first», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := heMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > vf 0)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_cons_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun j hj => hj ▸ hqH2)
      (by simp [n1, H1, H0, q]; omega) (by simp [n0, H0, q]) (by omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TX (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.arrGet hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s v ⟨ho, hfr, hJ, hm, hq⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, E0, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          let Hs := s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))
          have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hqp0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [es[i].1, es[i].2] := by rw [arrGet_set_ne hqp1]; exact hpg1
          have hqs : arrGet Hs q = some (memoVals g i ++ [.int (g i)]) := arrGet_set_self hql _
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqs]
          simp -implicitDefEqProofs only [memoVals_snoc_zero, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => j = q) rfl _, ho, hfr', ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, g, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : vf 0 < vf i <;> simp [hk, hit, g]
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
  exact ⟨_, table_call (m := HashEwoConsMemo.«hash_ewo_cons_count_over_first») rfl rfl hb, ho, hg⟩

/-!
### 同じ Enumerator の `find_index` で memo に窓の最初の値を足していく

`hash_ewo_cons_collect_index(h, k, u, t)` は `m = []` のあと
`h.each_with_object(m).each_cons(k).find_index { |s| break nil if s[0][0][1] > t; s[0][1] << s[0][0][1]; s[0][0][1] == u }` を呼び、
`m.size` を返す。`hash_ewo_cons_collect_until` と同じ不変条件で、受け側を `enumr_find_index_TXB` にする。
-/

/-- **`hash_ewo_cons_collect_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）
について、`hash_ewo_cons_collect_index(h, k, u, t)`（`0 < k < 2^62`）は、長さ `k` の窓の最初の値を順に memo に足していき、
その値が `t` より大きい窓に出会えばそれを足さずに（`break nil`）、`u` の窓に出会えばそれを足してから止まり、memo の要素の
数を返す。どちらにも出会わなければ窓の数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの
上限より小さいこと、窓の数までの整数がモードに収まること。 -/
theorem hash_ewo_cons_collect_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int)
    (n u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ (es.length + 1 - n.toNat) → Fits c.mode (j : Int)) :
    ∃ st', table heMs (kk + 8) "hash_ewo_cons_collect_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
      (.ok (firstStopVal ((es.length + 1 - n.toNat))
        (fun j => decide (vf j > t) || decide (vf j = u)) (.int ((es.length + 1 - n.toNat : Nat) : Int))
        (fun j => .int (if vf j > t then j else j + 1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := (es.length + 1 - K)
  let g : Nat → Int := fun j => vf j
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwoConsMemo.«hash_ewo_cons_collect_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (firstStopVal S (fun j => decide (g j > t) || decide (g j = u)) (.int S)
          (fun j => .int (if g j > t then j else j + 1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMemo.Code.«hash_ewo_cons_collect_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMemo.Code.«hash_ewo_cons_collect_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := heMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_cons_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun j hj => hj ▸ hqH2)
      (by simp [n1, H1, H0, q]; omega) (by simp [n0, H0, q]) (by omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E1, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < vf i
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          let Hs := s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))
          have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hqp0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [es[i].1, es[i].2] := by rw [arrGet_set_ne hqp1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) Hs := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil, hJ, by simp [brk, g, hneg], ?_, hm1⟩
            by_cases hk : vf i = u
            · simp [hit, g, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : vf j = u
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
  exact ⟨_, table_call (m := HashEwoConsMemo.«hash_ewo_cons_collect_index») rfl rfl hb, ho, hg⟩

/-!
### 同じ Enumerator の `find` で memo に窓の最初の値を足していき、見つけた窓を返す

`hash_ewo_cons_find(h, k, t)` は `m = []` のあと
`h.each_with_object(m).each_cons(k).find { |s| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }` を返す。
見つけたときに返す窓は `[組の配列, m]` の配列で、memo への `<<` のあとも中身はそのまま（`heldConsR`）。
-/

/-- **`hash_ewo_cons_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_find(h, k, t)`（`0 < k < 2^62`）は、長さ `k` の窓の最初の値を順に memo に足していき、最初の値が負の窓にも
`t` より大きい窓にも出会わないか、先に負の窓に出会えば（`break nil`）nil を返す。先に `t` より大きい `i` 番目の窓に
出会えば、その値を足してからその窓を返す。窓の `j` 番目は `[h の i + j 番目の組, memo]`、memo の中身は先頭 `i + 1` 個の
窓の最初の値（`HashSliceMemoAt`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_cons_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table heMs (kk + 8) "hash_ewo_cons_find" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < (es.length + 1 - n.toNat),
            (decide (vf j < 0) || decide (vf j > t)) = false) ∨
          ∃ i < (es.length + 1 - n.toNat),
            (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < (es.length + 1 - n.toNat),
          (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧
          ¬ vf i < 0 ∧ vf i > t ∧
          HashSliceMemoAt st'.heap r es i n.toNat st.heap.length
            (memoVals (fun j => vf j) (i + 1))) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  let g : Nat → Int := fun j => vf j
  let stop : Nat → Bool := fun j => decide (g j < 0) || decide (g j > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < S, stop j = false) ∨ ∃ i < S, (∀ j < i, stop j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, stop j = false) ∧ ¬ g i < 0 ∧ g i > t ∧
        HashSliceMemoAt H r es i K st.heap.length (memoVals g (i + 1)))
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ r S2, denote (table heMs (kk + 7)) HashEwoConsMemo.«hash_ewo_cons_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwoConsMemo.Code.«hash_ewo_cons_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMemo.Code.«hash_ewo_cons_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := heMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > t)
    let memo : Nat → Heap → Prop := fun j H => arrGet H q = some (memoVals g j)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧
        HashSliceMemoAt s.heap v es i K q (memoVals g (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqH2 : q < H2.length := by simp [H2, H1, H0, q]
    have hqa : ¬ q = pa := by omega
    have hpack := hash_ewo_cons_chunkStopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun j hj => hj ▸ hqH2)
      (by simp [n1, H1, H0, q]; omega) (by simp [n0, H0, q]) (by omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    have hq0 : memo 0 H2 := by
      show arrGet (st.heap ++ [.arr []] ++ [.fields fs1] ++ [.fields fs2]) st.heap.length = _
      rw [arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _)]; rfl
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.arrGet hqa a4⟩) (fun v s e h => h)
      (fun v s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, a7.stab (fun x hx => by omega) hu⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hqq0 : q ≠ q0 := by omega
        have hqp0 : q ≠ p0 := by omega
        have hqp1 : q ≠ p1 := by omega
        have hql : q < s.heap.length := arrGet_lt hq
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq (.int (vf i))
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          let Hs := s.heap.set q (.arr (memoVals g i ++ [.int (vf i)]))
          have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hqq0]; exact hqg
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hqp0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [es[i].1, es[i].2] := by rw [arrGet_set_ne hqp1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, hval, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) Hs := by
            show arrGet _ q = _
            rw [arrGet_set_self hql, memoVals_succ]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            have hk : t < vf i := by
              by_cases hk : t < vf i
              · exact hk
              · simp [hk] at ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, g, hneg], by simp [hit, g, hk], q0, ps, rfl, by omega, hqg', ?_,
              fun j hj => ?_, hm1⟩
            · obtain ⟨q1, ps1, he1, -, hg1, hl1, -⟩ := hR
              cases he1
              obtain rfl := Option.some.inj (hqg.symm.trans hg1)
              exact hl1
            · obtain ⟨q1, ps1, p, qq, he1, -, hg1, hidx1, hpl, hqql, hpgj, hjtj, hqqg⟩ := heldEwoC_at hR (t := j) hj
              cases he1
              obtain rfl := Option.some.inj (hqg.symm.trans hg1)
              exact ⟨p, qq, hidx1, by omega, by omega, by rw [arrGet_set_ne (show q ≠ p by omega)]; exact hpgj, hjtj,
                by rw [arrGet_set_ne (show q ≠ qq by omega)]; exact hqqg⟩
          · intro ht
            refine ⟨ho, hfr', ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf j
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hsm⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, -⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hit, decide_eq_true_eq] at hh'
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inr ⟨i, hi, hpre, hb, hh', hsm⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hi, hpre, hb⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoConsMemo.«hash_ewo_cons_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoConsMemo
