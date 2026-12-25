import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiEwoConsCarryMemo
import SpinelSem.ArrEwiEwoConsCarryLemmas
import SpinelSem.Specs.HashEwoConsCarryMemo

/-!
# tests/programs/ewi_ewo_cons_carry_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiEwoConsCarryMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiEwoConsCarryMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiEwoConsCarryMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiEwoConsCarryMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_ewo_cons_carry_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiEwoConsCarryMemo.program =
      { stdout := "[4, 8, 9, 14, 3]\n[4, 8, 9, 2]\n3\nnil\n[4, 8, true]\n[4, 8, 9, 14, false]\n[-3, nil]\n[3, 1, 4, 1, 5]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal
  breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.EwiConsCarry (preSum preSum_succ carryCv carryCv_fresh carryCv_keep carryCv_self carryCv_next carryCv_succ)
open SpinelSem.Specs.HashEwoConsCarryMemo (preSums preSums_succ accSum accSum_succ visitLen find_range_none find_range_hit)

/-- ewi_ewo_cons_carry_memo.rb のメソッド表。 -/
def eeMs : Methods := [EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_collect», EwiEwoConsCarryMemo.«range_ewi_ewo_cons_carry_acc_index»,
  EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_any_collect»]

theorem eeMs_free : EnumrFree eeMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eeMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#each_cons", "Enumerator#each_cons&", "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&",
      "Enumerator#%each_pack&", "Array#[]", "Array#[]=", "Array#<<"]) :
    NoDef eeMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **版つきの `[値, 番号]`（前からの和を足していく形）**: 窓を `j` 個回したあとの `i` 番目の `[値, 番号]` の配列の中身は、
`carryCv vf j i` と番号 `i`。 -/
def ewiPairCv (vf : Nat → Int) : Nat → Nat → List Value := fun j i => [carryCv vf j i, .int (i : Int)]

/-- 窓（`heldConsLRV (hashEwoCR (ewiPairCv vf) g len)`）の先頭と2番目の値の中身。2番目の値の `[値, 番号]` の配列は、ほかの位置の値が
持つ配列（`headArrs`）とも、窓の配列とも、2番目の値の配列とも違う番地（番号が違うので、Hash の版 `heldPairCv_one` のキーの前提は要らない）。 -/
theorem heldEwiPairCv_one {vf : Nat → Int} {g : Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (hashEwoCR (ewiPairCv vf) g len) n L j H v) (hn : 2 ≤ n) :
    ∃ q ps p0 r0 p1 r1, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps 0 = .ref "Array" p0 ∧ arrIndex ps 1 = .ref "Array" p1 ∧ L ≤ r1 ∧ j + 1 < len ∧
      arrGet H p0 = some [.ref "Array" r0, g] ∧ arrGet H r0 = some [.int (preSum vf j), .int (j : Int)] ∧
      arrGet H p1 = some [.ref "Array" r1, g] ∧
      arrGet H r1 = some [.int (vf (j + 1)), .int ((j + 1 : Nat) : Int)] ∧
      q ≠ r1 ∧ p1 ≠ r1 ∧ ps[1]? = some (.ref "Array" p1) ∧ (∀ t (ht : t < ps.length), t ≠ 1 → ¬ headArrs H ps[t] r1) := by
  obtain ⟨q, ps, p0, r0, rfl, hql, hg, hl, hi0, -, -, -, hg0, hr0⟩ := heldHashEwoCR_at hr (t := 0) (by omega)
  obtain ⟨q', ps', p1, r1, hq', -, hg', -, hi1, -, hL1, hjl, hg1, hr1⟩ := heldHashEwoCR_at hr (t := 1) (by omega)
  cases hq'
  rw [hg] at hg'; cases hg'
  simp -implicitDefEqProofs only [Nat.add_zero, ewiPairCv, carryCv_self] at hg0 hr0
  simp -implicitDefEqProofs only [ewiPairCv, carryCv_next] at hr1
  have hps1 : ps[1]? = some (.ref "Array" p1) := by
    rw [List.getElem?_eq_getElem (by omega), ← arrIndex_of_lt ps (by omega), hi1]
  refine ⟨q, ps, p0, r0, p1, r1, rfl, hql, hg, hl, hi0, hi1, hL1, hjl, hg0, hr0, hg1, hr1, fun he => ?_, fun he => ?_, hps1,
    fun t ht ht1 ⟨p, hv, hx⟩ => ?_⟩
  · subst he; rw [hr1] at hg; cases hg
    have h0 : (0 : Nat) < [Value.int (vf (j + 1)), .int ((j + 1 : Nat) : Int)].length := by simp
    rw [arrIndex_of_lt _ h0] at hi0; simp at hi0
  · subst he; rw [hr1] at hg1; simp at hg1
  · obtain ⟨q'', ps'', pt, rt, hq'', -, hg'', -, hit, -, -, hjt, hgt, hrt⟩ := heldHashEwoCR_at hr (t := t) (by omega)
    cases hq''
    rw [hg] at hg''; cases hg''
    rw [arrIndex_of_lt ps ht] at hit
    rw [hit] at hv; cases hv
    rcases hx with rfl | ⟨vs, hvs, hm⟩
    · rw [hr1] at hgt; simp at hgt
    · rw [hgt] at hvs; cases hvs
      simp at hm
      subst hm
      rw [hr1] at hrt
      simp -implicitDefEqProofs only [ewiPairCv, Option.some.injEq, List.cons.injEq, Value.int.injEq, and_true] at hrt
      omega

/-!
### 前からの和を memo に集める `count`

`arr_ewi_ewo_cons_carry_collect(xs, k, t)` は、`m = []` を memo にして
`xs.each_with_index.each_with_object(m).each_cons(k).count { |s| s[1][0][0] = s[0][0][0] + s[1][0][0]; s[0][1] << s[1][0][0]; s[1][0][0] > t }` を数え、
数を `m` に足して `m` を返す。ブロックは窓の2番目の値の `[値, 番号]` の配列（呼び出しより後ろ）と memo（呼び出しより前）を書き換える。
memo の書き換えは `consSRVF_set_low` で `consSRVF headArrs` を崩さない。
-/

set_option maxHeartbeats 800000 in
/-- **`arr_ewi_ewo_cons_carry_collect` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_ewo_cons_carry_collect(xs, k, t)`
（`2 ≤ k < 2^62`）は、新しい配列（番地は呼ぶ前のヒープの長さ）を返す。その中身は、長さ `k` の窓 `j` ごとの前からの和
`preSum vf (j + 1)` を順に並べ、最後に `t` より大きいものの数を足したもの。出力は変えず、`xs` は元のまま。 -/
theorem arr_ewi_ewo_cons_carry_collect_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table eeMs (kk + 8) "arr_ewi_ewo_cons_carry_collect" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (.ref "Array" st.heap.length), st') ∧ st'.out = st.out ∧
      arrGet st'.heap st.heap.length = some (preSums vf (ys.length + 1 - n.toNat) ++
        [.int (cntPos (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) > t)))]) ∧
      arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table eeMs (kk + 7)) EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_collect».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (.ref "Array" st.heap.length), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap st.heap.length = some (preSums vf S ++ [.int (cntPos S (fun j => decide (preSum vf (j + 1) > t)))]) ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiEwoConsCarryMemo.Code.«arr_ewi_ewo_cons_carry_collect_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiEwoConsCarryMemo.Code.«arr_ewi_ewo_cons_carry_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := arrGet_lt hya
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := eeMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E1, heap := H0 }) eeMs_free (eeMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hB⟩ := enumr_each_with_object_enumr (ms := eeMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) eeMs_free (eeMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs3, hsl, hf3, hr3, hm3, ha3, -⟩ := enumr_each_cons_enumr (ms := eeMs) (k := kk + 5) (b := n1) (c := c)
      (st := { st with env := E1, heap := H2 }) (n := K) eeMs_free (eeMs_nodef _ (by simp)) (by omega) (by omega)
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let W : Nat → Prop := fun j => H3.length ≤ j ∨ j = q
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ m = cntPos i hit ∧
      arrGet s.heap q = some (preSums vf i)
    let Q : Error → St → Prop := fun _ _ => False
    have hOe : EnumObj H3 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := (hA.obj.append _).append _
    have hOb : EnumObj H3 n1 (.ref "Enumerator" n0) (.sym "each_with_object") (.ref "Array" q) := hB.obj.append _
    have hqH : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hH3 : H3.length = q + 4 := by simp [H3, H2, H1, H0, q]
    have hya3 : arrGet H3 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _) _
    have hpack := arr_ewi_ewo_cons_chunkStopsETXSGV (B := False) (X := False) (W := W) (k := kk)
      (g := .ref "Array" q) (a := n2) (b := n1) (e := n0) (ba := pa) (c := c) (h := H3) (cv := ewiPairCv vf)
      eeMs_free (eeMs_nodef _ (by simp)) (eeMs_nodef _ (by simp))
      (by simp [W, n2, H3, H2, H1, H0, q] <;> omega) (by simp [W, n1, H3, H2, H1, H0, q] <;> omega)
      (by simp [W, n0, H3, H2, H1, H0, q] <;> omega) (by simp [W, H3, H2, H1, H0, q]; omega)
      hOe hya3 hOb hf3 hr3 hm3 ha3 hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_fresh hK, hv i hi])
    have hmq : arrGet H3 q = some [] :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n2) (h := H3)
      (eeMs_nodef _ (by simp)) (ValsOther.of_meth hf3 hm3) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by omega))
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos], by simpa [preSums] using hmq⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm, hmem⟩ hus hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldEwiPairCv_one hR hK
        have hjeq : ∀ j, j + 1 < ys.length → arrGet s.heap r1 = some (ewiPairCv vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [ewiPairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hgj.2
          omega
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        have hsl : H3.length ≤ s.heap.length := hus.1
        have hq0q : q0 ≠ q := by omega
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
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hpg02 : arrGet Hs p0 = some [.ref "Array" r0, .ref "Array" q] := by
          rw [arrGet_set_ne (by intro he; subst he; rw [hrg1] at hpg0; simp at hpg0)]; exact hpg0
        have hrg2 : arrGet Hs r1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := arrGet_set_self hr1l _
        have hmq2 : arrGet Hs q = some (preSums vf i) := by
          rw [arrGet_set_ne (by omega)]; exact hmem
        -- s[0][1] << s[1][0][0]
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg02]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        erw [arr_shovel_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
        have hqg3 : arrGet Hm q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0q)]; exact hqg2
        have hpg3 : arrGet Hm p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (by
            intro he; subst he
            have hmem' : Value.ref "Array" r1 ∈ preSums vf i := by
              rw [show preSums vf i = _ from Option.some.inj (hmq2.symm.trans hpg2)]; simp
            simp [preSums] at hmem')]; exact hpg2
        have hrg3 : arrGet Hm r1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := by
          rw [arrGet_set_ne (by omega)]; exact hrg2
        -- s[1][0][0] > t
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hrg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        have hsr := consSRVF_hashEwoCR_set1 (L := H3.length) hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_keep vf j t ht])
        refine ⟨_, _, rfl, by simp,
          (HeapUpd.set (W := W) (Or.inl hr1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _),
          consSRVF_set_low _ (fun _ _ _ _ _ _ hr hag => hashEwoCR_loc hr hag) hsr hqH,
          ho, hfr', ?_, ?_⟩
        · rw [hm, cntPos_succ]
          by_cases hk' : t < preSum vf i + vf (i + 1) <;> simp [hk', hit, preSum_succ]
        · rw [preSums_succ, preSum_succ]
          exact arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _)
    have hg0 : ∀ H, HeapUpd W H3 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H3, H2, H1, H0, q] at hx; omega) hya3
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm, hmem⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok]
      let Ec : Env := E1.set "c" (.int (cntPos (ys.length + 1 - K) hit))
      have hlm2 : Ec.lookup "m" = .ref "Array" q := by simp [Ec, E1, E0, Env.set, Env.lookup, List.lookup]
      have hlc : Ec.lookup "c" = .int (cntPos (ys.length + 1 - K) hit) := by simp [Ec, E1, E0, Env.set, Env.lookup]
      rw [hm]
      simp -implicitDefEqProofs only [show E1.set "c" (.int (cntPos (ys.length + 1 - K) hit)) = Ec from rfl, hlm2, hlc, dispatch_array]
      erw [arr_shovel_run (st := ⟨Ec, s'.out, s'.heap, st.frames⟩) rfl hmem]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlm2]
      refine ⟨_, rfl, ho, arrGet_set_self (by have := hu.1; omega) _, ?_⟩
      exact hg0 _ (hu.trans (HeapUpd.set (W := W) (Or.inr rfl) _))
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hm, hg⟩ := hb
  exact ⟨_, table_call (m := EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_collect») rfl rfl hb, ho, hm, hg⟩

/-!
### memo の先頭に前からの和を足していく `find_index`

`range_ewi_ewo_cons_carry_acc_index(lo, up, k, t)` は
`(lo..up).each_with_index.each_with_object([0]).each_cons(k).find_index { |s| s[1][0][0] = s[0][0][0] + s[1][0][0]; s[0][1][0] = s[0][1][0] + s[1][0][0]; s[0][1][0] > t }`。
ブロックは前の回に memo に書いた値を読む。`j` 番目の窓のあとの memo の先頭は、前からの和の和 `accSum vf (j + 1)`。
-/

set_option maxHeartbeats 6400000 in
/-- **`range_ewi_ewo_cons_carry_acc_index` の仕様**: `range_ewi_ewo_cons_carry_acc_index(lo, up, k, t)`（`2 ≤ k < 2^62`）は、長さ `k` の
窓を先頭から見て、前からの和 `lo + … + (lo + j + 1)` の和 `accSum vf (j + 1)` が `t` より大きい最初の窓 `j` の位置を、なければ nil を
返す（`breakIdxVal`）。出力は変えない。前提は、Range の長さが繰り返しの上限より小さいこと、前からの和とその和と Range の長さまでの
整数がモードに収まること。 -/
theorem range_ewi_ewo_cons_carry_acc_index_call (kk : Nat) (lo up n t : Int) (c : Ctx) (st : St)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j, j < rangeLen lo up false → Fits c.mode (preSum (fun l => lo + (l : Int)) j))
    (hfitn : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int))
    (hfita : ∀ j, j ≤ rangeLen lo up false → Fits c.mode (accSum (fun l => lo + (l : Int)) j)) :
    ∃ st', table eeMs (kk + 8) "range_ewi_ewo_cons_carry_acc_index" [.int lo, .int up, .int n, .int t] c st =
      (.ok (breakIdxVal (rangeLen lo up false + 1 - n.toNat) (fun _ => false)
        (fun j => decide (accSum (fun l => lo + (l : Int)) (j + 1) > t))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let vf : Nat → Int := fun l => lo + (l : Int)
  let ys := rangeVals lo up false
  have hyl : ys.length = rangeLen lo up false := rangeVals_length _ _ _
  let S := (rangeLen lo up false + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by rw [hyl]; show j < rangeLen lo up false + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table eeMs (kk + 7)) EwiEwoConsCarryMemo.«range_ewi_ewo_cons_carry_acc_index».body c
        { st with env := ["lo", "up", "k", "t"].zip [Value.int lo, .int up, .int K, .int t] } =
        (.ok (breakIdxVal S (fun _ => false) (fun j => decide (accSum vf (j + 1) > t))), S2) ∧ S2.out = st.out := by
    rw [EwiEwoConsCarryMemo.Code.«range_ewi_ewo_cons_carry_acc_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiEwoConsCarryMemo.Code.«range_ewi_ewo_cons_carry_acc_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    let E1 := E0
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0 = E1 from rfl, hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := eeMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E1 }) eeMs_free (eeMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H0 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode), arrLit, allocO]
    let q := H0.length
    let H1 : Heap := H0 ++ [.arr [.int 0]]
    obtain ⟨fs2, hewo, hB⟩ := enumr_each_with_object_enumr (ms := eeMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) eeMs_free (eeMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs3, hsl, hf3, hr3, hm3, ha3, -⟩ := enumr_each_cons_enumr (ms := eeMs) (k := kk + 5) (b := n1) (c := c)
      (st := { st with env := E1, heap := H2 }) (n := K) eeMs_free (eeMs_nodef _ (by simp)) (by omega) (by omega)
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun _ => false
    let hit : Nat → Bool := fun j => decide (accSum vf (j + 1) > t)
    let W : Nat → Prop := fun j => H3.length ≤ j ∨ j = q
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ arrGet s.heap q = some [.int (accSum vf i)]
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun _ _ => False
    have hOe : EnumObj H3 n0 (.range lo up false) (.sym "each_with_index") .nil := ((hA.obj.append _).append _).append _
    have hOb : EnumObj H3 n1 (.ref "Enumerator" n0) (.sym "each_with_object") (.ref "Array" q) := hB.obj.append _
    have hqH : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hH3 : H3.length = q + 3 := by simp [H3, H2, H1, H0, q]
    have hpack := range_ewi_ewo_cons_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk)
      (g := .ref "Array" q) (a := n2) (b := n1) (e := n0) (c := c) (h := H3) (cv := ewiPairCv vf)
      eeMs_free (eeMs_nodef _ (by simp)) (eeMs_nodef _ (by simp))
      (by simp [W, n2, H3, H2, H1, H0, q] <;> omega) (by simp [W, n1, H3, H2, H1, H0, q] <;> omega)
      (by simp [W, n0, H3, H2, H1, H0, q] <;> omega)
      hOe hOb hf3 hr3 hm3 ha3 hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_fresh hK, rangeVals_getElem])
    have hmq : arrGet H3 q = some [.int 0] :=
      arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n2) (h := H3)
      (eeMs_nodef _ (by simp)) (ValsOther.of_meth hf3 hm3) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by simp at hj; omega))
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun i s e h => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp, by simpa [accSum] using hmq⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hmem⟩ hus hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldEwiPairCv_one hR hK
        have hjeq : ∀ j, j + 1 < ys.length → arrGet s.heap r1 = some (ewiPairCv vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [ewiPairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hgj.2
          omega
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        have hsl : H3.length ≤ s.heap.length := hus.1
        have hq0q : q0 ≠ q := by omega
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
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hpg02 : arrGet Hs p0 = some [.ref "Array" r0, .ref "Array" q] := by
          rw [arrGet_set_ne (by intro he; subst he; rw [hrg1] at hpg0; simp at hpg0)]; exact hpg0
        have hrg2 : arrGet Hs r1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := arrGet_set_self hr1l _
        have hmq2 : arrGet Hs q = some [.int (accSum vf i)] := by
          rw [arrGet_set_ne (by omega)]; exact hmem
        have hfa : Fits c.mode (accSum vf i + (preSum vf i + vf (i + 1))) := by
          rw [← preSum_succ, ← accSum_succ]; exact hfita _ (by omega)
        -- s[0][1][0] = s[0][1][0] + s[1][0][0]
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg02]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg02]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, show arrIndex [Value.int (accSum vf i)] 0 = .int (accSum vf i) from rfl, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfa]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset2 := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, Hs, st.frames⟩) (i := 0)
          (v := .int (accSum vf i + (preSum vf i + vf (i + 1)))) rfl hmq2
          (zs := [.int (accSum vf i + (preSum vf i + vf (i + 1)))]) (by simp [arrSet, normIndex])
        erw [hset2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr [.int (accSum vf i + (preSum vf i + vf (i + 1)))])
        have hqg3 : arrGet Hm q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0q)]; exact hqg2
        have hpg03 : arrGet Hm p0 = some [.ref "Array" r0, .ref "Array" q] := by
          rw [arrGet_set_ne (by
            intro he; subst he
            have hmem' : Value.ref "Array" r0 ∈ [Value.int (accSum vf i)] := by
              rw [show [Value.int (accSum vf i)] = _ from Option.some.inj (hmq2.symm.trans hpg02)]; simp
            simp at hmem')]; exact hpg02
        have hmq3 : arrGet Hm q = some [.int (accSum vf i + (preSum vf i + vf (i + 1)))] :=
          arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _
        -- s[0][1][0] > t
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg03]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hmq3]
        simp -implicitDefEqProofs only [bindO_ok, show arrIndex [Value.int (accSum vf i + (preSum vf i + vf (i + 1)))] 0 =
          .int (accSum vf i + (preSum vf i + vf (i + 1))) from rfl, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        have hsr := consSRVF_hashEwoCR_set1 (L := H3.length) hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_keep vf j t ht])
        have hacc : accSum vf (i + 1) = accSum vf i + (preSum vf i + vf (i + 1)) := by rw [accSum_succ, preSum_succ]
        refine ⟨_, _, rfl, rfl, by simp [hfr],
          (HeapUpd.set (W := W) (Or.inl hr1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _),
          consSRVF_set_low _ (fun _ _ _ _ _ _ hr hag => hashEwoCR_loc hr hag) hsr hqH, ?_, ?_⟩
        · intro ht
          refine ⟨ho, hfr', by simpa using hil, hJ, rfl, ?_⟩
          by_cases hk' : t < accSum vf i + (preSum vf i + vf (i + 1))
          · simp [hit, hk', hacc]
          · simp [hk'] at ht
        · intro ht
          refine ⟨ho, hfr', ?_, by rw [hacc]; exact hmq3⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj
          · by_cases hk' : t < accSum vf j + (preSum vf j + vf (j + 1))
            · simp [hk'] at ht
            · simp [brk, hit, hacc]; omega)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn, -⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, he, _⟩ | ⟨d', w, rfl, -, he, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (S := S) (fun j hj => hJn j (by rw [rangeVals_length]; exact hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit (S := S) hi hpre hb hh']
      exact ⟨_, rfl, ho⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiEwoConsCarryMemo.«range_ewi_ewo_cons_carry_acc_index») rfl rfl hb, ho⟩

/-!
### 前からの和を memo に集める `any?`（`break` で抜ける形）

`arr_ewi_ewo_cons_carry_any_collect(xs, k, t)` は、`m = []` を memo にして
`xs.each_with_index.each_with_object(m).each_cons(k).any? { |s| s[1][0][0] = s[0][0][0] + s[1][0][0]; s[0][1] << s[1][0][0]; break nil if s[1][0][0] < 0; s[1][0][0] > t }`
を求め、結果を `m` に足して `m` を返す。memo に足すのは `break` の前なので、止まった窓の前からの和も memo に入る。
-/

set_option maxHeartbeats 800000 in
/-- **`arr_ewi_ewo_cons_carry_any_collect` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、
`arr_ewi_ewo_cons_carry_any_collect(xs, k, t)`（`2 ≤ k < 2^62`）は、新しい配列（番地は呼ぶ前のヒープの長さ）を返す。その中身は、
長さ `k` の窓を先頭から見て、前からの和 `preSum vf (j + 1)` が負か `t` より大きい最初の窓までの前からの和を順に並べ（`visitLen`）、
最後に `any?` の値（負の窓が先なら nil、`t` より大きい窓が先なら true、どちらもなければ false。`breakPredVal`）を足したもの。
出力は変えず、`xs` は元のまま。前提は、配列の長さが繰り返しの上限より小さいことと、前からの和がモードに収まること。 -/
theorem arr_ewi_ewo_cons_carry_any_collect_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) :
    ∃ st', table eeMs (kk + 8) "arr_ewi_ewo_cons_carry_any_collect" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (.ref "Array" st.heap.length), st') ∧ st'.out = st.out ∧
      arrGet st'.heap st.heap.length = some (preSums vf (visitLen (ys.length + 1 - n.toNat)
          (fun j => decide (preSum vf (j + 1) < 0) || decide (preSum vf (j + 1) > t))) ++
        [breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) < 0))
          (fun j => decide (preSum vf (j + 1) > t)) false (fun _ => .nil)]) ∧
      arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table eeMs (kk + 7)) EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_any_collect».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (.ref "Array" st.heap.length), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap st.heap.length = some (preSums vf (visitLen S
          (fun j => decide (preSum vf (j + 1) < 0) || decide (preSum vf (j + 1) > t))) ++
          [breakPredVal S (fun j => decide (preSum vf (j + 1) < 0)) (fun j => decide (preSum vf (j + 1) > t)) false
            (fun _ => .nil)]) ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiEwoConsCarryMemo.Code.«arr_ewi_ewo_cons_carry_any_collect_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiEwoConsCarryMemo.Code.«arr_ewi_ewo_cons_carry_any_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := arrGet_lt hya
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := eeMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E1, heap := H0 }) eeMs_free (eeMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hewo, hB⟩ := enumr_each_with_object_enumr (ms := eeMs) (k := kk + 5) (b := n0) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H1 }) eeMs_free (eeMs_nodef _ (by simp))
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs3, hsl, hf3, hr3, hm3, ha3, -⟩ := enumr_each_cons_enumr (ms := eeMs) (k := kk + 5) (b := n1) (c := c)
      (st := { st with env := E1, heap := H2 }) (n := K) eeMs_free (eeMs_nodef _ (by simp)) (by omega) (by omega)
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (preSum vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let W : Nat → Prop := fun j => H3.length ≤ j ∨ j = q
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ arrGet s.heap q = some (preSums vf i)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ arrGet s.heap q = some (preSums vf (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        arrGet s.heap q = some (preSums vf (i + 1))
    have hOe : EnumObj H3 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := (hA.obj.append _).append _
    have hOb : EnumObj H3 n1 (.ref "Enumerator" n0) (.sym "each_with_object") (.ref "Array" q) := hB.obj.append _
    have hqH : q < H3.length := by simp [H3, H2, H1, H0, q]
    have hH3 : H3.length = q + 4 := by simp [H3, H2, H1, H0, q]
    have hya3 : arrGet H3 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _) _
    have hpack := arr_ewi_ewo_cons_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk)
      (g := .ref "Array" q) (a := n2) (b := n1) (e := n0) (ba := pa) (c := c) (h := H3) (cv := ewiPairCv vf)
      eeMs_free (eeMs_nodef _ (by simp)) (eeMs_nodef _ (by simp))
      (by simp [W, n2, H3, H2, H1, H0, q] <;> omega) (by simp [W, n1, H3, H2, H1, H0, q] <;> omega)
      (by simp [W, n0, H3, H2, H1, H0, q] <;> omega) (by simp [W, H3, H2, H1, H0, q]; omega)
      hOe hya3 hOb hf3 hr3 hm3 ha3 hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_fresh hK, hv i hi])
    have hmq : arrGet H3 q = some [] :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n2) (h := H3) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (eeMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf3 hm3) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _))
      hpack
      Y { env := E1, out := st.out, heap := H3, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet (fun h => by omega) a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet (fun h => by omega) a7⟩)
      (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp, by simpa [preSums] using hmq⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hmem⟩ hus hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldEwiPairCv_one hR hK
        have hjeq : ∀ j, j + 1 < ys.length → arrGet s.heap r1 = some (ewiPairCv vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [ewiPairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hgj.2
          omega
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        have hsl : H3.length ≤ s.heap.length := hus.1
        have hq0q : q0 ≠ q := by omega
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
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hpg02 : arrGet Hs p0 = some [.ref "Array" r0, .ref "Array" q] := by
          rw [arrGet_set_ne (by intro he; subst he; rw [hrg1] at hpg0; simp at hpg0)]; exact hpg0
        have hrg2 : arrGet Hs r1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := arrGet_set_self hr1l _
        have hmq2 : arrGet Hs q = some (preSums vf i) := by
          rw [arrGet_set_ne (by omega)]; exact hmem
        -- s[0][1] << s[1][0][0]
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg02]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        erw [arr_shovel_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
        have hqg3 : arrGet Hm q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0q)]; exact hqg2
        have hpg3 : arrGet Hm p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (by
            intro he; subst he
            have hmem' : Value.ref "Array" r1 ∈ preSums vf i := by
              rw [show preSums vf i = _ from Option.some.inj (hmq2.symm.trans hpg2)]; simp
            simp [preSums] at hmem')]; exact hpg2
        have hrg3 : arrGet Hm r1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := by
          rw [arrGet_set_ne (by omega)]; exact hrg2
        have hmq3 : arrGet Hm q = some (preSums vf (i + 1)) := by
          rw [preSums_succ, preSum_succ]; exact arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _
        -- if s[1][0][0] < 0 then break nil
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hrg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hupd : HeapUpd W s.heap Hm :=
          (HeapUpd.set (W := W) (Or.inl hr1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _)
        have hsr := consSRVF_set_low (Fv := headArrs) (Rv := hashEwoCR (ewiPairCv vf) (.ref "Array" q) ys.length)
          (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
          (fun _ _ _ _ _ _ hr hag => hashEwoCR_loc hr hag)
          (consSRVF_hashEwoCR_set1 (L := H3.length) hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [ewiPairCv]; rw [carryCv_keep vf j t ht])) hqH
        by_cases hneg : preSum vf i + vf (i + 1) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨hupd, hsr⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg, preSum_succ], hmq3⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array, lit_run (fits_zero' c.mode)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg3]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hrg3]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], hupd, hsr, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, preSum_succ]; omega, ?_, hmq3⟩
            by_cases hk' : t < preSum vf i + vf (i + 1)
            · simp [hit, hk', preSum_succ]
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, hfr', ?_, hmq3⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t < preSum vf j + vf (j + 1)
              · simp [hk'] at ht
              · simp [brk, hit, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd W H3 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H3, H2, H1, H0, q] at hx; omega) hya3
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn, hmem⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hmem⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hmem⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      simp -implicitDefEqProofs only [bindO_ok]
      let Ec : Env := E1.set "r" (.bool false)
      have hlm2 : Ec.lookup "m" = .ref "Array" q := by simp [Ec, E1, E0, Env.set, Env.lookup, List.lookup]
      have hlc : Ec.lookup "r" = (.bool false) := by simp [Ec, E1, E0, Env.set, Env.lookup]
      simp -implicitDefEqProofs only [show E1.set "r" (.bool false) = Ec from rfl, hlm2, hlc, dispatch_array]
      erw [arr_shovel_run (st := ⟨Ec, _, _, st.frames⟩) rfl hmem]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlm2]
      refine ⟨_, rfl, ho, ?_, hg0 _ (hu.trans (HeapUpd.set (W := W) (Or.inr rfl) _))⟩
      rw [find_range_none (fun j hj => hJn j hj)]
      exact arrGet_set_self (arrGet_lt hmem) _
    · erw [callBlockO_ok (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      simp -implicitDefEqProofs only [bindO_ok, Bool.not_false]
      let Ec : Env := E1.set "r" (.bool true)
      have hlm2 : Ec.lookup "m" = .ref "Array" q := by simp [Ec, E1, E0, Env.set, Env.lookup, List.lookup]
      have hlc : Ec.lookup "r" = (.bool true) := by simp [Ec, E1, E0, Env.set, Env.lookup]
      simp -implicitDefEqProofs only [show E1.set "r" (.bool true) = Ec from rfl, hlm2, hlc, dispatch_array]
      erw [arr_shovel_run (st := ⟨Ec, _, _, st.frames⟩) rfl hmem]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlm2]
      refine ⟨_, rfl, ho, ?_, hg0 _ ((hu trivial).1.trans (HeapUpd.set (W := W) (Or.inr rfl) _))⟩
      rw [find_range_hit hi hpre (by simp [hb, hh'])]
      exact arrGet_set_self (arrGet_lt hmem) _
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      simp -implicitDefEqProofs only [bindO_ok]
      let Ec : Env := E1.set "r" .nil
      have hlm2 : Ec.lookup "m" = .ref "Array" q := by simp [Ec, E1, E0, Env.set, Env.lookup, List.lookup]
      have hlc : Ec.lookup "r" = .nil := by simp [Ec, E1, E0, Env.set, Env.lookup]
      simp -implicitDefEqProofs only [show E1.set "r" .nil = Ec from rfl, hlm2, hlc, dispatch_array]
      erw [arr_shovel_run (st := ⟨Ec, _, _, st.frames⟩) rfl hmem]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlm2]
      refine ⟨_, rfl, ho, ?_, hg0 _ ((hu trivial).1.trans (HeapUpd.set (W := W) (Or.inr rfl) _))⟩
      rw [find_range_hit hi hpre (by simp [hb])]
      exact arrGet_set_self (arrGet_lt hmem) _
  obtain ⟨S2, hb, ho, hm, hg⟩ := hb
  exact ⟨_, table_call (m := EwiEwoConsCarryMemo.«arr_ewi_ewo_cons_carry_any_collect») rfl rfl hb, ho, hm, hg⟩

end SpinelSem.Specs.EwiEwoConsCarryMemo
