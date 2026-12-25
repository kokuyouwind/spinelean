import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiConsCarry
import SpinelSem.ArrEwiConsCarryLemmas
import SpinelSem.EnumrChainLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak

/-!
# tests/programs/ewi_cons_carry.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiConsCarry.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiConsCarry.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiConsCarry.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiConsCarry

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_cons_carry.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiConsCarry.program =
      { stdout := "3\n2\n2\nnil\ntrue\nnil\ntrue\n[3, 1, 4, 1, 5]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal
  breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)

/-- ewi_cons_carry.rb のメソッド表。 -/
def ccMs : Methods := [EwiConsCarry.«arr_ewi_cons_carry_count», EwiConsCarry.«range_ewi_cons_carry_index»,
  EwiConsCarry.«arr_ewi_cons_carry_any»]

theorem ccMs_free : EnumrFree ccMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ccMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#%each_pack&", "Array#[]", "Array#[]="]) :
    NoDef ccMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **前からの和**: `vf 0 + … + vf i`。 -/
def preSum (vf : Nat → Int) (i : Nat) : Int := ((List.range (i + 1)).map vf).sum

theorem preSum_zero (vf : Nat → Int) : preSum vf 0 = vf 0 := by simp [preSum]

theorem preSum_succ (vf : Nat → Int) (i : Nat) : preSum vf (i + 1) = preSum vf i + vf (i + 1) := by
  simp -implicitDefEqProofs only [preSum]
  rw [List.range_succ (n := i + 1), List.map_append, List.sum_append]
  simp

/-- **版つきの値（前からの和を足していく形）**: 窓を `j` 個回したあと、`i` 番目の `[値, 番号]` の値は、`i ≤ j` なら前からの和
`preSum vf i`（`i` 番目は `i - 1` 番目の窓の2番目で書き換わる）、そうでなければ元の値 `vf i`。 -/
def carryCv (vf : Nat → Int) : Nat → Nat → Value := fun j i => .int (if i ≤ j then preSum vf i else vf i)

theorem carryCv_fresh {vf : Nat → Int} {K : Nat} (hK : 2 ≤ K) (i : Nat) : carryCv vf (i + 1 - K) i = .int (vf i) := by
  simp -implicitDefEqProofs only [carryCv]
  by_cases hi : i = 0
  · subst hi; simp [preSum_zero]
  · simp [show ¬ i ≤ i + 1 - K by omega]

theorem carryCv_keep (vf : Nat → Int) (j t : Nat) (ht : 2 ≤ t) : carryCv vf (j + 1) (j + t) = carryCv vf j (j + t) := by
  simp [carryCv, show ¬ j + t ≤ j + 1 by omega, show ¬ j + t ≤ j by omega]

theorem carryCv_self (vf : Nat → Int) (j : Nat) : carryCv vf j j = .int (preSum vf j) := by simp [carryCv]

theorem carryCv_next (vf : Nat → Int) (j : Nat) : carryCv vf j (j + 1) = .int (vf (j + 1)) := by
  simp [carryCv, show ¬ j + 1 ≤ j by omega]

theorem carryCv_succ (vf : Nat → Int) (j : Nat) : carryCv vf (j + 1) (j + 1) = .int (preSum vf j + vf (j + 1)) := by
  rw [carryCv_self, preSum_succ]

/-- 窓（`heldConsLRV (ewiCR cv len)`）の値の配列はどれも `[値, 番号]` で番号が違うので、2番目の値の配列は、ほかの位置の値の配列とも、
窓の配列とも違う番地。 -/
theorem heldEwiCR_one {cv : Nat → Nat → Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (ewiCR cv len) n L j H v) (hn : 2 ≤ n) :
    ∃ q ps p0 p1, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps 0 = .ref "Array" p0 ∧ arrIndex ps 1 = .ref "Array" p1 ∧ L ≤ p1 ∧ j + 1 < len ∧
      arrGet H p0 = some [cv j j, .int (j : Int)] ∧ arrGet H p1 = some [cv j (j + 1), .int ((j + 1 : Nat) : Int)] ∧
      q ≠ p1 ∧ ps[1]? = some (.ref "Array" p1) ∧ (∀ t (ht : t < ps.length), t ≠ 1 → ps[t] ≠ .ref "Array" p1) := by
  obtain ⟨q, ps, p0, rfl, hql, hg, hl, hi0, -, -, hg0⟩ := heldEwiCR_at hr (t := 0) (by omega)
  obtain ⟨q', ps', p1, hq', -, hg', -, hi1, hL1, hjl, hg1⟩ := heldEwiCR_at hr (t := 1) (by omega)
  cases hq'
  rw [hg] at hg'; cases hg'
  have hps1 : ps[1]? = some (.ref "Array" p1) := by
    rw [List.getElem?_eq_getElem (by omega), ← arrIndex_of_lt ps (by omega), hi1]
  refine ⟨q, ps, p0, p1, rfl, hql, hg, hl, hi0, hi1, hL1, hjl, by simpa using hg0, hg1, fun he => ?_, hps1, fun t ht ht1 he => ?_⟩
  · subst he; rw [hg1] at hg; cases hg; simp at hps1
  · obtain ⟨q'', ps'', pt, hq'', -, hg'', -, hit, -, -, hgt⟩ := heldEwiCR_at hr (t := t) (by omega)
    cases hq''
    rw [hg] at hg''; cases hg''
    rw [arrIndex_of_lt ps ht, he] at hit
    cases hit
    rw [hg1] at hgt
    simp at hgt
    omega

/-!
### 窓の2番目の値に前からの和を書き込む `count`

`arr_ewi_cons_carry_count(xs, k, t)` は
`xs.each_with_index.each_cons(k).count { |s| s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }`。窓の2番目の `[値, 番号]` の配列は次の窓の
先頭に入るので、`j` 番目の窓の `s[0][0]` は、`j - 1` 番目の窓が書き込んだ前からの和 `preSum vf j`。
（`arr_ewi_cons_chunkStopsETXSGV` の `consSRV` で、値の版を窓ごとに進める。）
-/

/-- **`arr_ewi_cons_carry_count` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_cons_carry_count(xs, k, t)`
（`2 ≤ k < 2^62`）は、長さ `k` の窓のうち、前からの和 `preSum vf (j + 1)` が `t` より大きい窓 `j` の数を返す。出力は変えず、配列は
元のまま。前提は、要素の数が繰り返しの上限より小さいこと、前からの和がモードに収まること。 -/
theorem arr_ewi_cons_carry_count_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table ccMs (kk + 8) "arr_ewi_cons_carry_count" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (.int (cntPos (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) > t)))), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ccMs (kk + 7)) EwiConsCarry.«arr_ewi_cons_carry_count».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (preSum vf (j + 1) > t)))), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiConsCarry.Code.«arr_ewi_cons_carry_count_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsCarry.Code.«arr_ewi_cons_carry_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ccMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ccMs_free (ccMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ccMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ccMs_free (ccMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpal : pa < st.heap.length := arrGet_lt hya
    have hpack := arr_ewi_cons_chunkStopsETXSGV (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2) (cv := carryCv vf)
      ccMs_free (ccMs_nodef _ (by simp)) (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) (by simp [H2, H1]; omega)
      hO hya2 hf2 hr2 hm2 ha2 hfuel (by omega) hK' (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n1) (h := H2)
      (ccMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRV_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hp1L, -, hpg0, hpg1, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR hK
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (preSum vf i + vf (i + 1))) rfl hpg1
          (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set p1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
        have hp1l : p1 < s.heap.length := arrGet_lt hpg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] :=
          arrGet_set_self hp1l _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hp1L _,
          consSRV_ewiCR_set1 hq0last hqg hps1 hne hpg1 (fun j hj => by
            obtain rfl : j = i := by omega
            rw [carryCv_succ]) (fun j t ht => carryCv_keep vf j t ht), ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk : t < preSum vf i + vf (i + 1) <;> simp [hk, hit, preSum_succ])
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hu.arrGet (by simp [H2, H1]; omega) hya2⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hya'⟩ := hb
  exact ⟨_, table_call (m := EwiConsCarry.«arr_ewi_cons_carry_count») rfl rfl hb, ho, hya'⟩

/-!
### Range で前からの和を書き込む `find_index`

`range_ewi_cons_carry_index(lo, up, k, t)` は
`(lo..up).each_with_index.each_cons(k).find_index { |s| s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }`。
-/

/-- **`range_ewi_cons_carry_index` の仕様**: `range_ewi_cons_carry_index(lo, up, k, t)`（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、
前からの和 `lo + … + (lo + j + 1)` が `t` より大きい最初の窓 `j` の位置を、なければ nil を返す。出力は変えない。前提は、Range の長さが
繰り返しの上限より小さいこと、前からの和と Range の長さまでの整数がモードに収まること。 -/
theorem range_ewi_cons_carry_index_call (kk : Nat) (lo up n t : Int) (c : Ctx) (st : St)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j, j < rangeLen lo up false → Fits c.mode (preSum (fun l => lo + (l : Int)) j))
    (hfitn : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table ccMs (kk + 8) "range_ewi_cons_carry_index" [.int lo, .int up, .int n, .int t] c st =
      (.ok (breakIdxVal (rangeLen lo up false + 1 - n.toNat) (fun _ => false)
        (fun j => decide (preSum (fun l => lo + (l : Int)) (j + 1) > t))), st') ∧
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
  have hb : ∃ S2, denote (table ccMs (kk + 7)) EwiConsCarry.«range_ewi_cons_carry_index».body c
        { st with env := ["lo", "up", "k", "t"].zip [Value.int lo, .int up, .int K, .int t] } =
        (.ok (breakIdxVal S (fun _ => false) (fun j => decide (preSum vf (j + 1) > t))), S2) ∧ S2.out = st.out := by
    rw [EwiConsCarry.Code.«range_ewi_cons_carry_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsCarry.Code.«range_ewi_cons_carry_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := ccMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) ccMs_free (ccMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ccMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ccMs_free (ccMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun _ => false
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.range lo up false) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := range_ewi_cons_chunkStopsETXSGV (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk + 2)
      (a := n1) (b := n0) (c := c) (h := H2) (cv := carryCv vf)
      ccMs_free (ccMs_nodef _ (by simp)) (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) hO hf2 hr2 hm2 ha2 hfuel (by omega) hK'
      (fun i hi => by rw [carryCv_fresh hK, rangeVals_getElem])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n1) (h := H2)
      (ccMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRV_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by simp at hj; omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hp1L, -, hpg0, hpg1, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR hK
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by
          rw [← preSum_succ]; exact hfit _ (by rw [← hyl]; omega)
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (preSum vf i + vf (i + 1))) rfl hpg1
          (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set p1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
        have hp1l : p1 < s.heap.length := arrGet_lt hpg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] :=
          arrGet_set_self hp1l _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hp1L _,
          consSRV_ewiCR_set1 hq0last hqg hps1 hne hpg1 (fun j hj => by
            obtain rfl : j = i := by omega
            rw [carryCv_succ]) (fun j t ht => carryCv_keep vf j t ht), ?_, ?_⟩
        · intro ht
          refine ⟨ho, hfr', by rw [rangeVals_length] at hil; exact hil, hJ, rfl, ?_⟩
          by_cases hk : t < preSum vf i + vf (i + 1)
          · simp [hit, hk, preSum_succ]
          · simp [hk] at ht
        · intro ht
          refine ⟨ho, hfr', ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj
          · by_cases hk : t < preSum vf j + vf (j + 1)
            · simp [hk] at ht
            · simp [brk, hit, preSum_succ]; omega)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, he, _⟩ | ⟨d', w, rfl, -, he, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (S := S) (fun j hj => hJn j (by rw [rangeVals_length]; exact hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit (S := S) hi hpre hb hh']
      exact ⟨_, rfl, ho⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiConsCarry.«range_ewi_cons_carry_index») rfl rfl hb, ho⟩

/-!
### 前からの和を書き込む `any?`（`break` で抜ける形）

`arr_ewi_cons_carry_any(xs, k, t)` は
`xs.each_with_index.each_cons(k).any? { |s| break nil if s[1][0] < 0; s[1][0] = s[0][0] + s[1][0]; s[1][0] > t }`。
`break` の判定は、まだ書き換えていない2番目の元の値で見る。
-/

/-- **`arr_ewi_cons_carry_any` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_cons_carry_any(xs, k, t)`
（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、2番目の元の値 `vf (j + 1)` が負の窓に先に出会えば nil を（`break nil`）、前からの和
`preSum vf (j + 1)` が `t` より大きい窓に先に出会えば true を、どちらにも出会わなければ false を返す（`breakPredVal`）。出力は変えず、
配列は元のまま。前提は、要素の数が繰り返しの上限より小さいこと、前からの和がモードに収まること。 -/
theorem arr_ewi_cons_carry_any_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) :
    ∃ st', table ccMs (kk + 8) "arr_ewi_cons_carry_any" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (vf (j + 1) < 0))
        (fun j => decide (preSum vf (j + 1) > t)) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ccMs (kk + 7)) EwiConsCarry.«arr_ewi_cons_carry_any».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf (j + 1) < 0)) (fun j => decide (preSum vf (j + 1) > t))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ arrGet S2.heap pa = some ys := by
    rw [EwiConsCarry.Code.«arr_ewi_cons_carry_any_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsCarry.Code.«arr_ewi_cons_carry_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ccMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ccMs_free (ccMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ccMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ccMs_free (ccMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ arrGet s.heap pa = some ys
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        arrGet s.heap pa = some ys
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpal : pa < st.heap.length := arrGet_lt hya
    have hpack := arr_ewi_cons_chunkStopsETXSGV (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2) (cv := carryCv vf)
      ccMs_free (ccMs_nodef _ (by simp)) (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) (by simp [H2, H1]; omega)
      hO hya2 hf2 hr2 hm2 ha2 hfuel (by omega) hK' (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ccMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRV_of_le (Nat.le_refl _)) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun s e h => h)
      (fun _ _ ⟨a, b, i, hi, c, d, e, g⟩ hu _ _ => ⟨a, b, i, hi, c, d, e, hu.arrGet id g⟩)
      (fun _ _ _ ⟨a, b, i, hi, c, d, f, g⟩ hu _ _ => ⟨a, b, i, hi, c, d, f, hu.arrGet id g⟩) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ hu0 hR
        have hga : arrGet s.heap pa = some ys := hu0.arrGet (fun hx => by simp [H2, H1] at hx; omega) hya2
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hp1L, -, hpg0, hpg1, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR hK
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (i + 1) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun h => h.elim, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg], hga⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, lit_run (fits_zero' c.mode), hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .int (preSum vf i + vf (i + 1))) rfl hpg1
            (zs := [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)]) (by simp [arrSet, normIndex])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set p1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])
          have hp1l : p1 < s.heap.length := arrGet_lt hpg1
          have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p1)]; exact hqg
          have hpg2 : arrGet Hs p1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] :=
            arrGet_set_self hp1l _
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hp1L _,
            consSRV_ewiCR_set1 hq0last hqg hps1 hne hpg1 (fun j hj => by
              obtain rfl : j = i := by omega
              rw [carryCv_succ]) (fun j t ht => carryCv_keep vf j t ht), ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, hneg], ?_, ?_⟩
            · by_cases hk : t < preSum vf i + vf (i + 1)
              · simp [hit, hk, preSum_succ]
              · simp [hk] at ht
            · show arrGet Hs pa = some ys
              rw [arrGet_set_ne (by simp [H2, H1] at hp1L; omega)]; exact hga
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < preSum vf j + vf (j + 1)
              · simp [hk] at ht
              · simp [brk, hit, hk, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [H2, H1] at hx; omega) hya2
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh', hga⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hga⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hga⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hga⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsCarry.«arr_ewi_cons_carry_any») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.EwiConsCarry
