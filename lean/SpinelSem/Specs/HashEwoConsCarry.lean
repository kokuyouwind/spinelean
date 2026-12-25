import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoConsCarry
import SpinelSem.HashEwoConsCarryLemmas
import SpinelSem.Specs.EwiConsCarry
import SpinelSem.Specs.HashSliceConsEwoMemo

/-!
# tests/programs/hash_ewo_cons_carry.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoConsCarry.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoConsCarry.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoConsCarry.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoConsCarry

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_cons_carry.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoConsCarry.program =
      { stdout := "3\n2\n2\nnil\ntrue\nfalse\nnil\n{1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal
  breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.HashSliceConsEwoMemo (hashGet_append3)
open SpinelSem.Specs.EwiConsCarry (preSum preSum_succ carryCv carryCv_fresh carryCv_keep carryCv_self carryCv_next carryCv_succ)

/-- hash_ewo_cons_carry.rb のメソッド表。 -/
def hcMs : Methods := [HashEwoConsCarry.«hash_ewo_cons_carry_count», HashEwoConsCarry.«hash_ewo_cons_carry_index»,
  HashEwoConsCarry.«hash_ewo_cons_carry_any»]

theorem hcMs_free : EnumrFree hcMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hcMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#%each_pack&", "Array#[]", "Array#[]="]) :
    NoDef hcMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **版つきの組（前からの和を足していく形）**: 窓を `j` 個回したあとの `i` 番目の組の配列の中身は、キー `kf i` と `carryCv vf j i`。 -/
def pairCv (kf vf : Nat → Int) : Nat → Nat → List Value := fun j i => [.int (kf i), carryCv vf j i]

/-- 窓（`heldConsLRV (hashEwoCR (pairCv kf vf) g len)`）の先頭と2番目の値の中身。キーがどれも違えば（`hkd`）、2番目の組の配列は、
ほかの位置の値が持つ配列（`headArrs`）とも、窓の配列とも、2番目の値の配列とも違う番地。 -/
theorem heldPairCv_one {kf vf : Nat → Int} {g : Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (hashEwoCR (pairCv kf vf) g len) n L j H v) (hn : 2 ≤ n)
    (hkd : ∀ a b, a < len → b < len → kf a = kf b → a = b) :
    ∃ q ps p0 r0 p1 r1, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps 0 = .ref "Array" p0 ∧ arrIndex ps 1 = .ref "Array" p1 ∧ L ≤ r1 ∧ j + 1 < len ∧
      arrGet H p0 = some [.ref "Array" r0, g] ∧ arrGet H r0 = some [.int (kf j), .int (preSum vf j)] ∧
      arrGet H p1 = some [.ref "Array" r1, g] ∧
      arrGet H r1 = some [.int (kf (j + 1)), .int (vf (j + 1))] ∧
      q ≠ r1 ∧ p1 ≠ r1 ∧ ps[1]? = some (.ref "Array" p1) ∧ (∀ t (ht : t < ps.length), t ≠ 1 → ¬ headArrs H ps[t] r1) := by
  obtain ⟨q, ps, p0, r0, rfl, hql, hg, hl, hi0, -, -, -, hg0, hr0⟩ := heldHashEwoCR_at hr (t := 0) (by omega)
  obtain ⟨q', ps', p1, r1, hq', -, hg', -, hi1, -, hL1, hjl, hg1, hr1⟩ := heldHashEwoCR_at hr (t := 1) (by omega)
  cases hq'
  rw [hg] at hg'; cases hg'
  simp -implicitDefEqProofs only [Nat.add_zero, pairCv, carryCv_self] at hg0 hr0
  simp -implicitDefEqProofs only [pairCv, carryCv_next] at hr1
  have hps1 : ps[1]? = some (.ref "Array" p1) := by
    rw [List.getElem?_eq_getElem (by omega), ← arrIndex_of_lt ps (by omega), hi1]
  refine ⟨q, ps, p0, r0, p1, r1, rfl, hql, hg, hl, hi0, hi1, hL1, hjl, hg0, hr0, hg1, hr1, fun he => ?_, fun he => ?_, hps1,
    fun t ht ht1 ⟨p, hv, hx⟩ => ?_⟩
  · subst he; rw [hr1] at hg; cases hg
    have h0 : (0 : Nat) < [Value.int (kf (j + 1)), .int (vf (j + 1))].length := by simp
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
      simp -implicitDefEqProofs only [pairCv, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hrt
      have := hkd _ _ hjl hjt hrt.1
      omega

/-!
### 窓の2番目の組の値に前からの和を書き込む `count`

`hash_ewo_cons_carry_count(h, k, t)` は
`h.each_with_object([t]).each_cons(k).count { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > s[0][1][0] }`。窓の2番目の値の組の配列は
次の窓の先頭の値の組の配列なので、`j` 番目の窓の `s[0][0][1]` は、`j - 1` 番目の窓が書き込んだ前からの和 `preSum vf j`。
（`hash_ewo_cons_chunkStopsETXSGV` の `consSRVF headArrs` で、組の版を窓ごとに進める。）memo `[t]` は呼び出しより前の配列で、
ブロックは書き換えないので、`s[0][1][0]` はいつも `t`。kernel の検査が既定の上限を越えるので上限を上げた。
-/

set_option maxHeartbeats 800000 in
/-- **`hash_ewo_cons_carry_count` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目のキーは整数 `kf j`（どれも違う）、値は整数 `vf j`、
回している `each` はない）について、`hash_ewo_cons_carry_count(h, k, t)`（`2 ≤ k < 2^62`）は、長さ `k` の窓のうち、前からの和
`preSum vf (j + 1)` が `t` より大きい窓 `j` の数を返す。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、
前からの和と組の数までの整数がモードに収まること。 -/
theorem hash_ewo_cons_carry_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hkd : ∀ a b, a < es.length → b < es.length → kf a = kf b → a = b)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j, j < es.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_carry_count" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (.int (cntPos (es.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) > t)))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsCarry.«hash_ewo_cons_carry_count».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (preSum vf (j + 1) > t)))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsCarry.Code.«hash_ewo_cons_carry_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsCarry.Code.«hash_ewo_cons_carry_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlt0 : E0.lookup "t" = .int t := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlt0, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr [.int t]]
    have hpq : pa < q := hashGet_lt_length hh
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E0, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hpack := hash_ewo_cons_chunkStopsETXSGV (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2) (cv := pairCv kf vf)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega)
      hO hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_fresh hK, hk i hi, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ hus hR
        have hiL : i + K ≤ es.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldPairCv_one hR hK hkd
        have hjeq : ∀ j, j + 1 < es.length → arrGet s.heap r1 = some (pairCv kf vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [pairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hkd _ _ (by omega) hj hgj.1
          omega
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
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 1)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hpg02 : arrGet Hs p0 = some [.ref "Array" r0, .ref "Array" q] := by
          rw [arrGet_set_ne (by intro he; subst he; rw [hrg1] at hpg0; simp at hpg0)]; exact hpg0
        have hrg2 : arrGet Hs r1 = some [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))] := arrGet_set_self hr1l _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        have hmq : arrGet H2 q = some [.int t] :=
          arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _
        have hmq2 : arrGet Hs q = some [.int t] := by
          have hqH : q < H2.length := by simp [H2, H1, H0, q]
          rw [arrGet_set_ne (by omega)]
          exact hus.arrGet (fun h => h.elim (fun h => by omega) (fun h => by omega)) hmq
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg02]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, show arrIndex [Value.int t] 0 = .int t from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hr1L _,
          consSRVF_hashEwoCR_set1 hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [pairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_keep vf j t ht]),
          ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk' : t < preSum vf i + vf (i + 1) <;> simp [hk', hit, preSum_succ])
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsCarry.«hash_ewo_cons_carry_count») rfl rfl hb, ho, hg⟩

/-!
### 前からの和を書き込む `find_index`

`hash_ewo_cons_carry_index(h, k, t)` は
`h.each_with_object([]).each_cons(k).find_index { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; s[1][0][1] > t }`。
-/

/-- **`hash_ewo_cons_carry_index` の仕様**: `hash_ewo_cons_carry_count_call` と同じ Hash について、`hash_ewo_cons_carry_index(h, k, t)`
（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、前からの和 `preSum vf (j + 1)` が `t` より大きい最初の窓 `j` の位置を、なければ nil を
返す（`breakIdxVal`）。出力は変えず、Hash は元のまま。前提は `hash_ewo_cons_carry_count_call` と同じ。 -/
theorem hash_ewo_cons_carry_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hkd : ∀ a b, a < es.length → b < es.length → kf a = kf b → a = b)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j, j < es.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_carry_index" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (breakIdxVal (es.length + 1 - n.toNat) (fun _ => false) (fun j => decide (preSum vf (j + 1) > t))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsCarry.«hash_ewo_cons_carry_index».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (breakIdxVal S (fun _ => false) (fun j => decide (preSum vf (j + 1) > t))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsCarry.Code.«hash_ewo_cons_carry_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsCarry.Code.«hash_ewo_cons_carry_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := hashGet_lt_length hh
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E0, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hpack := hash_ewo_cons_chunkStopsETXSGV (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2) (cv := pairCv kf vf)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega)
      hO hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_fresh hK, hk i hi, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _)) hpack
      (fun j hj => hfitn j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldPairCv_one hR hK hkd
        have hjeq : ∀ j, j + 1 < es.length → arrGet s.heap r1 = some (pairCv kf vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [pairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hkd _ _ (by omega) hj hgj.1
          omega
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
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 1)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hrg2 : arrGet Hs r1 = some [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))] := arrGet_set_self hr1l _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hr1L _,
          consSRVF_hashEwoCR_set1 hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [pairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_keep vf j t ht]), ?_, ?_⟩
        · intro ht
          refine ⟨ho, hfr', hil, hJ, rfl, ?_⟩
          by_cases hk' : t < preSum vf i + vf (i + 1)
          · simp [hit, hk', preSum_succ]
          · simp [hk'] at ht
        · intro ht
          refine ⟨ho, hfr', ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj
          · by_cases hk' : t < preSum vf j + vf (j + 1)
            · simp [hk'] at ht
            · simp [brk, hit, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, he, _⟩ | ⟨d', w, rfl, -, he, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsCarry.«hash_ewo_cons_carry_index») rfl rfl hb, ho, hg⟩

/-!
### 前からの和を書き込む `any?`（`break` で抜ける形）

`hash_ewo_cons_carry_any(h, k, t)` は
`h.each_with_object([]).each_cons(k).any? { |s| s[1][0][1] = s[0][0][1] + s[1][0][1]; break nil if s[1][0][1] < 0; s[1][0][1] > t }`。
`break` は書き込んだあとなので、`break` の回も組の版が進む。
-/

/-- **`hash_ewo_cons_carry_any` の仕様**: `hash_ewo_cons_carry_count_call` と同じ Hash について、`hash_ewo_cons_carry_any(h, k, t)`
（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、前からの和 `preSum vf (j + 1)` が負の窓に先に出会えば nil を（`break nil`）、`t` より
大きい窓に先に出会えば true を、どちらにも出会わなければ false を返す（`breakPredVal`）。出力は変えず、Hash は元のまま。前提は
`hash_ewo_cons_carry_count_call` から組の数までの整数がモードに収まることを除いたもの。 -/
theorem hash_ewo_cons_carry_any_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hkd : ∀ a b, a < es.length → b < es.length → kf a = kf b → a = b)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j, j < es.length → Fits c.mode (preSum vf j)) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_carry_any" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (breakPredVal (es.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) < 0))
        (fun j => decide (preSum vf (j + 1) > t)) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsCarry.«hash_ewo_cons_carry_any».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (preSum vf (j + 1) < 0)) (fun j => decide (preSum vf (j + 1) > t))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsCarry.Code.«hash_ewo_cons_carry_any_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsCarry.Code.«hash_ewo_cons_carry_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := hashGet_lt_length hh
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E0, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (preSum vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hpack := hash_ewo_cons_chunkStopsETXSGV (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2) (cv := pairCv kf vf)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega)
      hO hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel (by omega) hK'
      (fun i hi => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_fresh hK, hk i hi, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hcMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSRVF_of_le (Nat.le_refl _))
      hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun s e h => h)
      (fun _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, r0, p1, r1, rfl, hq0last, hqg, hpsl, hidx0, hidx1, hr1L, hjl1, hpg0, hrg0, hpg1, hrg1,
          hq0r1, hp1r1, hps1, hne⟩ := heldPairCv_one hR hK hkd
        have hjeq : ∀ j, j + 1 < es.length → arrGet s.heap r1 = some (pairCv kf vf j (j + 1)) → j = i := by
          intro j hj hgj
          rw [hrg1] at hgj
          simp -implicitDefEqProofs only [pairCv, carryCv_next, Option.some.injEq, List.cons.injEq, Value.int.injEq] at hgj
          have := hkd _ _ (by omega) hj hgj.1
          omega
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
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg0, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg0, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 1)
          (v := .int (preSum vf i + vf (i + 1))) rfl hrg1
          (zs := [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set r1 (.arr [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))])
        have hr1l : r1 < s.heap.length := arrGet_lt hrg1
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0r1)]; exact hqg
        have hpg2 : arrGet Hs p1 = some [.ref "Array" r1, .ref "Array" q] := by
          rw [arrGet_set_ne (Ne.symm hp1r1)]; exact hpg1
        have hrg2 : arrGet Hs r1 = some [.int (kf (i + 1)), .int (preSum vf i + vf (i + 1))] := arrGet_set_self hr1l _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hupd : HeapUpd (fun j => H2.length ≤ j) s.heap Hs := HeapUpd.set (W := fun j => H2.length ≤ j) hr1L _
        have hsr : consSRVF headArrs (hashEwoCR (pairCv kf vf) (.ref "Array" q) es.length) H2.length s.heap Hs :=
          consSRVF_hashEwoCR_set1 hq0last hqg hps1 hpg1 hp1r1 hne (fun j hj hgj => by
            obtain rfl : j = i := hjeq j hj hgj
            simp -implicitDefEqProofs only [pairCv]; rw [carryCv_succ]) (fun j t ht => by simp -implicitDefEqProofs only [pairCv]; rw [carryCv_keep vf j t ht])
        by_cases hneg : preSum vf i + vf (i + 1) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨hupd, hsr⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg, preSum_succ]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array, lit_run (fits_zero' c.mode)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hrg2]
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], hupd, hsr, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, preSum_succ]; omega, ?_⟩
            by_cases hk' : t < preSum vf i + vf (i + 1)
            · simp [hit, hk', preSum_succ]
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t < preSum vf j + vf (j + 1)
              · simp [hk'] at ht
              · simp [brk, hit, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsCarry.«hash_ewo_cons_carry_any») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoConsCarry
