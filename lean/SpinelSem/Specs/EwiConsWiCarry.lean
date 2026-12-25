import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiConsWiCarry
import SpinelSem.ArrEwiConsWiCarryLemmas
import SpinelSem.EnumrTwoFindIndexBreakLemmas
import SpinelSem.Specs.EwiConsCarry

/-!
# tests/programs/ewi_cons_wi_carry.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiConsWiCarry.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiConsWiCarry.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiConsWiCarry.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiConsWiCarry

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_cons_wi_carry.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiConsWiCarry.program =
      { stdout := "4\n2\n3\nnil\ntrue\nfalse\nnil\n[3, 1, 4, 1, 5]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal
  breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.EwiConsCarry (preSum preSum_succ carryCv carryCv_fresh carryCv_keep carryCv_self carryCv_next carryCv_succ
  heldEwiCR_one)

/-- ewi_cons_wi_carry.rb のメソッド表。 -/
def ecwMs : Methods := [EwiConsWiCarry.«arr_ewi_cons_wi_carry_count», EwiConsWiCarry.«range_ewi_cons_wi_carry_index»,
  EwiConsWiCarry.«arr_ewi_cons_wi_carry_any»]

theorem ecwMs_free : EnumrFree ecwMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ecwMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#with_index", "Enumerator#with_index&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#%each_pack&", "Array#[]", "Array#[]="]) :
    NoDef ecwMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **組を除いたヒープでの窓の2番目の書き換え**: ブロックが窓の2番目の値の配列 `p1` を書き換えたヒープは、組を除いたヒープから見て
`consSRV (ewiCR (carryCv vf) len)` を満たす。 -/
theorem consSRV_carry {vf : Nat → Int} {len L q0 p1 i : Nat} {H : Heap} {ps : List Value} {y : Value}
    (hq0 : q0 + 1 = H.dropLast.length) (hqg : arrGet H.dropLast q0 = some ps)
    (hps1 : ps[1]? = some (.ref "Array" p1)) (hne : ∀ t (ht : t < ps.length), t ≠ 1 → ps[t] ≠ .ref "Array" p1)
    (hpg1 : arrGet H.dropLast p1 = some [y, .int ((i + 1 : Nat) : Int)]) :
    consSRV (ewiCR (carryCv vf) len) L H.dropLast
      (H.set p1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])) :=
  consSRV_set_of_dropLast (consSRV_ewiCR_set1 hq0 hqg hps1 hne hpg1 (fun j hj => by
    obtain rfl : j = i := by omega
    rw [carryCv_succ]) (fun j t ht => carryCv_keep vf j t ht)) (arrGet_lt hpg1)

/-!
### 前からの和を `with_index` の番号と比べる `count`

`arr_ewi_cons_wi_carry_count(xs, k, o)` は
`xs.each_with_index.each_cons(k).with_index(o).count { |s, j| s[1][0] = s[0][0] + s[1][0]; s[1][0] > j }`。`with_index` は窓ごとに
組の配列 `[窓, o + 窓の位置]` をヒープの末尾に足してからブロックに渡すので、ブロックが守る約束は、組を除いたヒープから見た `consSRV`
（`arr_ewi_cons_wi_chunkStopsETXSGV`）。
-/

set_option maxHeartbeats 800000 in
/-- **`arr_ewi_cons_wi_carry_count` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、
`arr_ewi_cons_wi_carry_count(xs, k, o)`（`2 ≤ k < 2^62`）は、長さ `k` の窓 `j` のうち、前からの和 `preSum vf (j + 1)` が
`with_index` の番号 `o + j` より大きいものの数を返す。出力は変えず、`xs` は元のまま。前提は、配列の長さが繰り返しの上限より
小さいこと、前からの和と `o + j`・配列の長さまでの整数がモードに収まること。 -/
theorem arr_ewi_cons_wi_carry_count_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int))
    (hfito : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ∃ st', table ecwMs (kk + 8) "arr_ewi_cons_wi_carry_count" [.ref "Array" pa, .int n, .int o] c st =
      (.ok (.int (cntPos (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) > o + (j : Int))))), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecwMs (kk + 7)) EwiConsWiCarry.«arr_ewi_cons_wi_carry_count».body c
        { st with env := ["xs", "k", "o"].zip [Value.ref "Array" pa, .int K, .int o] } =
        (.ok (.int (cntPos S (fun j => decide (preSum vf (j + 1) > o + (j : Int))))), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiConsWiCarry.Code.«arr_ewi_cons_wi_carry_count_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o)]
    simp -implicitDefEqProofs only [EwiConsWiCarry.Code.«arr_ewi_cons_wi_carry_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    have hlo : E0.lookup "o" = .int o := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ecwMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecwMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecwMs_free (ecwMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ecwMs) (k := kk + 5) (b := n1) (off := o)
      (c := c) (st := { st with env := E0, heap := H2 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > o + (j : Int))
    let W : Nat → Prop := fun j => H3.length ≤ j
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H3 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := (hA.obj.append _).append _
    have hpal : pa < st.heap.length := arrGet_lt hya
    have hya3 : arrGet H3 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _
    have hf2' : fieldsGet H3 n1 = some fs2 := fieldsGet_append_list hf2 _
    have hpack := arr_ewi_cons_wi_chunkStopsETXSGV (B := False) (X := False) (W := W) (k := kk) (off := o)
      (a := n2) (b := n1) (e := n0) (ba := pa) (c := c) (h := H3) (cv := carryCv vf)
      ecwMs_free (ecwMs_nodef _ (by simp)) (ecwMs_nodef _ (by simp))
      (by simp [W, n1, H3, H2, H1]) (by simp [W, n0, H3, H2, H1]) (by simp [W, H3, H2, H1]; omega)
      hO hya3 hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by omega))
      (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTXSG (k := kk + 2) (a := n2) (h := H3)
      (ecwMs_nodef _ (by simp)) hB.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hB.wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => hfitn j (by omega))
      Y { env := E0, out := st.out, heap := H3, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ hus hR hp
        obtain ⟨rfl, hpl, hR0, hHs⟩ := ewoLRF_get hR hp
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hqg := arrGet_of_dropLast hqg0
        have hpg0 := arrGet_of_dropLast hpg00
        have hpg1 := arrGet_of_dropLast hpg10
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        let Ex : Env := (E0.set "s" (.ref "Array" q0)).set "j" (.int (o + i))
        have hbind : bindParams E0 ["s", "j"] (yieldArgs ["s", "j"] [Value.ref "Array" q0, .int (o + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hres : restoreVars E0 ["s", "j"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s", "j"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, E0, Env.set, Env.lookup]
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
        -- s[1][0] > j
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlj]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := W) hp1L _, consSRV_carry hq0last hqg0 hps1 hne hpg10,
          ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk' : o + (i : Int) < preSum vf i + vf (i + 1) <;> simp [hk', hit, preSum_succ])
    have hg0 : ∀ H, HeapUpd W H3 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H3, H2, H1] at hx; omega) hya3
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsWiCarry.«arr_ewi_cons_wi_carry_count») rfl rfl hb, ho, hg⟩

/-!
### Range で前からの和から `with_index` の番号を引いて比べる `find_index`

`range_ewi_cons_wi_carry_index(lo, up, k, o, t)` は
`(lo..up).each_with_index.each_cons(k).with_index(o).find_index { |s, j| s[1][0] = s[0][0] + s[1][0]; s[1][0] - j > t }`。
-/

set_option maxHeartbeats 800000 in
/-- **`range_ewi_cons_wi_carry_index` の仕様**: `range_ewi_cons_wi_carry_index(lo, up, k, o, t)`（`2 ≤ k < 2^62`）は、長さ `k` の窓を
先頭から見て、前からの和 `lo + … + (lo + j + 1)` から `with_index` の番号 `o + j` を引いた値が `t` より大きい最初の窓 `j` の
位置を、なければ nil を返す（`breakIdxVal`）。出力は変えない。前提は、Range の長さが繰り返しの上限より小さいこと、前からの和と、
それから番号を引いた値と、`o + j`・Range の長さまでの整数がモードに収まること。 -/
theorem range_ewi_cons_wi_carry_index_call (kk : Nat) (lo up n o t : Int) (c : Ctx) (st : St)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j, j < rangeLen lo up false → Fits c.mode (preSum (fun l => lo + (l : Int)) j))
    (hfitn : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int))
    (hfito : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (o + j))
    (hfitd : ∀ j : Nat, j + 1 < rangeLen lo up false → Fits c.mode (preSum (fun l => lo + (l : Int)) (j + 1) - (o + j))) :
    ∃ st', table ecwMs (kk + 8) "range_ewi_cons_wi_carry_index" [.int lo, .int up, .int n, .int o, .int t] c st =
      (.ok (breakIdxVal (rangeLen lo up false + 1 - n.toNat) (fun _ => false)
        (fun j => decide (preSum (fun l => lo + (l : Int)) (j + 1) - (o + (j : Int)) > t))), st') ∧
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
  have hb : ∃ S2, denote (table ecwMs (kk + 7)) EwiConsWiCarry.«range_ewi_cons_wi_carry_index».body c
        { st with env := ["lo", "up", "k", "o", "t"].zip [Value.int lo, .int up, .int K, .int o, .int t] } =
        (.ok (breakIdxVal S (fun _ => false) (fun j => decide (preSum vf (j + 1) - (o + (j : Int)) > t))), S2) ∧
        S2.out = st.out := by
    rw [EwiConsWiCarry.Code.«range_ewi_cons_wi_carry_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsWiCarry.Code.«range_ewi_cons_wi_carry_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    have hlof : E0.lookup "o" = .int o := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := ecwMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecwMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecwMs_free (ecwMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlof]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ecwMs) (k := kk + 5) (b := n1) (off := o)
      (c := c) (st := { st with env := E0, heap := H2 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun _ => false
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) - (o + (j : Int)) > t)
    let W : Nat → Prop := fun j => H3.length ≤ j
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H3 n0 (.range lo up false) (.sym "each_with_index") .nil := (hA.obj.append _).append _
    have hf2' : fieldsGet H3 n1 = some fs2 := fieldsGet_append_list hf2 _
    have hpack := range_ewi_cons_wi_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk) (off := o)
      (a := n2) (b := n1) (e := n0) (c := c) (h := H3) (cv := carryCv vf)
      ecwMs_free (ecwMs_nodef _ (by simp)) (ecwMs_nodef _ (by simp))
      (by simp [W, n1, H3, H2, H1]) (by simp [W, n0, H3, H2, H1])
      hO hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by rw [rangeVals_length] at hj; omega))
      (fun i hi => by rw [carryCv_fresh hK, rangeVals_getElem])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXBSG (k := kk + 2) (a := n2) (h := H3)
      (ecwMs_nodef _ (by simp)) hB.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hB.wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => hfitn j (by simp at hj; omega))
      Y { env := E0, out := st.out, heap := H3, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ _ => h)
      (fun i s e h => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ hus hR hp
        obtain ⟨rfl, hpl, hR0, hHs⟩ := ewoLRF_get hR hp
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hqg := arrGet_of_dropLast hqg0
        have hpg0 := arrGet_of_dropLast hpg00
        have hpg1 := arrGet_of_dropLast hpg10
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by
          rw [← preSum_succ]; exact hfit _ (by rw [← hyl]; omega)
        have hfd : Fits c.mode (preSum vf i + vf (i + 1) - (o + (i : Int))) := by
          rw [← preSum_succ]; exact hfitd _ (by rw [← hyl]; omega)
        let Ex : Env := (E0.set "s" (.ref "Array" q0)).set "j" (.int (o + i))
        have hbind : bindParams E0 ["s", "j"] (yieldArgs ["s", "j"] [Value.ref "Array" q0, .int (o + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hres : restoreVars E0 ["s", "j"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s", "j"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, E0, Env.set, Env.lookup]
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
        -- s[1][0] - j > t
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlj]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub hfd]
        simp -implicitDefEqProofs only [liftE, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := W) hp1L _,
          consSRV_carry (vf := vf) (len := ys.length) hq0last hqg0 hps1 hne hpg10, ?_, ?_⟩
        · intro ht
          refine ⟨ho, hfr', by simpa using hil, hJ, rfl, ?_⟩
          by_cases hk' : t < preSum vf i + vf (i + 1) - (o + (i : Int))
          · simpa [hit, preSum_succ] using hk'
          · simp [hk'] at ht
        · intro ht
          refine ⟨ho, hfr', ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj
          · by_cases hk' : t < preSum vf j + vf (j + 1) - (o + (j : Int))
            · simp [hk'] at ht
            · simp [brk, hit, preSum_succ]; omega)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, he, _⟩ | ⟨d', w, rfl, -, he, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (S := S) (fun j hj => hJn j (by rw [rangeVals_length]; exact hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit (S := S) hi hpre hb hh']
      exact ⟨_, rfl, ho⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiConsWiCarry.«range_ewi_cons_wi_carry_index») rfl rfl hb, ho⟩

/-!
### `with_index` の番号を足して比べる `any?`（`break` で抜ける形）

`arr_ewi_cons_wi_carry_any(xs, k, o, t)` は
`xs.each_with_index.each_cons(k).with_index(o).any? { |s, j| s[1][0] = s[0][0] + s[1][0]; break nil if s[1][0] < 0; s[1][0] > t + j }`。
-/

set_option maxHeartbeats 800000 in
/-- **`arr_ewi_cons_wi_carry_any` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、
`arr_ewi_cons_wi_carry_any(xs, k, o, t)`（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、前からの和 `preSum vf (j + 1)` が負の窓が
先なら nil、`t + (o + j)` より大きい窓が先なら true、どちらもなければ false を返す（`breakPredVal`）。出力は変えず、`xs` は元のまま。
前提は、配列の長さが繰り返しの上限より小さいこと、前からの和と `o + j`・`t + (o + j)` がモードに収まること。 -/
theorem arr_ewi_cons_wi_carry_any_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int)
    (n o t : Int) (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) (hfito : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (hfitt : ∀ j : Nat, j < ys.length → Fits c.mode (t + (o + j))) :
    ∃ st', table ecwMs (kk + 8) "arr_ewi_cons_wi_carry_any" [.ref "Array" pa, .int n, .int o, .int t] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) < 0))
        (fun j => decide (preSum vf (j + 1) > t + (o + (j : Int)))) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecwMs (kk + 7)) EwiConsWiCarry.«arr_ewi_cons_wi_carry_any».body c
        { st with env := ["xs", "k", "o", "t"].zip [Value.ref "Array" pa, .int K, .int o, .int t] } =
        (.ok (breakPredVal S (fun j => decide (preSum vf (j + 1) < 0)) (fun j => decide (preSum vf (j + 1) > t + (o + (j : Int))))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ arrGet S2.heap pa = some ys := by
    rw [EwiConsWiCarry.Code.«arr_ewi_cons_wi_carry_any_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsWiCarry.Code.«arr_ewi_cons_wi_carry_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    have hlo : E0.lookup "o" = .int o := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ecwMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecwMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecwMs_free (ecwMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ecwMs) (k := kk + 5) (b := n1) (off := o)
      (c := c) (st := { st with env := E0, heap := H2 }) ecwMs_free (ecwMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (preSum vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t + (o + (j : Int)))
    let W : Nat → Prop := fun j => H3.length ≤ j
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H3 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := (hA.obj.append _).append _
    have hpal : pa < st.heap.length := arrGet_lt hya
    have hya3 : arrGet H3 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _
    have hf2' : fieldsGet H3 n1 = some fs2 := fieldsGet_append_list hf2 _
    have hpack := arr_ewi_cons_wi_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk) (off := o)
      (a := n2) (b := n1) (e := n0) (ba := pa) (c := c) (h := H3) (cv := carryCv vf)
      ecwMs_free (ecwMs_nodef _ (by simp)) (ecwMs_nodef _ (by simp))
      (by simp [W, n1, H3, H2, H1]) (by simp [W, n0, H3, H2, H1]) (by simp [W, H3, H2, H1]; omega)
      hO hya3 hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by omega))
      (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBSG (k := kk + 2) (a := n2) (h := H3) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ecwMs_nodef _ (by simp [blockName])) hB.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hB.wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H3, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ _ => h) (fun s e h => h) (fun s H h _ _ _ => h) (fun e s H h _ _ _ => h)
      (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ hus hR hp
        obtain ⟨rfl, hpl, hR0, hHs⟩ := ewoLRF_get hR hp
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hqg := arrGet_of_dropLast hqg0
        have hpg0 := arrGet_of_dropLast hpg00
        have hpg1 := arrGet_of_dropLast hpg10
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        let Ex : Env := (E0.set "s" (.ref "Array" q0)).set "j" (.int (o + i))
        have hbind : bindParams E0 ["s", "j"] (yieldArgs ["s", "j"] [Value.ref "Array" q0, .int (o + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hres : restoreVars E0 ["s", "j"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s", "j"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, E0, Env.set, Env.lookup]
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
        -- if s[1][0] < 0 then break nil
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hupd : HeapUpd W s.heap Hs := HeapUpd.set (W := W) hp1L _
        have hsr := consSRV_carry (vf := vf) (len := ys.length) (L := H3.length) hq0last hqg0 hps1 hne hpg10
        by_cases hneg : preSum vf i + vf (i + 1) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨hupd, hsr⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg, preSum_succ]⟩⟩
        · left
          have hft : Fits c.mode (t + (o + (i : Int))) := hfitt i (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array, lit_run (fits_zero' c.mode)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt, hlj]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hft]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], hupd, hsr, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, preSum_succ]; omega, ?_⟩
            by_cases hk' : t + (o + (i : Int)) < preSum vf i + vf (i + 1)
            · simpa [hit, preSum_succ] using hk'
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t + (o + (j : Int)) < preSum vf j + vf (j + 1)
              · simp [hk'] at ht
              · simp [brk, hit, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd W H3 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H3, H2, H1] at hx; omega) hya3
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H3, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsWiCarry.«arr_ewi_cons_wi_carry_any») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.EwiConsWiCarry
