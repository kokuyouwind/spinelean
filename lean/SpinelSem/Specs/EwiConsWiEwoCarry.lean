import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiConsWiEwoCarry
import SpinelSem.ArrEwiConsWiEwoCarryLemmas
import SpinelSem.Specs.EwiConsCarryMemo

/-!
# tests/programs/ewi_cons_wi_ewo_carry.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiConsWiEwoCarry.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiConsWiEwoCarry.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiConsWiEwoCarry.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiConsWiEwoCarry

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_cons_wi_ewo_carry.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiConsWiEwoCarry.program =
      { stdout := "[4, 8, 9, 14, 4]\n[4, 8, 9, 0]\n3\nnil\n[4, 8, true]\n[4, 8, 9, 14, false]\n[-3, nil]\n[3, 1, 4, 1, 5]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


open SpinelSem.Specs.EnumrAllNoneBreak (breakIdxVal breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal
  breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.EwiConsCarry (preSum preSum_succ carryCv carryCv_fresh carryCv_keep carryCv_self carryCv_next carryCv_succ
  heldEwiCR_one)
open SpinelSem.Specs.HashEwoConsCarryMemo (preSums preSums_succ accSum accSum_succ visitLen find_range_none find_range_hit)
open SpinelSem.Specs.EwiConsCarryMemo (consSRV_set_low)

/-- ewi_cons_wi_ewo_carry.rb のメソッド表。 -/
def ewMs : Methods := [EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_collect»,
  EwiConsWiEwoCarry.«range_ewi_cons_wi_ewo_carry_acc_index», EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_any_collect»]

theorem ewMs_free : EnumrFree ewMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ewMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#each_with_object", "Enumerator#each_with_object&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#%each_pack&", "Array#[]", "Array#[]=",
      "Array#<<"]) :
    NoDef ewMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **2つの組を除いたヒープでの窓の2番目の書き換えと memo の書き換え**: ブロックが窓の2番目の値の配列 `p1` と memo の番地 `q`
（`L` より前）を書き換えたヒープは、2つの組を除いたヒープから見て `consSRV (ewiCR (carryCv vf) len)` を満たす。 -/
theorem consSRV_carry_memo2 {vf : Nat → Int} {len L q q0 p1 i : Nat} {H : Heap} {ps : List Value} {y : Value} (X : HeapObj)
    (hq0 : q0 + 1 = H.dropLast.dropLast.length) (hqg : arrGet H.dropLast.dropLast q0 = some ps)
    (hps1 : ps[1]? = some (.ref "Array" p1)) (hne : ∀ t (ht : t < ps.length), t ≠ 1 → ps[t] ≠ .ref "Array" p1)
    (hpg1 : arrGet H.dropLast.dropLast p1 = some [y, .int ((i + 1 : Nat) : Int)]) (hqL : q < L) :
    consSRV (ewiCR (carryCv vf) len) L H.dropLast.dropLast
      ((H.set p1 (.arr [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)])).set q X) :=
  consSRV_set_low X (fun _ _ _ _ _ _ hr hag => ewiCR_loc hr hag)
    (consSRV_set_of_dropLast2 (consSRV_ewiCR_set1 hq0 hqg hps1 hne hpg1 (fun j hj => by
      obtain rfl : j = i := by omega
      rw [carryCv_succ]) (fun j t ht => carryCv_keep vf j t ht)) (arrGet_lt hpg1)) hqL

/-!
### 前からの和を memo に集め、`with_index` の番号と比べる `count`

`arr_ewi_cons_wi_ewo_carry_collect(xs, k, o)` は、`m = []` を作ってから
`xs.each_with_index.each_cons(k).with_index(o).each_with_object(m).count { |(s, j), w| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; s[1][0] > j }`
を数え、数を `m` に足して `m` を返す。`with_index` と `each_with_object` はそれぞれ窓ごとに組の配列をヒープの末尾に足してから
渡すので、ブロックが守る約束は、2つの組を除いたヒープから見た `consSRV`（`arr_ewi_cons_wi_ewo_chunkStopsETXSGV`）。
ブロックの分解の引数 `(s, j)` は、意味論では `%d0` で組 `[窓, o + 窓の位置]` を受け取ってから多重代入 `s, j = %d0` をする形
（`masgnM_vars_arr`）。
-/

set_option maxHeartbeats 1600000 in
/-- **`arr_ewi_cons_wi_ewo_carry_collect` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、
`arr_ewi_cons_wi_ewo_carry_collect(xs, k, o)`（`2 ≤ k < 2^62`）は、新しい配列（番地は呼ぶ前のヒープの長さ）を返す。その中身は、
長さ `k` の窓 `j` ごとの前からの和 `preSum vf (j + 1)` を順に並べ、最後に前からの和が `with_index` の番号 `o + j` より大きい窓の数を
足したもの。出力は変えず、`xs` は元のまま。前提は、配列の長さが繰り返しの上限より小さいこと、前からの和と `o + j`・配列の長さまでの
整数がモードに収まること。 -/
theorem arr_ewi_cons_wi_ewo_carry_collect_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j)) (hfitn : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int))
    (hfito : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ∃ st', table ewMs (kk + 10) "arr_ewi_cons_wi_ewo_carry_collect" [.ref "Array" pa, .int n, .int o] c st =
      (.ok (.ref "Array" st.heap.length), st') ∧ st'.out = st.out ∧
      arrGet st'.heap st.heap.length = some (preSums vf (ys.length + 1 - n.toNat) ++
        [.int (cntPos (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) > o + (j : Int))))]) ∧
      arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ewMs (kk + 9)) EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_collect».body c
        { st with env := ["xs", "k", "o"].zip [Value.ref "Array" pa, .int K, .int o] } =
        (.ok (.ref "Array" st.heap.length), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap st.heap.length =
          some (preSums vf S ++ [.int (cntPos S (fun j => decide (preSum vf (j + 1) > o + (j : Int))))]) ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiConsWiEwoCarry.Code.«arr_ewi_cons_wi_ewo_carry_collect_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o)]
    simp -implicitDefEqProofs only [EwiConsWiEwoCarry.Code.«arr_ewi_cons_wi_ewo_carry_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := arrGet_lt hya
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlo : E1.lookup "o" = .int o := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm0 : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ewMs) (k := kk + 7) (b := pa)
      (c := c) (st := { st with env := E1, heap := H0 }) ewMs_free (ewMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ewMs) (k := kk + 7) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) ewMs_free (ewMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ewMs) (k := kk + 7) (b := n1) (off := o)
      (c := c) (st := { st with env := E1, heap := H2 }) ewMs_free (ewMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok, hlm0]
    obtain ⟨fs4, hewo, hC⟩ := enumr_each_with_object_enumr (ms := ewMs) (k := kk + 7) (b := n2) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H3 }) ewMs_free (ewMs_nodef _ (by simp))
    let n3 := H3.length
    let H4 : Heap := H3 ++ [.fields fs4]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > o + (j : Int))
    let W : Nat → Prop := fun j => H4.length ≤ j ∨ j = q
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ m = cntPos i hit ∧
      arrGet s.heap q = some (preSums vf i)
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H4 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := ((hA.obj.append _).append _).append _
    have hqH : q < H4.length := by simp [H4, H3, H2, H1, H0, q]
    have hya4 : arrGet H4 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _) _) _
    have hf2' : fieldsGet H4 n1 = some fs2 := fieldsGet_append_list (fieldsGet_append_list hf2 _) _
    have hpack := arr_ewi_cons_wi_ewo_chunkStopsETXSGV (B := False) (X := False) (W := W) (k := kk) (off := o)
      (a := n3) (d := n2) (b := n1) (e := n0) (ba := pa) (g := .ref "Array" q) (c := c) (h := H4) (cv := carryCv vf)
      ewMs_free (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp))
      (by simp [W, n1, H4, H3, H2, H1, H0, q] <;> omega) (by simp [W, n0, H4, H3, H2, H1, H0, q] <;> omega)
      (by simp [W, H4, H3, H2, H1, H0, q]; omega)
      hO hya4 hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by omega))
      (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    have hmq : arrGet H4 q = some [] :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _) _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTXSG (k := kk + 4) (a := n3) (h := H4)
      (ewMs_nodef _ (by simp)) hC.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hC.obj, (hB.append _).wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp; omega)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => hfitn j (by omega))
      Y { env := E1, out := st.out, heap := H4, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos], by simpa [preSums] using hmq⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm, hmem⟩ hus hR hp
        obtain ⟨rfl, hpl, hR1, hHs⟩ := ewoLRF_get hR hp
        obtain ⟨pw, sw, rfl, hpwl, hpwg0, hR0⟩ := hR1
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hpwg := arrGet_of_dropLast hpwg0
        have hqg := arrGet_of_dropLast (arrGet_of_dropLast hqg0)
        have hpg0 := arrGet_of_dropLast (arrGet_of_dropLast hpg00)
        have hpg1 := arrGet_of_dropLast (arrGet_of_dropLast hpg10)
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        have hsl : H4.length ≤ s.heap.length := hus.1
        have hp1d : p1 < s.heap.dropLast.dropLast.length := arrGet_lt hpg10
        have hl0 : s.heap.dropLast.dropLast.length = s.heap.length - 2 := by simp; omega
        have hq0q : q0 ≠ q := by omega
        have hp1q : p1 ≠ q := by omega
        let Ed : Env := (E1.set "%d0" (.ref "Array" pw)).set "w" (.ref "Array" q)
        have hbind : bindParams E1 ["%d0", "w"] (yieldArgs ["%d0", "w"] [Value.ref "Array" pw, .ref "Array" q] s.heap) = Ed := by
          simp [yieldArgs, bindParams, Ed]
        let Ex : Env := setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)]
        have hres : restoreVars E1 ["s", "j", "w", "%d0"] Ex = E1 := by
          simp [restoreVars, Ex, Ed, setVars, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s", "j", "w", "%d0"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hld : Ed.lookup "%d0" = .ref "Array" pw := by simp [Ed, E1, E0, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by
          simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hld]
        erw [masgnM_vars_arr (st := ⟨Ed, s.out, s.heap, st.frames⟩) (c := c) ["s", "j"] hpwg]
        simp -implicitDefEqProofs only [bindO_ok, show setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)] = Ex from rfl]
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
        have hmq2 : arrGet Hs q = some (preSums vf i) := by
          rw [arrGet_set_ne hp1q]; exact hmem
        -- w << s[1][0]
        simp -implicitDefEqProofs only [hlw, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        erw [arr_shovel_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
        have hqg3 : arrGet Hm q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0q)]; exact hqg2
        have hpg3 : arrGet Hm p1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := by
          rw [arrGet_set_ne hp1q.symm]; exact hpg2
        -- s[1][0] > j
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlj]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp,
          (HeapUpd.set (W := W) (Or.inl hp1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _),
          consSRV_carry_memo2 _ hq0last hqg0 hps1 hne hpg10 hqH,
          ho, hfr', ?_, ?_⟩
        · rw [hm, cntPos_succ]
          by_cases hk' : o + (i : Int) < preSum vf i + vf (i + 1) <;> simp [hk', hit, preSum_succ]
        · rw [preSums_succ, preSum_succ]
          exact arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _)
    have hg0 : ∀ H, HeapUpd W H4 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H4, H3, H2, H1, H0, q] at hx; omega) hya4
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm, hmem⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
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
  exact ⟨_, table_call (m := EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_collect») rfl rfl hb, ho, hm, hg⟩

/-!
### Range で memo の先頭に前からの和を足していき、`with_index` の番号と比べる `find_index`

`range_ewi_cons_wi_ewo_carry_acc_index(lo, up, k, o, t)` は
`(lo..up).each_with_index.each_cons(k).with_index(o).each_with_object([0]).find_index { |(s, j), w| s[1][0] = s[0][0] + s[1][0]; w[0] = w[0] + s[1][0]; w[0] > t + j }`。
memo `[0]` は `with_index` の Enumerator のあとに作る。
-/

set_option maxHeartbeats 1600000 in
/-- **`range_ewi_cons_wi_ewo_carry_acc_index` の仕様**: `range_ewi_cons_wi_ewo_carry_acc_index(lo, up, k, o, t)`（`2 ≤ k < 2^62`）は、
長さ `k` の窓を先頭から見て、前からの和 `lo + … + (lo + j + 1)` の和 `accSum vf (j + 1)` が `t` と `with_index` の番号 `o + j` の和より
大きい最初の窓 `j` の位置を、なければ nil を返す（`breakIdxVal`）。出力は変えない。前提は、Range の長さが繰り返しの上限より小さいこと、
前からの和とその和と、`o + j`・`t + (o + j)`・Range の長さまでの整数がモードに収まること。 -/
theorem range_ewi_cons_wi_ewo_carry_acc_index_call (kk : Nat) (lo up n o t : Int) (c : Ctx) (st : St)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j, j < rangeLen lo up false → Fits c.mode (preSum (fun l => lo + (l : Int)) j))
    (hfitn : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int))
    (hfita : ∀ j, j ≤ rangeLen lo up false → Fits c.mode (accSum (fun l => lo + (l : Int)) j))
    (hfito : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (o + j))
    (hfitt : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (t + (o + j))) :
    ∃ st', table ewMs (kk + 10) "range_ewi_cons_wi_ewo_carry_acc_index" [.int lo, .int up, .int n, .int o, .int t] c st =
      (.ok (breakIdxVal (rangeLen lo up false + 1 - n.toNat) (fun _ => false)
        (fun j => decide (accSum (fun l => lo + (l : Int)) (j + 1) > t + (o + (j : Int))))), st') ∧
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
  have hb : ∃ S2, denote (table ewMs (kk + 9)) EwiConsWiEwoCarry.«range_ewi_cons_wi_ewo_carry_acc_index».body c
        { st with env := ["lo", "up", "k", "o", "t"].zip [Value.int lo, .int up, .int K, .int o, .int t] } =
        (.ok (breakIdxVal S (fun _ => false) (fun j => decide (accSum vf (j + 1) > t + (o + (j : Int))))), S2) ∧ S2.out = st.out := by
    rw [EwiConsWiEwoCarry.Code.«range_ewi_cons_wi_ewo_carry_acc_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsWiEwoCarry.Code.«range_ewi_cons_wi_ewo_carry_acc_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    let E1 : Env := E0
    let H0 : Heap := st.heap
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.lookup, List.lookup]
    have hlof : E1.lookup "o" = .int o := by simp [E1, E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show E0 = E1 from rfl, hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := ewMs) (k := kk + 7) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E1, heap := H0 }) ewMs_free (ewMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ewMs) (k := kk + 7) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) ewMs_free (ewMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlof]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ewMs) (k := kk + 7) (b := n1) (off := o)
      (c := c) (st := { st with env := E1, heap := H2 }) ewMs_free (ewMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode), arrLit, allocO]
    let q := H3.length
    let H3' : Heap := H3 ++ [.arr [.int 0]]
    obtain ⟨fs4, hewo, hC⟩ := enumr_each_with_object_enumr (ms := ewMs) (k := kk + 7) (b := n2) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H3' }) ewMs_free (ewMs_nodef _ (by simp))
    let n3 := H3'.length
    let H4 : Heap := H3' ++ [.fields fs4]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun _ => false
    let hit : Nat → Bool := fun j => decide (accSum vf (j + 1) > t + (o + (j : Int)))
    let W : Nat → Prop := fun j => H4.length ≤ j ∨ j = q
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ arrGet s.heap q = some [.int (accSum vf i)]
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H4 n0 (.range lo up false) (.sym "each_with_index") .nil :=
      ((((hA.obj.append _).append _).append _).append _)
    have hqH : q < H4.length := by simp [H4, H3', q]
    have hH4 : H4.length = q + 2 := by simp [H4, H3', q]
    have hf2' : fieldsGet H4 n1 = some fs2 :=
      fieldsGet_append_list (fieldsGet_append_list (fieldsGet_append_list hf2 _) _) _
    have hpack := range_ewi_cons_wi_ewo_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk) (off := o)
      (a := n3) (d := n2) (b := n1) (e := n0) (g := .ref "Array" q) (c := c) (h := H4) (cv := carryCv vf)
      ewMs_free (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp))
      (by simp [W, n1, H4, H3', q, H3, H2] <;> omega) (by simp [W, n0, H4, H3', q, H3, H2, H1, H0] <;> omega)
      hO hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by rw [rangeVals_length] at hj; omega))
      (fun i hi => by rw [carryCv_fresh hK, rangeVals_getElem])
    have hmq : arrGet H4 q = some [.int 0] :=
      arrGet_append_list (arrGet_append_self _ _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXBSG (k := kk + 4) (a := n3) (h := H4)
      (ewMs_nodef _ (by simp)) hC.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hC.obj, ((hB.append _).append _).wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp; omega)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => hfitn j (by simp at hj; omega))
      Y { env := E1, out := st.out, heap := H4, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun i s e h => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp, by simpa [accSum] using hmq⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hmem⟩ hus hR hp
        obtain ⟨rfl, hpl, hR1, hHs⟩ := ewoLRF_get hR hp
        obtain ⟨pw, sw, rfl, hpwl, hpwg0, hR0⟩ := hR1
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hpwg := arrGet_of_dropLast hpwg0
        have hqg := arrGet_of_dropLast (arrGet_of_dropLast hqg0)
        have hpg0 := arrGet_of_dropLast (arrGet_of_dropLast hpg00)
        have hpg1 := arrGet_of_dropLast (arrGet_of_dropLast hpg10)
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by
          rw [← preSum_succ]; exact hfit _ (by rw [← hyl]; omega)
        have hsl : H4.length ≤ s.heap.length := hus.1
        have hp1d : p1 < s.heap.dropLast.dropLast.length := arrGet_lt hpg10
        have hl0 : s.heap.dropLast.dropLast.length = s.heap.length - 2 := by simp; omega
        have hq0q : q0 ≠ q := by omega
        have hp1q : p1 ≠ q := by omega
        let Ed : Env := (E1.set "%d0" (.ref "Array" pw)).set "w" (.ref "Array" q)
        have hbind : bindParams E1 ["%d0", "w"] (yieldArgs ["%d0", "w"] [Value.ref "Array" pw, .ref "Array" q] s.heap) = Ed := by
          simp [yieldArgs, bindParams, Ed]
        let Ex : Env := setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)]
        have hres : restoreVars E1 ["s", "j", "w", "%d0"] Ex = E1 := by
          simp [restoreVars, Ex, Ed, setVars, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s", "j", "w", "%d0"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hld : Ed.lookup "%d0" = .ref "Array" pw := by simp [Ed, E1, E0, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by
          simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hft : Fits c.mode (t + (o + i)) := hfitt i (by rw [← hyl]; omega)
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hld]
        erw [masgnM_vars_arr (st := ⟨Ed, s.out, s.heap, st.frames⟩) (c := c) ["s", "j"] hpwg]
        simp -implicitDefEqProofs only [bindO_ok, show setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)] = Ex from rfl]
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
        have hmq2 : arrGet Hs q = some [.int (accSum vf i)] := by
          rw [arrGet_set_ne hp1q]; exact hmem
        have hfa : Fits c.mode (accSum vf i + (preSum vf i + vf (i + 1))) := by
          rw [← preSum_succ, ← accSum_succ]; exact hfita _ (by rw [← hyl]; omega)
        -- w[0] = w[0] + s[1][0]
        simp -implicitDefEqProofs only [hlm, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, show arrIndex [Value.int (accSum vf i)] 0 = .int (accSum vf i) from rfl, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfa]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        have hset2 := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, Hs, st.frames⟩) (i := 0)
          (v := .int (accSum vf i + (preSum vf i + vf (i + 1)))) rfl hmq2
          (zs := [.int (accSum vf i + (preSum vf i + vf (i + 1)))]) (by simp [arrSet, normIndex])
        erw [hset2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr [.int (accSum vf i + (preSum vf i + vf (i + 1)))])
        have hmq3 : arrGet Hm q = some [.int (accSum vf i + (preSum vf i + vf (i + 1)))] :=
          arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _
        -- w[0] > t
        simp -implicitDefEqProofs only [hlm, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hmq3]
        simp -implicitDefEqProofs only [bindO_ok, show arrIndex [Value.int (accSum vf i + (preSum vf i + vf (i + 1)))] 0 =
          .int (accSum vf i + (preSum vf i + vf (i + 1))) from rfl, hlt, hlj]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hft]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        have hacc : accSum vf (i + 1) = accSum vf i + (preSum vf i + vf (i + 1)) := by rw [accSum_succ, preSum_succ]
        refine ⟨_, _, rfl, rfl, by simp [hfr],
          (HeapUpd.set (W := W) (Or.inl hp1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _),
          consSRV_carry_memo2 (vf := vf) (len := ys.length) _ hq0last hqg0 hps1 hne hpg10 hqH, ?_, ?_⟩
        · intro ht
          refine ⟨ho, hfr', by simpa using hil, hJ, rfl, ?_⟩
          by_cases hk' : t + (o + (i : Int)) < accSum vf i + (preSum vf i + vf (i + 1))
          · simp [hit, hk', hacc]
          · simp [hk'] at ht
        · intro ht
          refine ⟨ho, hfr', ?_, by rw [hacc]; exact hmq3⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj
          · by_cases hk' : t + (o + (j : Int)) < accSum vf j + (preSum vf j + vf (j + 1))
            · simp [hk'] at ht
            · simp [brk, hit, hacc]; omega)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn, -⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, he, _⟩ | ⟨d', w, rfl, -, he, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (S := S) (fun j hj => hJn j (by rw [rangeVals_length]; exact hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit (S := S) hi hpre hb hh']
      exact ⟨_, rfl, ho⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiConsWiEwoCarry.«range_ewi_cons_wi_ewo_carry_acc_index») rfl rfl hb, ho⟩

/-!
### 前からの和を memo に集める `any?`（`break` で抜ける形）

`arr_ewi_cons_wi_ewo_carry_any_collect(xs, k, o, t)` は、`m = []` を作ってから
`xs.each_with_index.each_cons(k).with_index(o).each_with_object(m).any? { |(s, j), w| s[1][0] = s[0][0] + s[1][0]; w << s[1][0]; break nil if s[1][0] < 0; s[1][0] > t + j }`
を求め、結果を `m` に足して `m` を返す。memo に足すのは `break` の前なので、止まった窓の前からの和も memo に入る。
-/

set_option maxHeartbeats 1600000 in
/-- **`arr_ewi_cons_wi_ewo_carry_any_collect` の仕様**: `arr_ewi_cons_wi_ewo_carry_collect_call` と同じ配列について、
`arr_ewi_cons_wi_ewo_carry_any_collect(xs, k, o, t)`（`2 ≤ k < 2^62`）は、新しい配列（番地は呼ぶ前のヒープの長さ）を返す。その中身は、
長さ `k` の窓を先頭から見て、前からの和 `preSum vf (j + 1)` が負か `t + (o + j)`（`o + j` は `with_index` の番号）より大きい最初の窓
までの前からの和を順に並べ（`visitLen`）、最後に `any?` の値（負の窓が先なら nil、`t + (o + j)` より大きい窓が先なら true、
どちらもなければ false。`breakPredVal`）を足したもの。出力は変えず、`xs` は元のまま。前提は、配列の長さが繰り返しの上限より小さいこと、
前からの和と `o + j`・`t + (o + j)` がモードに収まること。 -/
theorem arr_ewi_cons_wi_ewo_carry_any_collect_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n o t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j, j < ys.length → Fits c.mode (preSum vf j))
    (hfito : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) (hfitt : ∀ j : Nat, j ≤ ys.length → Fits c.mode (t + (o + j))) :
    ∃ st', table ewMs (kk + 10) "arr_ewi_cons_wi_ewo_carry_any_collect" [.ref "Array" pa, .int n, .int o, .int t] c st =
      (.ok (.ref "Array" st.heap.length), st') ∧ st'.out = st.out ∧
      arrGet st'.heap st.heap.length = some (preSums vf (visitLen (ys.length + 1 - n.toNat)
          (fun j => decide (preSum vf (j + 1) < 0) || decide (preSum vf (j + 1) > t + (o + (j : Int))))) ++
        [breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (preSum vf (j + 1) < 0))
          (fun j => decide (preSum vf (j + 1) > t + (o + (j : Int)))) false (fun _ => .nil)]) ∧
      arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 2 ≤ K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ewMs (kk + 9)) EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_any_collect».body c
        { st with env := ["xs", "k", "o", "t"].zip [Value.ref "Array" pa, .int K, .int o, .int t] } =
        (.ok (.ref "Array" st.heap.length), S2) ∧ S2.out = st.out ∧
        arrGet S2.heap st.heap.length = some (preSums vf (visitLen S
          (fun j => decide (preSum vf (j + 1) < 0) || decide (preSum vf (j + 1) > t + (o + (j : Int))))) ++
          [breakPredVal S (fun j => decide (preSum vf (j + 1) < 0)) (fun j => decide (preSum vf (j + 1) > t + (o + (j : Int)))) false
            (fun _ => .nil)]) ∧
        arrGet S2.heap pa = some ys := by
    rw [EwiConsWiEwoCarry.Code.«arr_ewi_cons_wi_ewo_carry_any_collect_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsWiEwoCarry.Code.«arr_ewi_cons_wi_ewo_carry_any_collect», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("o", Value.int o), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok, assign_run, arrLit, allocO]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Array" q)
    let H0 : Heap := st.heap ++ [.arr []]
    have hpq : pa < q := arrGet_lt hya
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlo : E1.lookup "o" = .int o := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm0 : E1.lookup "m" = .ref "Array" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Array" st.heap.length) = E1 from rfl, hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ewMs) (k := kk + 7) (b := pa)
      (c := c) (st := { st with env := E1, heap := H0 }) ewMs_free (ewMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ewMs) (k := kk + 7) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) ewMs_free (ewMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs3, hwi, hB⟩ := with_index_enumr (ms := ewMs) (k := kk + 7) (b := n1) (off := o)
      (c := c) (st := { st with env := E1, heap := H2 }) ewMs_free (ewMs_nodef _ (by simp))
    let n2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok, hlm0]
    obtain ⟨fs4, hewo, hC⟩ := enumr_each_with_object_enumr (ms := ewMs) (k := kk + 7) (b := n2) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H3 }) ewMs_free (ewMs_nodef _ (by simp))
    let n3 := H3.length
    let H4 : Heap := H3 ++ [.fields fs4]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (preSum vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (preSum vf (j + 1) > t + (o + (j : Int)))
    let W : Nat → Prop := fun j => H4.length ≤ j ∨ j = q
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ arrGet s.heap q = some (preSums vf i)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ arrGet s.heap q = some (preSums vf (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        arrGet s.heap q = some (preSums vf (i + 1))
    have hO : EnumObj H4 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := ((hA.obj.append _).append _).append _
    have hqH : q < H4.length := by simp [H4, H3, H2, H1, H0, q]
    have hya4 : arrGet H4 pa = some ys :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list hya _) _) _) _) _
    have hf2' : fieldsGet H4 n1 = some fs2 := fieldsGet_append_list (fieldsGet_append_list hf2 _) _
    have hpack := arr_ewi_cons_wi_ewo_chunkStopsETXSGV (B := True) (X := False) (W := W) (k := kk) (off := o)
      (a := n3) (d := n2) (b := n1) (e := n0) (ba := pa) (g := .ref "Array" q) (c := c) (h := H4) (cv := carryCv vf)
      ewMs_free (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp))
      (by simp [W, n1, H4, H3, H2, H1, H0, q] <;> omega) (by simp [W, n0, H4, H3, H2, H1, H0, q] <;> omega)
      (by simp [W, H4, H3, H2, H1, H0, q]; omega)
      hO hya4 hf2' hr2 hm2 ha2 hfuel (by omega) hK' (fun j hj => hfito j (by omega))
      (fun i hi => by rw [carryCv_fresh hK, hv i hi])
    have hmq : arrGet H4 q = some [] :=
      arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_list (arrGet_append_self _ _) _) _) _) _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBSG (k := kk + 4) (a := n3) (h := H4) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ewMs_nodef _ (by simp [blockName])) hC.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hC.obj, (hB.append _).wiRecv, trivial⟩)
      (by exact consSRV_of_le (by simp; omega)) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H4, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu _ => ⟨a1, a2, a3, hu.arrGet (fun h => by omega) a4⟩)
      (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet (fun h => by omega) a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.arrGet (fun h => by omega) a7⟩)
      (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp, by simpa [preSums] using hmq⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hmem⟩ hus hR hp
        obtain ⟨rfl, hpl, hR1, hHs⟩ := ewoLRF_get hR hp
        obtain ⟨pw, sw, rfl, hpwl, hpwg0, hR0⟩ := hR1
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0last, hqg0, hpsl, hidx0, hidx1, hp1L, -, hpg00, hpg10, hq0p1, hps1, hne⟩ :=
          heldEwiCR_one hR0 hK
        have hpwg := arrGet_of_dropLast hpwg0
        have hqg := arrGet_of_dropLast (arrGet_of_dropLast hqg0)
        have hpg0 := arrGet_of_dropLast (arrGet_of_dropLast hpg00)
        have hpg1 := arrGet_of_dropLast (arrGet_of_dropLast hpg10)
        rw [carryCv_self] at hpg0
        rw [carryCv_next] at hpg1
        have hfs : Fits c.mode (preSum vf i + vf (i + 1)) := by rw [← preSum_succ]; exact hfit _ (by omega)
        have hsl : H4.length ≤ s.heap.length := hus.1
        have hp1d : p1 < s.heap.dropLast.dropLast.length := arrGet_lt hpg10
        have hl0 : s.heap.dropLast.dropLast.length = s.heap.length - 2 := by simp; omega
        have hq0q : q0 ≠ q := by omega
        have hp1q : p1 ≠ q := by omega
        let Ed : Env := (E1.set "%d0" (.ref "Array" pw)).set "w" (.ref "Array" q)
        have hbind : bindParams E1 ["%d0", "w"] (yieldArgs ["%d0", "w"] [Value.ref "Array" pw, .ref "Array" q] s.heap) = Ed := by
          simp [yieldArgs, bindParams, Ed]
        let Ex : Env := setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)]
        have hres : restoreVars E1 ["s", "j", "w", "%d0"] Ex = E1 := by
          simp [restoreVars, Ex, Ed, setVars, E1, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s", "j", "w", "%d0"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hld : Ed.lookup "%d0" = .ref "Array" pw := by simp [Ed, E1, E0, Env.set, Env.lookup, List.lookup]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by
          simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlj : Ex.lookup "j" = .int (o + i) := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ed, setVars, E1, E0, Env.set, Env.lookup, List.lookup]
        have hft : Fits c.mode (t + (o + i)) := hfitt i (by omega)
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hld]
        erw [masgnM_vars_arr (st := ⟨Ed, s.out, s.heap, st.frames⟩) (c := c) ["s", "j"] hpwg]
        simp -implicitDefEqProofs only [bindO_ok, show setVars Ed ["s", "j"] [.ref "Array" q0, .int (o + i)] = Ex from rfl]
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
        have hmq2 : arrGet Hs q = some (preSums vf i) := by
          rw [arrGet_set_ne hp1q]; exact hmem
        -- w << s[1][0]
        simp -implicitDefEqProofs only [hlm, hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        erw [arr_shovel_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hmq2]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        let Hm := Hs.set q (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
        have hqg3 : arrGet Hm q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0q)]; exact hqg2
        have hpg3 : arrGet Hm p1 = some [.int (preSum vf i + vf (i + 1)), .int ((i + 1 : Nat) : Int)] := by
          rw [arrGet_set_ne hp1q.symm]; exact hpg2
        have hmq3 : arrGet Hm q = some (preSums vf (i + 1)) := by
          rw [preSums_succ, preSum_succ]; exact arrGet_set_self (by simp [Hs]; have := arrGet_lt hmem; omega) _
        -- if s[1][0] < 0 then break nil
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hqg3]
        simp -implicitDefEqProofs only [bindO_ok, hidx1, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hm, st.frames⟩) rfl hpg3]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hupd : HeapUpd W s.heap Hm :=
          (HeapUpd.set (W := W) (Or.inl hp1L) _).trans (HeapUpd.set (W := W) (Or.inr rfl) _)
        have hsr := consSRV_carry_memo2 (vf := vf) (len := ys.length) (.arr (preSums vf i ++ [.int (preSum vf i + vf (i + 1))]))
          hq0last hqg0 hps1 hne hpg10 hqH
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
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt, hlj]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hft]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], hupd, hsr, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, preSum_succ]; omega, ?_, hmq3⟩
            by_cases hk' : t + (o + (i : Int)) < preSum vf i + vf (i + 1)
            · simp [hit, hk', preSum_succ]
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, hfr', ?_, hmq3⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t + (o + (j : Int)) < preSum vf j + vf (j + 1)
              · simp [hk'] at ht
              · simp [brk, hit, preSum_succ]; omega)
    have hg0 : ∀ H, HeapUpd W H4 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [W, H4, H3, H2, H1, H0, q] at hx; omega) hya4
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn, hmem⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hmem⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hmem⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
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
    · erw [callBlockO_ok (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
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
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H4, st.frames⟩) hrun hfr]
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
  exact ⟨_, table_call (m := EwiConsWiEwoCarry.«arr_ewi_cons_wi_ewo_carry_any_collect») rfl rfl hb, ho, hm, hg⟩

end SpinelSem.Specs.EwiConsWiEwoCarry
