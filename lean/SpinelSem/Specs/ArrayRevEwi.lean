import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayRevEwi
import SpinelSem.EwiStopsLemmas

/-!
# tests/programs/array_rev_ewi.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayRevEwi.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayRevEwi.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayRevEwi.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayRevEwi

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_rev_ewi.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayRevEwi.program =
      { stdout := "6\n28\n0\n0\n17\n38\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 配列の `each` を `reverse_each` で包んだ Enumerator の `each_with_index`（`break` で抜ける）

`rev_ewi_upto(a, m)` は `a.each.reverse_each.each_with_index { |x, i| break if i >= m; t += x * i }`、`rev2_ewi_upto(a, m)` は
`reverse_each` を2段重ねたもの。`arr_each_enumr`・`enumr_reverse_each_enumr` で Enumerator を作り、`each_with_index` の
一般の仕様 `revChainS_each_with_index_stopsW`（`EwiStopsLemmas.lean`）を一番内側が配列の `RevChainS` で使う。`i` 回目（0 から）の
ブロックは `revIter m (a の要素)` の `i` 番目と添字 `i` を受け、`i ≥ m` なら `break` で抜ける。
-/

/-- array_rev_ewi.rb のメソッド表。 -/
def areMs : Methods := [ArrayRevEwi.«rev_ewi_upto», ArrayRevEwi.«rev2_ewi_upto»]

theorem areMs_free : EnumrFree areMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem areMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_with_index&", "Enumerator#reverse_each&", "Enumerator#reverse_each"]) : NoDef areMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `rev_ewi_upto`・`rev2_ewi_upto` のブロックの環境（`t` までの和が `ewiSumTo ws j`）。 -/
abbrev upEnv (ws : List Int) (p : Nat) (m : Int) (j : Nat) : Env :=
  [("t", .int (ewiSumTo ws j)), ("a", Value.ref "Array" p), ("m", Value.int m)]

/-- **`rev_ewi_upto` の仕様**: 番地 `p` の配列が整数の列 `zs` なら、`rev_ewi_upto(a, m)` は、後ろから数えた
`zs.reverse` の先頭 `min zs.length m.toNat` 個に添字（0 から）を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem rev_ewi_upto_call (k p : Nat) (zs : List Int) (m : Int) (c : Ctx) (st : St)
    (hp : arrGet st.heap p = some (zs.map .int))
    (hfuel : zs.length < c.fuel) (hmode : c.mode = .cruby ∨ zs.length < 9223372036854775807)
    (hfit : ∀ j, j < zs.length → Fits c.mode (zs.reverse.getD j 0 * j) ∧ Fits c.mode (ewiSumTo zs.reverse (j + 1))) :
    ∃ st', table areMs (k + 8) "rev_ewi_upto" [.ref "Array" p, .int m] c st =
      (.ok (.int (ewiSumTo zs.reverse (min zs.length m.toNat))), st') ∧ st'.out = st.out := by
  let ws := zs.reverse
  let L := zs.length
  let K := m.toNat
  have hwl : ws.length = L := by simp [ws, L]
  have hb : ∃ S2, denote (table areMs (k + 7)) ArrayRevEwi.«rev_ewi_upto».body c
        { st with env := ["a", "m"].zip [Value.ref "Array" p, .int m] } =
        (.ok (.int (ewiSumTo ws (min L K))), S2) ∧ S2.out = st.out := by
    rw [ArrayRevEwi.Code.«rev_ewi_upto_eq»]
    let Et := upEnv ws p m
    simp only [ArrayRevEwi.Code.«rev_ewi_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("a", Value.ref "Array" p), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, ewiSumTo]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have ha : (Et 0).lookup "a" = .ref "Array" p := by simp [Et, Env.lookup, List.lookup]
    simp only [ha]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := areMs) (k := k + 5) (b := p) (c := c) (st := S0) areMs_free
    erw [heach]
    simp only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := areMs) (k := k + 5) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) areMs_free (areMs_nodef _ (by simp))
    erw [hrev]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChainS H2 (.arr p) (zs.map .int) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, arrGet_lt hp, fieldsGet_append_list hfA _, hrA, hmA,
        arrGet_append_list (arrGet_append_list hp _) _⟩
    have hws : revIter 1 (zs.map Value.int) = ws.map Value.int := by simp [revIter, ws, List.map_reverse]
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_each_with_index_stopsW (W := fun _ => False) (k := k) (L := H2.length)
      areMs_free (areMs_nodef _ (by simp)) (areMs_nodef _ (by simp)) hchain (fun _ h => h.elim) (Nat.le_refl _)
      (fun _ _ h => h) (by simpa using hfuel) (by simpa using hmode)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < ws.length := by simpa [hwl] using hil
        have hv : (revIter 1 (zs.map Value.int))[i] = .int ws[i] := by simp only [hws, List.getElem_map]
        rw [hv]
        let Ex : Env := ((Et i).set "x" (.int ws[i])).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int ws[i], .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ws[i] := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (ewiSumTo ws i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に届いた: break で抜ける
          have hiK' : i = K := by omega
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, bindO_error,
            retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, hfs⟩ := hfit i (by omega)
          have hgd : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hiL]
          rw [show zs.reverse = ws from rfl, hgd] at hfm
          simp only [show zs.reverse = ws from rfl, ewiSumTo, hgd] at hfs
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, ewiSumTo, hiL])
    simp only [List.length_map] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は ewiSumTo ws L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      have hm : min L K = L := Nat.min_eq_left hLK
      simp [bindO, Et, Env.lookup, List.lookup, hm, L]
    · -- m.toNat 回目で break: t は ewiSumTo ws K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      have hm : min L K = K := Nat.min_eq_right (Nat.le_of_lt hKL)
      simp [bindO, Et, Env.lookup, List.lookup, hm]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrayRevEwi.«rev_ewi_upto») rfl rfl hb, ho⟩

/-- **`rev2_ewi_upto` の仕様**: 番地 `p` の配列が整数の列 `zs` なら、`rev2_ewi_upto(a, m)` は、`zs` の先頭
`min zs.length m.toNat` 個に添字（0 から）を掛けた和を返す（2回並べ直すので元の順）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem rev2_ewi_upto_call (k p : Nat) (zs : List Int) (m : Int) (c : Ctx) (st : St)
    (hp : arrGet st.heap p = some (zs.map .int))
    (hfuel : zs.length < c.fuel) (hmode : c.mode = .cruby ∨ zs.length < 9223372036854775807)
    (hfit : ∀ j, j < zs.length → Fits c.mode (zs.getD j 0 * j) ∧ Fits c.mode (ewiSumTo zs (j + 1))) :
    ∃ st', table areMs (k + 10) "rev2_ewi_upto" [.ref "Array" p, .int m] c st =
      (.ok (.int (ewiSumTo zs (min zs.length m.toNat))), st') ∧ st'.out = st.out := by
  let ws := zs
  let L := zs.length
  let K := m.toNat
  have hwl : ws.length = L := by simp [ws, L]
  have hb : ∃ S2, denote (table areMs (k + 9)) ArrayRevEwi.«rev2_ewi_upto».body c
        { st with env := ["a", "m"].zip [Value.ref "Array" p, .int m] } =
        (.ok (.int (ewiSumTo ws (min L K))), S2) ∧ S2.out = st.out := by
    rw [ArrayRevEwi.Code.«rev2_ewi_upto_eq»]
    let Et := upEnv ws p m
    simp only [ArrayRevEwi.Code.«rev2_ewi_upto», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("a", Value.ref "Array" p), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, ewiSumTo]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have ha : (Et 0).lookup "a" = .ref "Array" p := by simp [Et, Env.lookup, List.lookup]
    simp only [ha]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := areMs) (k := k + 7) (b := p) (c := c) (st := S0) areMs_free
    erw [heach]
    simp only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := areMs) (k := k + 7) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) areMs_free (areMs_nodef _ (by simp))
    erw [hrev]
    simp only [bindO_ok]
    let d1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    obtain ⟨fs3, hrev2, hf3, hr3, hm3, -⟩ := enumr_reverse_each_enumr (ms := areMs) (k := k + 7) (b := d1) (c := c)
      (st := { S0 with heap := H2 }) areMs_free (areMs_nodef _ (by simp))
    erw [hrev2]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp only [show List.length H2 = d from rfl, hH3]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain1 : RevChainS H2 (.arr p) (zs.map .int) 1 d1 :=
      ⟨fs2, n0, by simp [d1, H1, n0], hf2, hr2, hm2, fsA, arrGet_lt hp, fieldsGet_append_list hfA _, hrA, hmA,
        arrGet_append_list (arrGet_append_list hp _) _⟩
    have hchain : RevChainS H3 (.arr p) (zs.map .int) 2 d :=
      ⟨fs3, d1, by simp [d, d1, H2], hf3, hr3, hm3, hchain1.append _⟩
    have hws : revIter 2 (zs.map Value.int) = ws.map Value.int := by simp [revIter, ws]
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_each_with_index_stopsW (W := fun _ => False) (k := k) (L := H3.length)
      areMs_free (areMs_nodef _ (by simp)) (areMs_nodef _ (by simp)) hchain (fun _ h => h.elim) (Nat.le_refl _)
      (fun _ _ h => h) (by simpa using hfuel) (by simpa using hmode)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < ws.length := by simpa [hwl] using hil
        have hv : (revIter 2 (zs.map Value.int))[i] = .int ws[i] := by simp only [hws, List.getElem_map]
        rw [hv]
        let Ex : Env := ((Et i).set "x" (.int ws[i])).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int ws[i], .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ws[i] := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (ewiSumTo ws i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に届いた: break で抜ける
          have hiK' : i = K := by omega
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, bindO_error,
            retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, hfs⟩ := hfit i (by omega)
          have hgd : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hiL]
          rw [show zs = ws from rfl, hgd] at hfm
          simp only [show zs = ws from rfl, ewiSumTo, hgd] at hfs
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, ewiSumTo, hiL])
    simp only [List.length_map] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は ewiSumTo ws L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      have hm : min L K = L := Nat.min_eq_left hLK
      simp [bindO, Et, Env.lookup, List.lookup, hm, L]
    · -- m.toNat 回目で break: t は ewiSumTo ws K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      have hm : min L K = K := Nat.min_eq_right (Nat.le_of_lt hKL)
      simp [bindO, Et, Env.lookup, List.lookup, hm]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrayRevEwi.«rev2_ewi_upto») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrayRevEwi
