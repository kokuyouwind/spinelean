import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiMapRaise
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.MapExcLemmas
import SpinelSem.Specs.EwiEachStops

/-!
# tests/programs/ewi_map_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiMapRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiMapRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiMapRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiMapRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_map_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiMapRaise.program =
      { stdout := "[0, 1, 9, 12, 32]\nnil\n[0, 7]\n[]\nnil\n[0, 2, 8, 20, 40]\nnil\n[0, -1, -1, 2, 10, 25]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EwiEachStops (asumTo rsumTo)

/-- ewi_map_raise.rb のメソッド表。 -/
def emrMs : Methods := [EwiMapRaise.«ewi_prefix», EwiMapRaise.«range_ewi_prefix»]

theorem emrMs_free : EnumrFree emrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem emrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Array#each_with_index", "Range#each_with_index"]) : NoDef emrMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 途中の和の列 `[f 1, f 2, ..., f n]`。 -/
def pfx (f : Nat → Int) (n : Nat) : List Value := (List.range n).map fun j => .int (f (j + 1))

theorem pfx_succ (f : Nat → Int) (n : Nat) : pfx f (n + 1) = pfx f n ++ [.int (f (n + 1))] := by
  simp [pfx, List.range_succ]

/-!
### 添字が上限に達したら例外で抜ける `each_with_index` の Enumerator の `map`

`ewi_prefix(xs, m)` は `r = xs.each_with_index.map { |x, i| raise IndexError if i >= m; t += x * i }` を `rescue IndexError` で
囲み、`r` を返す。`map` の `%each_pack` は `i` 回目に新しい組の配列 `[xs[i], i]` を渡し（`arr_ewi_pack_stopsE`）、ブロックは
それを `x` と `i` に分けて受ける。`i < m` ならブロックの値は途中の和 `asumTo xs (i + 1)` で、そうでなければ IndexError で抜けて
`map` も同じ例外で止まる（`enumr_map_stopsE`）。不変条件は「`t` は `asumTo xs i`、集めた値は `pfx (asumTo xs) i`、`i ≤ m.toNat`」。
配列を回し切れば（要素の数 `L ≤ m.toNat`）`r` は途中の和の配列で、そうでなければ `r` は nil のまま。
-/

/-- **`ewi_prefix` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`L ≤ m.toNat` なら `ewi_prefix(xs, m)` は、要素に添字
（0 から）を掛けた途中の和の新しい配列 `[asumTo xs 1, ..., asumTo xs L]` を返し、`m.toNat < L` なら nil を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、積と途中の和が整数のモードに収まること。 -/
theorem ewi_prefix_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (xs.getD j 0 * j) ∧ Fits c.mode (asumTo xs j)) :
    ∃ r st', table emrMs (k + 8) "ewi_prefix" [.ref "Array" pa, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (xs.length ≤ m.toNat → ∃ p, r = .ref "Array" p ∧ arrGet st'.heap p = some (pfx (asumTo xs) xs.length)) ∧
      (m.toNat < xs.length → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table emrMs (k + 7)
  have hb : ∃ r S2, denote T EwiMapRaise.«ewi_prefix».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p, r = .ref "Array" p ∧ arrGet S2.heap p = some (pfx (asumTo xs) L)) ∧ (K < L → r = .nil) := by
    rw [EwiMapRaise.Code.«ewi_prefix_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (asumTo xs j)), ("r", Value.nil), ("xs", Value.ref "Array" pa),
      ("m", Value.int m)]
    simp only [EwiMapRaise.Code.«ewi_prefix», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : (E0.set "r" .nil).set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, asumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := emrMs) (k := k + 5) (b := pa)
      (c := c) (st := S0) emrMs_free (emrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hxs : (Et 0).lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames ∧
      vs = pfx (asumTo xs) i
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    have hpl := arrGet_lt ha
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table emrMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (xs.map Value.int).length
        (ewiR (xs.map Value.int) (H1.length + 1)) :=
      arr_ewi_pack_stopsE (k := k + 4) emrMs_free (by rw [hH1]; simp) (by rw [hH1]; simp only [false_or]; omega)
        (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa [hL] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (emrMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp) { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s t h => h) (fun i vs s o h => h) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, hvs⟩ _ _ hR
        obtain ⟨p, rfl, -, _hi, hp⟩ := hR
        have hiL : i < L := by rw [← hL]; simpa using hil
        have hyi : (xs.map Value.int)[i] = .int (xs.getD i 0) := by
          have hi' : i < xs.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [hyi] at hp
        let Ex : Env := ((Et i).set "x" (.int (xs.getD i 0))).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD i 0) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (asumTo xs i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          have hiK' : i = K := by omega
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
          · show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
            simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, asumTo]
          · rw [hvs, pfx_succ]; simp [asumTo])
    have hlen : (xs.map Value.int).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- 配列を回し切った: r は途中の和の配列
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, by rw [← hvs]; exact hget⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiMapRaise.«ewi_prefix») rfl rfl hb, ho, h1, h2⟩

/-- **`range_ewi_prefix` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`L ≤ m.toNat` なら `range_ewi_prefix(lo, hi, m)` は、
要素に添字（0 から）を掛けた途中の和の新しい配列 `[rsumTo lo 1, ..., rsumTo lo L]` を返し、`m.toNat < L` なら nil を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、積と途中の和が整数のモードに収まること。 -/
theorem range_ewi_prefix_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode ((lo + j) * j) ∧ Fits c.mode (rsumTo lo j)) :
    ∃ r st', table emrMs (k + 8) "range_ewi_prefix" [.int lo, .int hi, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (rangeLen lo hi false ≤ m.toNat → ∃ p, r = .ref "Array" p ∧
        arrGet st'.heap p = some (pfx (rsumTo lo) (rangeLen lo hi false))) ∧
      (m.toNat < rangeLen lo hi false → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table emrMs (k + 7)
  have hb : ∃ r S2, denote T EwiMapRaise.«range_ewi_prefix».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p, r = .ref "Array" p ∧ arrGet S2.heap p = some (pfx (rsumTo lo) L)) ∧ (K < L → r = .nil) := by
    rw [EwiMapRaise.Code.«range_ewi_prefix_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (rsumTo lo j)), ("r", Value.nil), ("lo", Value.int lo), ("hi", Value.int hi),
      ("m", Value.int m)]
    simp only [EwiMapRaise.Code.«range_ewi_prefix», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : (E0.set "r" .nil).set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, rsumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := emrMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := S0) emrMs_free (emrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames ∧
      vs = pfx (rsumTo lo) i
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table emrMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (rangeVals lo hi false).length
        (ewiR (rangeVals lo hi false) (H1.length + 1)) :=
      range_ewi_pack_stopsE (k := k + 4) emrMs_free (by rw [hH1]; simp) (hA.obj.append _) (by rw [hL]; exact hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (emrMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp) { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s t h => h) (fun i vs s o h => h) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, hvs⟩ _ _ hR
        obtain ⟨p, rfl, -, _hi, hp⟩ := hR
        rw [rangeVals_getElem] at hp
        have hiL : i < L := by rw [← hL]; simpa using hil
        let Ex : Env := ((Et i).set "x" (.int (lo + i))).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (rsumTo lo i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          have hiK' : i = K := by omega
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
          · show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
            simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, rsumTo]
          · rw [hvs, pfx_succ]; simp [rsumTo])
    have hlen : (rangeVals lo hi false).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- Range を回し切った: r は途中の和の配列
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, by rw [← hvs]; exact hget⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiMapRaise.«range_ewi_prefix») rfl rfl hb, ho, h1, h2⟩

end SpinelSem.Specs.EwiMapRaise
