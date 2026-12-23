import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiFilterMapRaise
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.SelectExcLemmas
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/ewi_filter_map_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiFilterMapRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiFilterMapRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiFilterMapRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiFilterMapRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_filter_map_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiFilterMapRaise.program =
      { stdout := "[0, 8, 20]\nnil\n[]\n[]\nnil\n[3, 7, 11]\nnil\n[-1, 3, 7]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewi_filter_map_raise.rb のメソッド表。 -/
def efmMs : Methods := [EwiFilterMapRaise.«ewi_big_prod», EwiFilterMapRaise.«range_ewi_even_sum»]

theorem efmMs_free : EnumrFree efmMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem efmMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#filter_map&", "Array#each_with_index", "Range#each_with_index"]) : NoDef efmMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 添字 `j < n` のうち、要素 `xs[j]` が `j` より大きいものについて、積 `xs[j] * j` を集めた列。 -/
def bigProd (xs : List Int) (n : Nat) : List Value :=
  (List.range n).filterMap fun (j : Nat) => if (j : Int) < xs.getD j 0 then some (.int (xs.getD j 0 * j)) else none

theorem bigProd_succ (xs : List Int) (n : Nat) :
    bigProd xs (n + 1) = bigProd xs n ++ (if (n : Int) < xs.getD n 0 then [.int (xs.getD n 0 * n)] else []) := by
  simp only [bigProd, List.range_succ, List.filterMap_append]
  split <;> simp_all

/-- Range `lo..` の添字 `j < n` のうち、要素 `lo + j` が偶数のものについて、和 `lo + j + j` を集めた列。 -/
def evenSum (lo : Int) (n : Nat) : List Value :=
  (List.range n).filterMap fun (j : Nat) => if (lo + j) % 2 = 0 then some (.int (lo + j + j)) else none

theorem evenSum_succ (lo : Int) (n : Nat) :
    evenSum lo (n + 1) = evenSum lo n ++ (if (lo + n) % 2 = 0 then [.int (lo + n + n)] else []) := by
  simp only [evenSum, List.range_succ, List.filterMap_append]
  split <;> simp_all

/-!
### 添字が上限に達したら例外で抜ける `each_with_index` の Enumerator の `filter_map`

`ewi_big_prod(xs, m)` は `r = xs.each_with_index.filter_map { |x, i| raise IndexError if i >= m; x * i if x > i }` を
`rescue IndexError` で囲み、`r` を返す。`filter_map` の `%each_pack` は `i` 回目に新しい組の配列 `[xs[i], i]` を渡し
（`arr_ewi_pack_stopsE`）、ブロックはそれを `x` と `i` に分けて受ける。`i < m` ならブロックの値は `x > i` のとき積 `x * i`
（truthy）、そうでなければ nil で、`i ≥ m` なら IndexError で抜けて `filter_map` も同じ例外で止まる（`enumr_filter_map_stopsE`）。
不変条件は「集めた値は `bigProd xs i`、`i ≤ m.toNat`」。
-/

/-- **`ewi_big_prod` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`L ≤ m.toNat` なら `ewi_big_prod(xs, m)` は、
添字より大きい要素について要素と添字の積を集めた新しい配列 `bigProd xs L` を返し、`m.toNat < L` なら nil を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、積が整数のモードに収まること。 -/
theorem ewi_big_prod_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j < xs.length → Fits c.mode (xs.getD j 0 * j)) :
    ∃ r st', table efmMs (k + 8) "ewi_big_prod" [.ref "Array" pa, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (xs.length ≤ m.toNat → ∃ p, r = .ref "Array" p ∧ arrGet st'.heap p = some (bigProd xs xs.length)) ∧
      (m.toNat < xs.length → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table efmMs (k + 7)
  have hb : ∃ r S2, denote T EwiFilterMapRaise.«ewi_big_prod».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p, r = .ref "Array" p ∧ arrGet S2.heap p = some (bigProd xs L)) ∧ (K < L → r = .nil) := by
    rw [EwiFilterMapRaise.Code.«ewi_big_prod_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Env := [("r", Value.nil), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [EwiFilterMapRaise.Code.«ewi_big_prod», RubyM.bind_run, bindO_ok, assign_run]
    have hEt0 : E0.set "r" .nil = Et := by simp [Et, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et }
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := efmMs) (k := k + 5) (b := pa)
      (c := c) (st := S0) efmMs_free (efmMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hxs : Et.lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "filter_map") = "Enumerator#filter_map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et :: st.frames ∧
      vs = bigProd xs i
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et :: st.frames
    have hpl := arrGet_lt ha
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table efmMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (xs.map Value.int).length
        (ewiR (xs.map Value.int) (H1.length + 1)) :=
      arr_ewi_pack_stopsE (k := k + 4) efmMs_free (by rw [hH1]; simp) (by rw [hH1]; simp only [false_or]; omega)
        (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa [hL] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_filter_map_stopsE_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (efmMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp) { env := Et, out := st.out, heap := H1, frames := Et :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s t h => h) (fun i vs s o h => h) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, hvs⟩ _ _ hR
        obtain ⟨p, rfl, -, _hi, hp⟩ := hR
        have hiL : i < L := by rw [← hL]; simpa using hil
        have hyi : (xs.map Value.int)[i] = .int (xs.getD i 0) := by
          have hi' : i < xs.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [hyi] at hp
        let Ex : Env := (Et.set "x" (.int (xs.getD i 0))).set "i" (.int i)
        have hbind : bindParams Et ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD i 0) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars Et ["x", "i"] Ex = Et := by simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
          rw [hres]
        · left
          have hiK' : i + 1 ≤ K := by omega
          rw [ite_eq_right (by simpa using hge)]
          simp only [RubyM.bind_run, bindO_ok, RubyM.pure_run, var_run, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
          simp only [liftE, bindO_ok]
          by_cases hgt : xs.getD i 0 > (i : Int)
          · rw [ite_eq_left (by simpa using hgt)]
            simp only [RubyM.bind_run, var_run, hlx, hli, bindO_ok]
            rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul (hfit i hiL)]
            simp only [liftE, retToO, handleO, excO]
            refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
            · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
              rw [hres]
            · rw [hvs, bigProd_succ]; simp [List.getD_eq_getElem?_getD] at hgt ⊢; simp [hgt]
          · rw [ite_eq_right (by simpa using hgt)]
            simp only [RubyM.pure_run, retToO, handleO, excO]
            refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
            · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
              rw [hres]
            · rw [hvs, bigProd_succ]; simp [List.getD_eq_getElem?_getD] at hgt ⊢; omega)
    have hlen : (xs.map Value.int).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- 配列を回し切った: r は集めた値の配列
      have hcb := callBlockO_ok (st := ⟨Et, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, by rw [← hvs]; exact hget⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiFilterMapRaise.«ewi_big_prod») rfl rfl hb, ho, h1, h2⟩

theorem fits_fmod_two (mode : IntMode) (a : Int) : Fits mode (a.fmod 2) := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
  exact fits_of_nonneg (Int.emod_nonneg _ (by decide)) (by have := Int.emod_lt_of_pos a (show (0 : Int) < 2 by decide); omega)

/-- **`range_ewi_even_sum` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`L ≤ m.toNat` なら `range_ewi_even_sum(lo, hi, m)` は、
偶数の要素について要素と添字の和を集めた新しい配列 `evenSum lo L` を返し、`m.toNat < L` なら nil を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、和が整数のモードに収まること。 -/
theorem range_ewi_even_sum_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel)
    (hfit : ∀ j : Nat, j < rangeLen lo hi false → Fits c.mode (lo + j + j)) :
    ∃ r st', table efmMs (k + 8) "range_ewi_even_sum" [.int lo, .int hi, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (rangeLen lo hi false ≤ m.toNat → ∃ p, r = .ref "Array" p ∧
        arrGet st'.heap p = some (evenSum lo (rangeLen lo hi false))) ∧
      (m.toNat < rangeLen lo hi false → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  let T := table efmMs (k + 7)
  have hb : ∃ r S2, denote T EwiFilterMapRaise.«range_ewi_even_sum».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p, r = .ref "Array" p ∧ arrGet S2.heap p = some (evenSum lo L)) ∧ (K < L → r = .nil) := by
    rw [EwiFilterMapRaise.Code.«range_ewi_even_sum_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Env := [("r", Value.nil), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp only [EwiFilterMapRaise.Code.«range_ewi_even_sum», RubyM.bind_run, bindO_ok, assign_run]
    have hEt0 : E0.set "r" .nil = Et := by simp [Et, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et }
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := efmMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := S0) efmMs_free (efmMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hlo : Et.lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : Et.lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "filter_map") = "Enumerator#filter_map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et :: st.frames ∧
      vs = evenSum lo i
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et :: st.frames
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table efmMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (rangeVals lo hi false).length
        (ewiR (rangeVals lo hi false) (H1.length + 1)) :=
      range_ewi_pack_stopsE (k := k + 4) efmMs_free (by rw [hH1]; simp) (hA.obj.append _) (by rw [hL]; exact hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_filter_map_stopsE_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (efmMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp) { env := Et, out := st.out, heap := H1, frames := Et :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s t h => h) (fun i vs s o h => h) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, hvs⟩ _ _ hR
        obtain ⟨p, rfl, -, _hi, hp⟩ := hR
        rw [rangeVals_getElem] at hp
        have hiL : i < L := by rw [← hL]; simpa using hil
        let Ex : Env := (Et.set "x" (.int (lo + i))).set "i" (.int i)
        have hbind : bindParams Et ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hres : restoreVars Et ["x", "i"] Ex = Et := by simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 添字が m に達した: IndexError で抜ける
          right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
          rw [hres]
        · left
          have hiK' : i + 1 ≤ K := by omega
          rw [ite_eq_right (by simpa using hge)]
          simp only [RubyM.bind_run, bindO_ok, RubyM.pure_run, var_run, hlx,
            lit_run (show Fits c.mode 2 from fits_of_nonneg (by decide) (by decide))]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod (by decide) (fits_fmod_two _ _),
            Int.fmod_eq_emod_of_nonneg _ (by decide)]
          simp only [liftE, bindO_ok, lit_run (fits_zero' c.mode)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
          simp only [liftE, bindO_ok]
          by_cases hev : (lo + i) % 2 = 0
          · rw [ite_eq_left (by simpa using hev)]
            simp only [RubyM.bind_run, var_run, hlx, hli, bindO_ok]
            rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (hfit i hiL)]
            simp only [liftE, retToO, handleO, excO]
            refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
            · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
              rw [hres]
            · rw [hvs, evenSum_succ]; simp [hev]
          · rw [ite_eq_right (by simpa using hev)]
            simp only [RubyM.pure_run, retToO, handleO, excO]
            refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
            · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
              rw [hres]
            · rw [hvs, evenSum_succ]; simp [hev])
    have hlen : (rangeVals lo hi false).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- Range を回し切った: r は集めた値の配列
      have hcb := callBlockO_ok (st := ⟨Et, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, by rw [← hvs]; exact hget⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiFilterMapRaise.«range_ewi_even_sum») rfl rfl hb, ho, h1, h2⟩

end SpinelSem.Specs.EwiFilterMapRaise
