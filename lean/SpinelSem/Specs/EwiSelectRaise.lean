import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiSelectRaise
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.SelectExcLemmas
import SpinelSem.UniqEnumLemmas
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/ewi_select_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiSelectRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiSelectRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiSelectRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiSelectRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_select_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiSelectRaise.program =
      { stdout := "[[3, 0], [4, 2], [5, 4]]\nnil\n[]\n[]\nnil\n[[2, 1], [4, 3], [6, 5]]\nnil\n[[-2, 1], [0, 3], [2, 5]]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewi_select_raise.rb のメソッド表。 -/
def esrMs : Methods := [EwiSelectRaise.«ewi_big_pairs», EwiSelectRaise.«range_ewi_even_pairs»]

theorem esrMs_free : EnumrFree esrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#select&", "Array#each_with_index", "Range#each_with_index"]) : NoDef esrMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 添字 `j < n` のうち、要素 `xs[j]` が `j` より大きいものについて、組 `(xs[j], j)` を集めた列。 -/
def bigPairs (xs : List Int) (n : Nat) : List (Value × Value) :=
  (List.range n).filterMap fun (j : Nat) =>
    if (j : Int) < xs.getD j 0 then some (.int (xs.getD j 0), .int j) else none

theorem bigPairs_succ (xs : List Int) (n : Nat) :
    bigPairs xs (n + 1) = bigPairs xs n ++ (if (n : Int) < xs.getD n 0 then [(.int (xs.getD n 0), .int n)] else []) := by
  simp only [bigPairs, List.range_succ, List.filterMap_append]
  split <;> simp_all

/-- Range `lo..` の添字 `j < n` のうち、要素 `lo + j` が偶数のものについて、組 `(lo + j, j)` を集めた列。 -/
def evenPairs (lo : Int) (n : Nat) : List (Value × Value) :=
  (List.range n).filterMap fun (j : Nat) => if (lo + j) % 2 = 0 then some (.int (lo + j), .int j) else none

theorem evenPairs_succ (lo : Int) (n : Nat) :
    evenPairs lo (n + 1) = evenPairs lo n ++ (if (lo + n) % 2 = 0 then [(.int (lo + n), .int n)] else []) := by
  simp only [evenPairs, List.range_succ, List.filterMap_append]
  split <;> simp_all

/-!
### 添字が上限に達したら例外で抜ける `each_with_index` の Enumerator の `select`

`ewi_big_pairs(xs, m)` は `r = xs.each_with_index.select { |x, i| raise IndexError if i >= m; x > i }` を
`rescue IndexError` で囲み、`r` を返す。`select` の `%each_pack` は `i` 回目に新しい組の配列 `[xs[i], i]` を渡し
（`arr_ewi_pack_stopsE`）、ブロックはそれを `x` と `i` に分けて受ける。`i < m` ならブロックの値は `x > i` で、truthy なら
`select` はその組の配列の番地をそのまま集める。`i ≥ m` なら IndexError で抜けて `select` も同じ例外で止まる（`enumr_select_stopsE`）。
不変条件は「集めた値は番地の列 `ps` で、その中身は順に `bigPairs xs i`（`PairsAt`）、`ps` はどれも組を作り始めた番地より後ろ、
`i ≤ m.toNat`」。後ろにあることから、`select` が結果の配列を書き換えても組の中身は変わらない。
-/

/-- **`ewi_big_pairs` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`L ≤ m.toNat` なら `ewi_big_pairs(xs, m)` は
新しい配列を返し、その中身は組の配列の番地の列 `ps` で、`ps` の中身は順に、添字より大きい要素とその添字の組 `bigPairs xs L`。
`m.toNat < L` なら nil を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_big_pairs_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ r st', table esrMs (k + 8) "ewi_big_pairs" [.ref "Array" pa, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (xs.length ≤ m.toNat → ∃ p ps, r = .ref "Array" p ∧ arrGet st'.heap p = some (ps.map (.ref "Array")) ∧
        PairsAt st'.heap ps (bigPairs xs xs.length)) ∧
      (m.toNat < xs.length → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  let K := m.toNat
  let T := table esrMs (k + 7)
  have hb : ∃ r S2, denote T EwiSelectRaise.«ewi_big_pairs».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p ps, r = .ref "Array" p ∧ arrGet S2.heap p = some (ps.map (.ref "Array")) ∧
          PairsAt S2.heap ps (bigPairs xs L)) ∧ (K < L → r = .nil) := by
    rw [EwiSelectRaise.Code.«ewi_big_pairs_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Env := [("r", Value.nil), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [EwiSelectRaise.Code.«ewi_big_pairs», RubyM.bind_run, bindO_ok, assign_run]
    have hEt0 : E0.set "r" .nil = Et := by simp [Et, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et }
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := esrMs) (k := k + 5) (b := pa)
      (c := c) (st := S0) esrMs_free (esrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hxs : Et.lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et :: st.frames ∧
      ∃ ps : List Nat, vs = ps.map (.ref "Array") ∧ (∀ q ∈ ps, H1.length + 1 ≤ q) ∧ PairsAt s.heap ps (bigPairs xs i)
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et :: st.frames
    have hpl := arrGet_lt ha
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table esrMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (xs.map Value.int).length
        (ewiR (xs.map Value.int) (H1.length + 1)) :=
      arr_ewi_pack_stopsE (k := k + 4) esrMs_free (by rw [hH1]; simp) (by rw [hH1]; simp only [false_or]; omega)
        (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa [hL] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsE (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (f := "select") builtinEnumTarget_enumrSelect (esrMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      Y { env := Et, out := st.out, heap := H1, frames := Et :: st.frames } J Q rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h0, h1, h2, ps, h3, h4, h5⟩ => ⟨h0, h1, h2, ps, h3, h4, h5.mono (fun _ _ hg => arrGet_append_list hg t)⟩)
      (fun i vs s o ⟨h0, h1, h2, ps, h3, h4, h5⟩ => ⟨h0, h1, h2, ps, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by rw [arrGet_set_ne (by have := h4 q hq; omega)]; exact hg) h5⟩)
      ⟨Nat.zero_le _, rfl, rfl, [], rfl, by simp, by simp [bigPairs, PairsAt]⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, ps, hvs, hge0, hpa⟩ _ _ hR
        obtain ⟨p, rfl, hlo, _hi, hp⟩ := hR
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
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
          · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
            rw [hres]
          · by_cases hgt : xs.getD i 0 > (i : Int)
            · refine ⟨ps ++ [p], ?_, ?_, ?_⟩
              · (try simp only [List.getD_eq_getElem?_getD] at hgt); simp [Value.truthy, hgt, hvs]
              · intro q hq
                rcases List.mem_append.1 hq with hq | hq
                · exact hge0 q hq
                · simp at hq; subst hq; exact hlo
              · simp only [bigPairs_succ, show (i : Int) < xs.getD i 0 from hgt, ↓reduceIte]
                exact hpa.snoc hp
            · refine ⟨ps, ?_, hge0, ?_⟩
              · (try simp only [List.getD_eq_getElem?_getD] at hgt); simp [Value.truthy, hgt, hvs]
              · simp only [bigPairs_succ, show ¬((i : Int) < xs.getD i 0) from hgt, ↓reduceIte, List.append_nil]
                exact hpa)
    have hlen : (xs.map Value.int).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, ps, hvs, -, hpa⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- 配列を回し切った: r は集めた組の配列の番地の配列
      have hcb := callBlockO_ok (st := ⟨Et, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, ps, by rw [← hvs]; exact hget, hpa⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiSelectRaise.«ewi_big_pairs») rfl rfl hb, ho, h1, h2⟩

theorem fits_fmod_two (mode : IntMode) (a : Int) : Fits mode (a.fmod 2) := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
  exact fits_of_nonneg (Int.emod_nonneg _ (by decide)) (by have := Int.emod_lt_of_pos a (show (0 : Int) < 2 by decide); omega)

/-- **`range_ewi_even_pairs` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`L ≤ m.toNat` なら `range_ewi_even_pairs(lo, hi, m)` は、
新しい配列を返し、その中身は組の配列の番地の列 `ps` で、`ps` の中身は順に、偶数の要素とその添字の組 `evenPairs lo L`。
`m.toNat < L` なら nil を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewi_even_pairs_call (k : Nat) (lo hi m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ r st', table esrMs (k + 8) "range_ewi_even_pairs" [.int lo, .int hi, .int m] c st = (.ok r, st') ∧ st'.out = st.out ∧
      (rangeLen lo hi false ≤ m.toNat → ∃ p ps, r = .ref "Array" p ∧ arrGet st'.heap p = some (ps.map (.ref "Array")) ∧
        PairsAt st'.heap ps (evenPairs lo (rangeLen lo hi false))) ∧
      (m.toNat < rangeLen lo hi false → r = .nil) := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  let K := m.toNat
  let T := table esrMs (k + 7)
  have hb : ∃ r S2, denote T EwiSelectRaise.«range_ewi_even_pairs».body c
        { st with env := ["lo", "hi", "m"].zip [Value.int lo, .int hi, .int m] } = (.ok r, S2) ∧ S2.out = st.out ∧
        (L ≤ K → ∃ p ps, r = .ref "Array" p ∧ arrGet S2.heap p = some (ps.map (.ref "Array")) ∧
          PairsAt S2.heap ps (evenPairs lo L)) ∧ (K < L → r = .nil) := by
    rw [EwiSelectRaise.Code.«range_ewi_even_pairs_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    let Et : Env := [("r", Value.nil), ("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)]
    simp only [EwiSelectRaise.Code.«range_ewi_even_pairs», RubyM.bind_run, bindO_ok, assign_run]
    have hEt0 : E0.set "r" .nil = Et := by simp [Et, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et }
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := esrMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := S0) esrMs_free (esrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hlo : Et.lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : Et.lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et :: st.frames ∧
      ∃ ps : List Nat, vs = ps.map (.ref "Array") ∧ (∀ q ∈ ps, H1.length + 1 ≤ q) ∧ PairsAt s.heap ps (evenPairs lo i)
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et :: st.frames
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table esrMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) (rangeVals lo hi false).length
        (ewiR (rangeVals lo hi false) (H1.length + 1)) :=
      range_ewi_pack_stopsE (k := k + 4) esrMs_free (by rw [hH1]; simp) (hA.obj.append _) (by rw [hL]; exact hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsE (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (f := "select") builtinEnumTarget_enumrSelect (esrMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      Y { env := Et, out := st.out, heap := H1, frames := Et :: st.frames } J Q rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h0, h1, h2, ps, h3, h4, h5⟩ => ⟨h0, h1, h2, ps, h3, h4, h5.mono (fun _ _ hg => arrGet_append_list hg t)⟩)
      (fun i vs s o ⟨h0, h1, h2, ps, h3, h4, h5⟩ => ⟨h0, h1, h2, ps, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by rw [arrGet_set_ne (by have := h4 q hq; omega)]; exact hg) h5⟩)
      ⟨Nat.zero_le _, rfl, rfl, [], rfl, by simp, by simp [evenPairs, PairsAt]⟩
      (by
        intro i hil vs s v ⟨hiK, ho, hfr, ps, hvs, hge0, hpa⟩ _ _ hR
        obtain ⟨p, rfl, hlo, _hi, hp⟩ := hR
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
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_, ?_⟩
          · show restoreVars Et ["x", "i"] Ex :: st.frames = Et :: st.frames
            rw [hres]
          · by_cases hev : (lo + i) % 2 = 0
            · refine ⟨ps ++ [p], ?_, ?_, ?_⟩
              · (try simp only [List.getD_eq_getElem?_getD] at hev); simp [Value.truthy, hev, hvs]
              · intro q hq
                rcases List.mem_append.1 hq with hq | hq
                · exact hge0 q hq
                · simp at hq; subst hq; exact hlo
              · simp only [evenPairs_succ, show (lo + i) % 2 = 0 from hev, ↓reduceIte]
                exact hpa.snoc hp
            · refine ⟨ps, ?_, hge0, ?_⟩
              · (try simp only [List.getD_eq_getElem?_getD] at hev); simp [Value.truthy, hev, hvs]
              · simp only [evenPairs_succ, show ¬((lo + i) % 2 = 0) from hev, ↓reduceIte, List.append_nil]
                exact hpa)
    have hlen : (rangeVals lo hi false).length = L := by simpa using hL
    rw [hlen] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, hLK, ho, hfr, ps, hvs, -, hpa⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hKL, ho, hfr⟩
    · -- Range を回し切った: r は集めた組の配列の番地の配列
      have hcb := callBlockO_ok (st := ⟨Et, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp [rescueO, bindO, assign_run, Et, Env.set, Env.lookup, List.lookup]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun _ => ⟨_, rfl, ps, by rw [← hvs]; exact hget, hpa⟩, fun h => absurd hLK (by omega)⟩
    · -- m.toNat 回目で IndexError: r は nil のまま
      simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨Et, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Specs.WiEachStops.indexError_catches]
      exact ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => absurd hKL (by omega), fun _ => rfl⟩
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwiSelectRaise.«range_ewi_even_pairs») rfl rfl hb, ho, h1, h2⟩

end SpinelSem.Specs.EwiSelectRaise
