import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TimesStops
import SpinelSem.TimesStopsLemmas
import SpinelSem.Specs.WiEachStops
import SpinelSem.EnumrRevDeepLemmas

/-!
# tests/programs/times_stops.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TimesStops.Code.<メソッド名>`）と、
それが評価器と一致すること（`TimesStops.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TimesStops.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TimesStops

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/times_stops.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TimesStops.program =
      { stdout := "40\n8\n0\n0\n20\n10\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- times_stops.rb のメソッド表。 -/
def tsMs : Methods := [TimesStops.«twsum», TimesStops.«rev_wsum»]

theorem tsMs_free : EnumrFree tsMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem tsMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#with_index&", "Enumerator#%each_pack&", "Enumerator#reverse_each&", "Enumerator#with_index",
      "Enumerator#reverse_each", "Integer#times"]) : NoDef tsMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 添字が上限を越えたら例外で抜ける `n.times.with_index(1) { ... }`

`twsum(n, m)` は `n.times.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲む。
`i` 回目（0 から）のブロックは `i` と添字 `1 + i` を受ける（`times_with_index_stopsE`）。`1 + i ≤ m` なら `t` に `i * (1 + i)` を
足し、そうでなければ IndexError で抜ける。`n.times` を回し切るか、`m.toNat` 回目で例外で抜けるので、`t` は
`tsumTo (min n.toNat m.toNat)`。
-/

/-- `Σ_{j < i} j * (1 + j)`。 -/
def tsumTo : Nat → Int
  | 0 => 0
  | i + 1 => tsumTo i + (i : Int) * (1 + i)

/-- **`twsum` の仕様**: `twsum(n, m)` は、`0, 1, …` のうち最初の `min n.toNat m.toNat` 個に添字（1 から）を掛けた和を返す。
出力は変えない。前提は、回数が繰り返しの上限より小さいこと、添字・積・途中の和が整数のモードに収まること。 -/
theorem twsum_call (k : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel)
    (hfit : ∀ j : Nat, j ≤ n.toNat →
      Fits c.mode (1 + j) ∧ Fits c.mode ((j : Int) * (1 + j)) ∧ Fits c.mode (tsumTo j)) :
    ∃ st', table tsMs (k + 6) "twsum" [.int n, .int m] c st =
      (.ok (.int (tsumTo (min n.toNat m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, n.toNat = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit ⊢
  let K := m.toNat
  have hb : ∃ S2, denote (table tsMs (k + 5)) TimesStops.«twsum».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (tsumTo (min L K))), S2) ∧ S2.out = st.out := by
    rw [TimesStops.Code.«twsum_eq»]
    let E0 : Env := [("n", Value.int n), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (tsumTo j)), ("n", Value.int n), ("m", Value.int m)]
    simp only [TimesStops.Code.«twsum», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, tsumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("n", Value.int n), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := tsMs) (k := k + 3) (n := n) (c := c) (st := S0) tsMs_free
      (tsMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    erw [htimes]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [bindO_ok, lit_run h1]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "with_index") = "Enumerator#with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := times_with_index_stopsE (W := fun _ => False) (k := k) (a := n0) (o := 1) (n := n)
      (h := H1) tsMs_free (tsMs_nodef _ (by simp)) (fun h => h) hfA hrA hmA (by simpa [hL] using hfuel)
      (fun j hj => (hfit j (by simpa [hL] using hj)).1)
      Y { env := Et 0, out := st.out, heap := H1, frames := Et 0 :: st.frames } J Q (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        rw [timesVals_getElem]
        have hiL : i < L := by simpa [hL] using hil
        let Ex : Env := ((Et i).set "x" (.int i)).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int i, .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int i := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (tsumTo i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: IndexError で抜ける
          have hiK' : i = K := by omega
          right; right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, tsumTo])
    simp only [timesVals_length, hL] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- n.times を回し切った: t は tsumTo L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で IndexError: t は tsumTo K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := TimesStops.«twsum») rfl rfl hb, ho⟩

/-!
### 添字が上限を越えたら `break` で抜ける `n.times.reverse_each.with_index(1) { ... }`

`rev_wsum(n, m)` は `n.times.reverse_each.with_index(1) { |x, i| break if i > m; t += x * i }`。`reverse_each` で包んだ
`n.times` の `%each_pack` は `break` だけで抜ける形（`revChain_chunkStopsL`）なので、ブロックつきの `with_index` の
`ChunkStopsW` 版 `enumr_with_index_stopsW` を使う。`i` 回目（0 から）のブロックは `n.toNat - 1 - i` と添字 `1 + i` を受ける。
-/

/-- `Σ_{j < i} (L - 1 - j) * (1 + j)`。 -/
def rsumTo (L : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => rsumTo L i + ((L - 1 - i : Nat) : Int) * (1 + i)

theorem revIter_one_times (n : Int) (i : Nat) (hi : i < (revIter 1 (timesVals n)).length) :
    (revIter 1 (timesVals n))[i] = .int ((n.toNat - 1 - i : Nat) : Int) := by
  simp only [revIter, List.getElem_reverse, timesVals_getElem, timesVals_length]

/-- **`rev_wsum` の仕様**: `rev_wsum(n, m)` は、`n.toNat - 1, n.toNat - 2, …` のうち最初の `min n.toNat m.toNat` 個に
添字（1 から）を掛けた和を返す。出力は変えない。前提は、回数が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の
上限より小さいこと）、添字・積・途中の和が整数のモードに収まること。 -/
theorem rev_wsum_call (k : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ n.toNat →
      Fits c.mode (1 + j) ∧ Fits c.mode (((n.toNat - 1 - j : Nat) : Int) * (1 + j)) ∧ Fits c.mode (rsumTo n.toNat j)) :
    ∃ st', table tsMs (k + 6) "rev_wsum" [.int n, .int m] c st =
      (.ok (.int (rsumTo n.toNat (min n.toNat m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, n.toNat = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit hmode ⊢
  let K := m.toNat
  have hb : ∃ S2, denote (table tsMs (k + 5)) TimesStops.«rev_wsum».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (rsumTo L (min L K))), S2) ∧ S2.out = st.out := by
    rw [TimesStops.Code.«rev_wsum_eq»]
    let E0 : Env := [("n", Value.int n), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (rsumTo L j)), ("n", Value.int n), ("m", Value.int m)]
    simp only [TimesStops.Code.«rev_wsum», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, rsumTo]
    simp only [List.zip, List.zipWith]
    simp only [show ([("n", Value.int n), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    let S0 : St := { st with env := Et 0 }
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := tsMs) (k := k + 3) (n := n) (c := c) (st := S0) tsMs_free
      (tsMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [hn]
    erw [htimes]
    simp only [bindO_ok]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := tsMs) (k := k + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) tsMs_free (tsMs_nodef _ (by simp))
    erw [hrev]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [bindO_ok, lit_run h1]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "with_index") = "Enumerator#with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChain H2 n 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA⟩
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    have hb := revChain_chunkStopsL (ms := tsMs) (N := n) (c := c) (h := H2) tsMs_free (tsMs_nodef _ (by simp))
      (by simpa [hL] using hfuel) (by simpa [hL] using hmode) 1 d (fun _ => False) H2.length k hchain
      (fun _ h => h.elim) (Nat.le_refl _) (fun _ _ h => h)
    simp only [hL] at hb
    obtain ⟨r, s', hrun, hcase⟩ := enumr_with_index_stopsW (W := fun _ => False) (k := k) (a := d) (o := 1) (n := L)
      (h := H2) (Pa := fun H => H.length = H2.length) (tsMs_nodef _ (by simp)) hb
      (fun j hj => (hfit j hj).1)
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        rw [revIter_one_times, hL]
        let Ex : Env := ((Et i).set "x" (.int ((L - 1 - i : Nat) : Int))).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["x", "i"]
            (yieldArgs ["x", "i"] [Value.int ((L - 1 - i : Nat) : Int), .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ((L - 1 - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (rsumTo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: break で抜ける
          have hiK' : i = K := by omega
          right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, bindO_error,
            retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, rsumTo])
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は rsumTo L L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- m.toNat 回目で break: t は rsumTo L K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := TimesStops.«rev_wsum») rfl rfl hb, ho⟩

end SpinelSem.Specs.TimesStops
