import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrHashSliceConsAnyBreak
import SpinelSem.Specs.ArrHashSliceConsFindBreak
import SpinelSem.Specs.EnumrAllNoneBreak
import SpinelSem.PairReadLemmas

/-!
# tests/programs/arr_hash_slice_cons_any_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrHashSliceConsAnyBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrHashSliceConsAnyBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrHashSliceConsAnyBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrHashSliceConsAnyBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_hash_slice_cons_any_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrHashSliceConsAnyBreak.program =
      { stdout := "true\n5\n9\nfalse\nfalse\ntrue\n4\nfalse\nfalse\n[[3, 7], [4, 2]]\n{1 => 5, 2 => 1, 3 => 7, 4 => 2, 5 => 9, 6 => 0}\nnil\n[[2, 9]]\nnil\ntrue\n{1 => 5, 2 => 7, 3 => 2, 7 => 0}\nfalse\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal breakPredVal_brk breakPredVal_hit breakPredVal_none)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero assocConsR_upd negEqStop negGtStop)

/-- arr_hash_slice_cons_any_break.rb のメソッド表。 -/
def ahaMs : Methods := [ArrHashSliceConsAnyBreak.«arr_cons_any_eq», ArrHashSliceConsAnyBreak.«arr_slice_any_eq»,
  ArrHashSliceConsAnyBreak.«hash_slice_find_break_add», ArrHashSliceConsAnyBreak.«hash_cons_any_break_add»]

theorem ahaMs_free : EnumrFree ahaMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ahaMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Enumerator#find&", "Array#each_slice", "Array#each_cons", "Array#each_slice&",
      "Array#each_cons&", "Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&",
      "Enumerator#%each_pack&"]) :
    NoDef ahaMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

/-- 先頭の値（`j` 番目は `g j`）が `t` より大きいか `u` と等しいところで止まる。 -/
def gtEqStop (g : Nat → Int) (t u : Int) (j : Nat) : Bool := decide (g j > t) || decide (g j = u)

/-!
### 配列の `each_cons(n)` の Enumerator の `any?` を利用者の `break` で抜ける

`arr_cons_any_eq(a, n, t, u)` は `a.each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }`。配列の `each_cons(n)` の
Enumerator の `%each_pack`（`arr_cons_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。
-/

/-- **`arr_cons_any_eq` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_any_eq(ys, n, t, u)`（`0 < n < 2^62`）は、
長さ `n` の窓を先頭から見て、先頭が `t` より大きい窓にも `u` と等しい窓にも出会わなければ false を、先に先頭が `t` より大きい窓に
出会えばその先頭を（`break w[0]`）、先に先頭が `u` と等しい窓に出会えば true を返す（`breakPredVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_cons_any_eq_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table ahaMs (kk + 8) "arr_cons_any_eq" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (vf j > t)) (fun j => decide (vf j = u)) false (fun j => .int (vf j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hb : ∃ S2, denote (table ahaMs (kk + 7)) ArrHashSliceConsAnyBreak.«arr_cons_any_eq».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (vf j > t)) (fun j => decide (vf j = u)) false (fun j => .int (vf j))), S2) ∧ S2.out = st.out := by
    rw [ArrHashSliceConsAnyBreak.Code.«arr_cons_any_eq_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrHashSliceConsAnyBreak.Code.«arr_cons_any_eq», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := ahaMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahaMs_free (ahaMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, gtEqStop vf t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, gtEqStop vf t u j = false) ∧ ¬ vf i > t ∧ vf i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (vf i)) ∧ (∀ j < i, gtEqStop vf t u j = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_enumr_chunkStopsE (W := fun _ => False) (k := kk + 2) (b := n0) (p := pa) (c := c) (h := H1)
        (ahaMs_nodef _ (by simp)) (ahaMs_nodef _ (by simp)) id id (fun _ _ h => h) hf1 hr1 hm1 ha1
        (arrGet_append_list ha _) hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ahaMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf i > t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hls, bindO_ok,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ vf j = u := fun hc => by simp [hc] at ht
              simp [gtEqStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hiS hpre (by simpa using hgt) (by simp; omega)]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hiS hpre (by simpa using hgt)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAnyBreak.«arr_cons_any_eq») rfl rfl hb, ho⟩

/-!
### 配列の `each_slice(n)` の Enumerator の `any?` を利用者の `break` で抜ける

`arr_slice_any_eq(a, n, t, u)` は `a.each_slice(n).any? { |s| break s[0] if s[0] > t; s[0] == u }`。配列の `each_slice(n)` の
Enumerator の `%each_pack`（`arr_slice_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- **`arr_slice_any_eq` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_any_eq(ys, n, t, u)`（`0 < n < 2^62`）は、
`n` 個ずつの区切りを先頭から見て、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わなければ false を、先に先頭が `t` より
大きい区切りに出会えばその先頭を（`break s[0]`）、先に先頭が `u` と等しい区切りに出会えば true を返す（`breakPredVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_slice_any_eq_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table ahaMs (kk + 8) "arr_slice_any_eq" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (sliceLen ys.length n.toNat) (fun j => decide (vf (j * n.toNat) > t)) (fun j => decide (vf (j * n.toNat) = u)) false (fun j => .int (vf (j * n.toNat)))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table ahaMs (kk + 7)) ArrHashSliceConsAnyBreak.«arr_slice_any_eq».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (g j > t)) (fun j => decide (g j = u)) false (fun j => .int (g j))), S2) ∧ S2.out = st.out := by
    rw [ArrHashSliceConsAnyBreak.Code.«arr_slice_any_eq_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrHashSliceConsAnyBreak.Code.«arr_slice_any_eq», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hla, hln, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := ahaMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahaMs_free (ahaMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, gtEqStop g t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, gtEqStop g t u j = false) ∧ ¬ g i > t ∧ g i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (g i)) ∧ (∀ j < i, gtEqStop g t u j = false) ∧ g i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_enumr_chunkStopsE (W := fun _ => False) (k := kk + 4) (b := n0) (p := pa) (c := c) (h := H1)
        (ahaMs_nodef _ (by simp)) id id hf1 hr1 hm1 ha1 (arrGet_append_list ha _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ahaMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hiL : i * K < ys.length := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_zero (ys := ys) hK hiL
        have hval := hv (i * K) hiL
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, hval, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : g i > t
        · right; left
          simp -implicitDefEqProofs only [g] at hgt
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hls, bindO_ok,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp -implicitDefEqProofs only [g] at hgt
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, hval, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_⟩
            show vf (i * K) = u
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : vf (j * K) ≠ u := fun hc => by simp [hc] at ht
              simp [gtEqStop, g]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_none hJn]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hiS hpre (by simpa using hgt) (by simp; omega)]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hiS hpre (by simpa using hgt)]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAnyBreak.«arr_slice_any_eq») rfl rfl hb, ho⟩

/-!
### Hash の `each_slice(n)` の Enumerator の `find` を利用者の `break` で抜けたあとに新しいキーを足す

`hash_slice_find_break_add(h, n, k)` は `r = h.each_slice(n).find { |s| break nil if s[0][1] < 0; s[0][1] > k }` のあと `h[k] = 0` を
実行して `r` を返す。Hash の `each_slice(n)` の Enumerator の `%each_pack`（`hash_slice_enumr_chunkStopsETX`、`B` を真にする）を
`enumr_find_TXB` に重ねる（`each_cons` の版は `hash_cons_find_break_add_call`）。`i` 番目の区切りの最初の組は `es` の `i * n` 番目。
-/

/-- 書き換えてよい番地がどれも `L0` より前なら、`assocSliceR` の区切りは書き換えのあとも同じ（`assocConsR_upd` の `each_slice` 版）。 -/
theorem assocSliceR_upd {W : Nat → Prop} {es : List (Value × Value)} {n L0 j : Nat} {H H' : Heap} {v : Value}
    (hu : HeapUpd W H H') (hW : ∀ q, L0 ≤ q → ¬ W q) (hr : assocSliceR es n L0 j H v) : assocSliceR es n L0 j H' v := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  refine ⟨q, ps, hv, hq, hu.arrGet (hW _ hq) hg, hl, fun t ht => ?_⟩
  obtain ⟨p, kv, he, hv', hp', hg'⟩ := hp t ht
  exact ⟨p, kv, he, hv', hp', hu.arrGet (hW _ hp') hg'⟩

/-- **`hash_slice_find_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない
（数が 0）とき、`hash_slice_find_break_add(h, n, t)`（`0 < n < 2^62`）は、`n` 組ずつの区切りを先頭から見て、最初の組の値が負の区切りにも
`t` より大きい区切りにも出会わないか、先に最初の組の値が負の区切りに出会えば（`break nil`）nil を返す。先に最初の組の値が `t` より
大きい `i` 番目の区切りに出会えば、その区切り（`es` の `i * n` 番目からの組の配列を並べた配列。番地は呼び出しの前のヒープより後ろ）を
返す。どの場合も Hash は `t` に 0 を足したもの（`hashInsert`）になり、`break` で抜けても RuntimeError にならない。出力は変えない。
前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_slice_find_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table ahaMs (kk + 8) "hash_slice_find_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      ((r = .nil ∧ ((∀ j < sliceLen es.length n.toNat, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∨
          ∃ i < sliceLen es.length n.toNat, (∀ j < i, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∧
            vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen es.length n.toNat, (∀ j < i, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) > t ∧ assocSliceR es n.toNat (st.heap.length + 1) i st'.heap r) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  let L0 := st.heap.length + 1
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hWa : ∀ q, L0 ≤ q → ¬ q = pa := fun q hq h => by omega
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, negGtStop g t j = false) ∨ ∃ i < S, (∀ j < i, negGtStop g t j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, negGtStop g t j = false) ∧ ¬ g i < 0 ∧ g i > t ∧ assocSliceR es K L0 i H r
  have hb : ∃ r S2, denote (table ahaMs (kk + 7)) ArrHashSliceConsAnyBreak.«hash_slice_find_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok r, S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧ Spec r S2.heap := by
    rw [ArrHashSliceConsAnyBreak.Code.«hash_slice_find_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp -implicitDefEqProofs only [ArrHashSliceConsAnyBreak.Code.«hash_slice_find_break_add», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp -implicitDefEqProofs only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    simp -implicitDefEqProofs only [hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := ahaMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahaMs_free (ahaMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negGtStop g t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negGtStop g t j = false) ∧ ¬ g i < 0 ∧ g i > t ∧ assocSliceR es K L0 i s.heap v
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, negGtStop g t j = false) ∧ g i < 0
    have hpack := hash_slice_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (ahaMs_nodef _ (by simp)) (ahaMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (ahaMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hr⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, assocSliceR_upd hu hWa hr⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hR0 := hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (by omega)
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : g i < 0
        · right; left
          simp -implicitDefEqProofs only [g] at hneg
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [g] at hneg
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok, hlk']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_, (show H1.length = L0 by simp [H1, L0]) ▸ hR0⟩
            show vf (i * K) > t
            by_cases hg : vf (i * K) > t
            · exact hg
            · simp [show ¬ (t < vf (i * K)) from hg] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hg : vf (j * K) > t
              · simp [show t < vf (j * K) from hg] at ht
              · simp [negGtStop, g, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hiS, hpre, hng, hgt, hr⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hiS, hpre, hneg⟩, hB⟩
    · have hg1 := hg0 _ hu
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inl ⟨rfl, .inl hJn⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hg1 := hg0 _ (hu trivial)
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" v) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" v) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" v, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inr ⟨i, hiS, hpre, hng, hgt, assocSliceR_upd (HeapUpd.set (W := (· = pa)) rfl _) hWa hr⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hg1 := hg0 _ (hB trivial)
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrHashSliceConsAnyBreak.«hash_slice_find_break_add») rfl rfl hb, ho, hg, hspec⟩

/-!
### Hash の `each_cons(n)` の Enumerator の `any?` を利用者の `break` で抜けたあとに新しいキーを足す

`hash_cons_any_break_add(h, n, u)` は `r = h.each_cons(n).any? { |w| break false if w[0][1] < 0; w[0][1] == u }` のあと `h[u] = 0` を
実行して `r` を返す。Hash の `each_cons(n)` の Enumerator の `%each_pack`（`hash_cons_enumr_chunkStopsETX`、`B` を真にする）を
`enumr_pred_TXB` に重ねる。
-/

/-- **`hash_cons_any_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない
（数が 0）とき、`hash_cons_any_break_add(h, n, u)`（`0 < n < 2^62`）は、長さ `n` の窓を先頭から見て、最初の組の値が負の窓にも `u` と
等しい窓にも出会わないか、先に最初の組の値が負の窓に出会えば（`break false`）false を、先に最初の組の値が `u` と等しい窓に出会えば
true を返す（`breakPredVal`）。どの場合も Hash は `u` に 0 を足したもの（`hashInsert`）になり、`break` で抜けても RuntimeError にならない。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_cons_any_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n u : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table ahaMs (kk + 8) "hash_cons_any_break_add" [.ref "Hash" pa, .int n, .int u] c st =
      (.ok (breakPredVal (es.length + 1 - n.toNat) (fun j => decide (vf j < 0)) (fun j => decide (vf j = u)) false (fun _ => .bool false)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int u) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hb : ∃ S2, denote (table ahaMs (kk + 7)) ArrHashSliceConsAnyBreak.«hash_cons_any_break_add».body c
        { st with env := ["h", "n", "u"].zip [Value.ref "Hash" pa, .int K, .int u] } = (.ok (breakPredVal S (fun j => decide (vf j < 0)) (fun j => decide (vf j = u)) false (fun _ => .bool false)), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int u) (.int 0), d, 0) := by
    rw [ArrHashSliceConsAnyBreak.Code.«hash_cons_any_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("u", Value.int u)]
    simp -implicitDefEqProofs only [ArrHashSliceConsAnyBreak.Code.«hash_cons_any_break_add», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp -implicitDefEqProofs only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("u", Value.int u)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    simp -implicitDefEqProofs only [hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := ahaMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahaMs_free (ahaMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negEqStop vf u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negEqStop vf u j = false) ∧ ¬ vf i < 0 ∧ vf i = u
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length (.bool false) ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, negEqStop vf u j = false) ∧ vf i < 0
    have hpack := hash_cons_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (ahaMs_nodef _ (by simp)) (ahaMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ahaMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocConsR_at hR (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : vf j ≠ u := fun hc => by simp [hc] at ht
              simp [negEqStop]
              exact ⟨by omega, hne⟩)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hiS, hpre, hng, heq⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hiS, hpre, hneg⟩, hB⟩
    · have hg1 := hg0 _ hu
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" (.bool false)) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool false), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [breakPredVal_none hJn]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hg1 := hg0 _ (hu trivial)
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run, Bool.not_false]
      have l1 : List.lookup "h" (E0.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" (.bool true)) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool true), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [breakPredVal_hit hiS hpre (by simpa using hng) (by simp; omega)]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hg1 := hg0 _ (hB trivial)
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" (.bool false)) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool false), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [breakPredVal_brk hiS hpre (by simpa using hneg)]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAnyBreak.«hash_cons_any_break_add») rfl rfl hb, ho, hg⟩


/-! ### 見つけた区切りを組の列として読む -/

/-- **`hash_slice_find_break_add` が返す区切りの組**: `hash_slice_find_break_add_call` で見つけた `i` 番目の区切りをヒープから組の列に
読み戻すと（`readPairs`）、Hash の組の列 `es` の `i * n` 番目からの（多くて）`n` 個（`(es.drop (i * n)).take n`）になる。回す間に
Hash を書き換えないので、読み戻した組は呼び出しの前の Hash の組そのもの。 -/
theorem hash_slice_find_break_add_pairs (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table ahaMs (kk + 8) "hash_slice_find_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      ((r = .nil ∧ ((∀ j < sliceLen es.length n.toNat, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∨
          ∃ i < sliceLen es.length n.toNat, (∀ j < i, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∧
            vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen es.length n.toNat, (∀ j < i, negGtStop (fun j => vf (j * n.toNat)) t j = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) > t ∧
          readPairs st'.heap r = some ((es.drop (i * n.toNat)).take n.toNat)) := by
  obtain ⟨r, st', hr, ho, hg, hs⟩ := hash_slice_find_break_add_call kk pa es d vf n t c st hh hv hn hn' hfuel
  refine ⟨r, st', hr, ho, hg, ?_⟩
  rcases hs with hs | ⟨i, hi, h1, h2, h3, h4⟩
  · exact .inl hs
  · exact .inr ⟨i, hi, h1, h2, h3, assocSliceR_readPairs h4⟩

end SpinelSem.Specs.ArrHashSliceConsAnyBreak
