import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrHashSliceConsAllNoneBreak
import SpinelSem.Specs.ArrHashSliceConsAnyBreak

/-!
# tests/programs/arr_hash_slice_cons_all_none_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrHashSliceConsAllNoneBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrHashSliceConsAllNoneBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrHashSliceConsAllNoneBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrHashSliceConsAllNoneBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_hash_slice_cons_all_none_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrHashSliceConsAllNoneBreak.program =
      { stdout := "true\n5\nfalse\ntrue\ntrue\ntrue\n4\nfalse\ntrue\ntrue\n{1 => 0, 2 => 1, 3 => 7, 4 => 2, 5 => 9}\nnil\nfalse\ntrue\ntrue\n{1 => 5, 2 => 7, 3 => 2, 4 => 0}\nnil\nfalse\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal firstStopVal firstStopVal_of_none firstStopVal_of_some)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (arrIndex_window_zero arrIndex_sliceAt_zero negEqStop)
open SpinelSem.Specs.ArrHashSliceConsAnyBreak (gtEqStop assocSliceR_upd)

/-- arr_hash_slice_cons_all_none_break.rb のメソッド表。 -/
def ahnMs : Methods := [ArrHashSliceConsAllNoneBreak.«arr_cons_all_lt», ArrHashSliceConsAllNoneBreak.«arr_slice_none_eq»,
  ArrHashSliceConsAllNoneBreak.«hash_slice_none_break_add», ArrHashSliceConsAllNoneBreak.«hash_cons_all_break_add»]

theorem ahnMs_free : EnumrFree ahnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ahnMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Array#each_slice", "Array#each_cons", "Array#each_slice&",
      "Array#each_cons&", "Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&",
      "Enumerator#%each_pack&"]) :
    NoDef ahnMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

/-- 先頭の値（`j` 番目は `g j`）が `t` より大きいか `u` 以上のところで止まる（`all? { |x| … x[0] < u }` が止まるところ）。 -/
def gtGeStop (g : Nat → Int) (t u : Int) (j : Nat) : Bool := decide (g j > t) || !decide (g j < u)

/-!
### 配列の `each_cons(n)` の Enumerator の `all?` を利用者の `break` で抜ける

`arr_cons_all_lt(a, n, t, u)` は `a.each_cons(n).all? { |w| break w[0] if w[0] > t; w[0] < u }`。配列の `each_cons(n)` の
Enumerator の `%each_pack`（`arr_cons_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。
-/

/-- **`arr_cons_all_lt` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_all_lt(ys, n, t, u)`（`0 < n < 2^62`）は、
長さ `n` の窓を先頭から見て、先頭が `t` より大きい窓にも `u` 以上の窓にも出会わなければ true を、先に先頭が `t` より大きい窓に
出会えばその先頭を（`break w[0]`）、先に先頭が `u` 以上の窓に出会えば false を返す（`breakPredVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_cons_all_lt_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table ahnMs (kk + 8) "arr_cons_all_lt" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (vf j > t)) (fun j => !decide (vf j < u)) true (fun j => .int (vf j))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hb : ∃ S2, denote (table ahnMs (kk + 7)) ArrHashSliceConsAllNoneBreak.«arr_cons_all_lt».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (vf j > t)) (fun j => !decide (vf j < u)) true (fun j => .int (vf j))), S2) ∧ S2.out = st.out := by
    rw [ArrHashSliceConsAllNoneBreak.Code.«arr_cons_all_lt_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrHashSliceConsAllNoneBreak.Code.«arr_cons_all_lt», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := ahnMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahnMs_free (ahnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcn]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, gtGeStop vf t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, gtGeStop vf t u j = false) ∧ ¬ vf i > t ∧ ¬ vf i < u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (vf i)) ∧ (∀ j < i, gtGeStop vf t u j = false) ∧ vf i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_enumr_chunkStopsE (W := fun _ => False) (k := kk + 2) (b := n0) (p := pa) (c := c) (h := H1)
        (ahnMs_nodef _ (by simp)) (ahnMs_nodef _ (by simp)) id id (fun _ _ h => h) hf1 hr1 hm1 ha1
        (arrGet_append_list ha _) hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (ahnMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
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
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hval, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf i > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hls, bindO_ok,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_lt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hgt, ?_⟩
            intro hc; simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hlt' : vf j < u := Decidable.byContradiction fun hc => by simp [hc] at ht
              simp [gtGeStop]
              exact ⟨by omega, hlt'⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiS, hpre, hgt, hge⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal S (fun j => decide (vf j > t)) (fun j => !decide (vf j < u)) true (fun j => .int (vf j)) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal S (fun j => decide (vf j > t)) (fun j => !decide (vf j < u)) true (fun j => .int (vf j)) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [gtGeStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal S (fun j => decide (vf j > t)) (fun j => !decide (vf j < u)) true (fun j => .int (vf j)) = .int (vf i) := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [gtGeStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAllNoneBreak.«arr_cons_all_lt») rfl rfl hb, ho⟩

/-!
### 配列の `each_slice(n)` の Enumerator の `none?` を利用者の `break` で抜ける

`arr_slice_none_eq(a, n, t, u)` は `a.each_slice(n).none? { |s| break s[0] if s[0] > t; s[0] == u }`。配列の `each_slice(n)` の
Enumerator の `%each_pack`（`arr_slice_enumr_chunkStopsE`）を `enumr_pred_TXB` に重ねる。`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- **`arr_slice_none_eq` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_none_eq(ys, n, t, u)`（`0 < n < 2^62`）は、
`n` 個ずつの区切りを先頭から見て、先頭が `t` より大きい区切りにも `u` と等しい区切りにも出会わなければ true を、先に先頭が `t` より
大きい区切りに出会えばその先頭を（`break s[0]`）、先に先頭が `u` と等しい区切りに出会えば false を返す（`breakPredVal`）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_slice_none_eq_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table ahnMs (kk + 8) "arr_slice_none_eq" [.ref "Array" pa, .int n, .int t, .int u] c st =
      (.ok (breakPredVal (sliceLen ys.length n.toNat) (fun j => decide (vf (j * n.toNat) > t)) (fun j => decide (vf (j * n.toNat) = u)) true (fun j => .int (vf (j * n.toNat)))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table ahnMs (kk + 7)) ArrHashSliceConsAllNoneBreak.«arr_slice_none_eq».body c
        { st with env := ["a", "n", "t", "u"].zip [Value.ref "Array" pa, .int K, .int t, .int u] } =
        (.ok (breakPredVal S (fun j => decide (g j > t)) (fun j => decide (g j = u)) true (fun j => .int (g j))), S2) ∧ S2.out = st.out := by
    rw [ArrHashSliceConsAllNoneBreak.Code.«arr_slice_none_eq_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)]
    simp only [ArrHashSliceConsAllNoneBreak.Code.«arr_slice_none_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := ahnMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahnMs_free (ahnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, gtEqStop g t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, gtEqStop g t u j = false) ∧ ¬ g i > t ∧ g i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (g i)) ∧ (∀ j < i, gtEqStop g t u j = false) ∧ g i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_enumr_chunkStopsE (W := fun _ => False) (k := kk + 4) (b := n0) (p := pa) (c := c) (h := H1)
        (ahnMs_nodef _ (by simp)) id id hf1 hr1 hm1 ha1 (arrGet_append_list ha _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (ahnMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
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
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hval, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : g i > t
        · right; left
          simp only [g] at hgt
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hls, bindO_ok,
            lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, breakM_run, retToO, handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hgt⟩⟩
        · left
          simp only [g] at hgt
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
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
    · have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide (g j = u)) true (fun j => .int (g j)) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide (g j = u)) true (fun j => .int (g j)) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [gtEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal S (fun j => decide (g j > t)) (fun j => decide (g j = u)) true (fun j => .int (g j)) = .int (g i) := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [gtEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAllNoneBreak.«arr_slice_none_eq») rfl rfl hb, ho⟩

/-!
### Hash の `each_slice(n)` の Enumerator の `none?` を利用者の `break` で抜けたあとに新しいキーを足す

`hash_slice_none_break_add(h, n, u)` は `r = h.each_slice(n).none? { |s| break nil if s[0][1] < 0; s[0][1] == u }` のあと `h[u] = 0` を
実行して `r` を返す。Hash の `each_slice(n)` の Enumerator の `%each_pack`（`hash_slice_enumr_chunkStopsETX`、`B` を真にする）を
`enumr_pred_TXB` に重ねる。`i` 番目の区切りの最初の組は `es` の `i * n` 番目。
-/

/-- **`hash_slice_none_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない
（数が 0）とき、`hash_slice_none_break_add(h, n, u)`（`0 < n < 2^62`）は、`n` 組ずつの区切りを先頭から見て、最初の組の値が負の区切りにも
`u` と等しい区切りにも出会わなければ true を、先に最初の組の値が負の区切りに出会えば nil を（`break nil`）、先に最初の組の値が `u` と
等しい区切りに出会えば false を返す（`breakPredVal`）。どの場合も Hash は `u` に 0 を足したもの（`hashInsert`）になり、`break` で抜けても
RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_slice_none_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n u : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table ahnMs (kk + 8) "hash_slice_none_break_add" [.ref "Hash" pa, .int n, .int u] c st =
      (.ok (breakPredVal (sliceLen es.length n.toNat) (fun j => decide (vf (j * n.toNat) < 0)) (fun j => decide (vf (j * n.toNat) = u)) true (fun _ => .nil)),
        st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int u) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table ahnMs (kk + 7)) ArrHashSliceConsAllNoneBreak.«hash_slice_none_break_add».body c
        { st with env := ["h", "n", "u"].zip [Value.ref "Hash" pa, .int K, .int u] } =
        (.ok (breakPredVal S (fun j => decide (g j < 0)) (fun j => decide (g j = u)) true (fun _ => .nil)), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int u) (.int 0), d, 0) := by
    rw [ArrHashSliceConsAllNoneBreak.Code.«hash_slice_none_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("u", Value.int u)]
    simp only [ArrHashSliceConsAllNoneBreak.Code.«hash_slice_none_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("u", Value.int u)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    simp only [hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := ahnMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahnMs_free (ahnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negEqStop g u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negEqStop g u j = false) ∧ ¬ g i < 0 ∧ g i = u
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, negEqStop g u j = false) ∧ g i < 0
    have hpack := hash_slice_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (ahnMs_nodef _ (by simp)) (ahnMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (ahnMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (by omega)
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : g i < 0
        · right; left
          simp only [g] at hneg
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp only [g] at hneg
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_⟩
            show vf (i * K) = u
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : vf (j * K) ≠ u := fun hc => by simp [hc] at ht
              simp [negEqStop, g]
              exact ⟨by omega, hne⟩)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hiS, hpre, hng, heq⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hiS, hpre, hneg⟩, hB⟩
    · have hg1 := hg0 _ hu
      have hval : breakPredVal S (fun j => decide (g j < 0)) (fun j => decide (g j = u)) true (fun _ => .nil) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" (.bool true)) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool true), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hg1 := hg0 _ (hu trivial)
      have hval : breakPredVal S (fun j => decide (g j < 0)) (fun j => decide (g j = u)) true (fun _ => .nil) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [negEqStop]; omega)]
        simp [hng]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run, Bool.not_true]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" (.bool false)) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool false), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hg1 := hg0 _ (hB trivial)
      have hval : breakPredVal S (fun j => decide (g j < 0)) (fun j => decide (g j = u)) true (fun _ => .nil) = .nil := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [negEqStop]; omega)]
        simp [hneg]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "u" (E0.set "r" .nil) = some (.int u) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAllNoneBreak.«hash_slice_none_break_add») rfl rfl hb, ho, hg⟩


/-- `j` 番目の窓の最初の組の値 `vf j` が負か `k` 以下のところで止まる（`all? { |w| … w[0][1] > k }` が止まるところ）。 -/
def negLeStop (vf : Nat → Int) (k : Int) (j : Nat) : Bool := decide (vf j < 0) || !decide (vf j > k)

/-!
### Hash の `each_cons(n)` の Enumerator の `all?` を利用者の `break` で抜けたあとに新しいキーを足す

`hash_cons_all_break_add(h, n, k)` は `r = h.each_cons(n).all? { |w| break nil if w[0][1] < 0; w[0][1] > k }` のあと `h[k] = 0` を
実行して `r` を返す。Hash の `each_cons(n)` の Enumerator の `%each_pack`（`hash_cons_enumr_chunkStopsETX`、`B` を真にする）を
`enumr_pred_TXB` に重ねる。
-/

/-- **`hash_cons_all_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない
（数が 0）とき、`hash_cons_all_break_add(h, n, k)`（`0 < n < 2^62`）は、長さ `n` の窓を先頭から見て、最初の組の値が負の窓にも `k` 以下の
窓にも出会わなければ true を、先に最初の組の値が負の窓に出会えば nil を（`break nil`）、先に最初の組の値が `k` 以下の窓に出会えば
false を返す（`breakPredVal`）。どの場合も Hash は `k` に 0 を足したもの（`hashInsert`）になり、`break` で抜けても RuntimeError にならない。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_cons_all_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n k : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table ahnMs (kk + 8) "hash_cons_all_break_add" [.ref "Hash" pa, .int n, .int k] c st =
      (.ok (breakPredVal (es.length + 1 - n.toNat) (fun j => decide (vf j < 0)) (fun j => !decide (vf j > k)) true (fun _ => .nil)),
        st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int k) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hb : ∃ S2, denote (table ahnMs (kk + 7)) ArrHashSliceConsAllNoneBreak.«hash_cons_all_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int k] } =
        (.ok (breakPredVal S (fun j => decide (vf j < 0)) (fun j => !decide (vf j > k)) true (fun _ => .nil)), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int k) (.int 0), d, 0) := by
    rw [ArrHashSliceConsAllNoneBreak.Code.«hash_cons_all_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int k)]
    simp only [ArrHashSliceConsAllNoneBreak.Code.«hash_cons_all_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int k)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    simp only [hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := ahnMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahnMs_free (ahnMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negLeStop vf k j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negLeStop vf k j = false) ∧ ¬ vf i < 0 ∧ ¬ vf i > k
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, negLeStop vf k j = false) ∧ vf i < 0
    have hpack := hash_cons_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (ahnMs_nodef _ (by simp)) (ahnMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (ahnMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocConsR_at hR (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk : Ex.lookup "k" = .int k := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [bindO_ok, hlk]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_⟩
            intro hc; simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hgt : vf j > k := Decidable.byContradiction fun hc => by simp [hc] at ht
              simp [negLeStop]
              exact ⟨by omega, hgt⟩)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hiS, hpre, hng, heq⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hiS, hpre, hneg⟩, hB⟩
    · have hg1 := hg0 _ hu
      have hval : breakPredVal S (fun j => decide (vf j < 0)) (fun j => !decide (vf j > k)) true (fun _ => .nil) = .bool true := firstStopVal_of_none hJn
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool true)) = some (.int k) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool true), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hg1 := hg0 _ (hu trivial)
      have hval : breakPredVal S (fun j => decide (vf j < 0)) (fun j => !decide (vf j > k)) true (fun _ => .nil) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [negLeStop]; omega)]
        simp [hng]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run, Bool.not_true]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool false)) = some (.int k) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" (.bool false), out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hg1 := hg0 _ (hB trivial)
      have hval : breakPredVal S (fun j => decide (vf j < 0)) (fun j => !decide (vf j > k)) true (fun _ => .nil) = .nil := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiS hpre (by simp [negLeStop]; omega)]
        simp [hneg]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int k) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1
        (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := ArrHashSliceConsAllNoneBreak.«hash_cons_all_break_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.ArrHashSliceConsAllNoneBreak
