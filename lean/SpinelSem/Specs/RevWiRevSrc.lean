import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RevWiRevSrc
import SpinelSem.RevWiRevEachLemmas
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/rev_wi_rev_src.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RevWiRevSrc.Code.<メソッド名>`）と、
それが評価器と一致すること（`RevWiRevSrc.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RevWiRevSrc.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RevWiRevSrc

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rev_wi_rev_src.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RevWiRevSrc.program =
      { stdout := "38\n31\n0\n0\n11\n4\n22\n35\n0\n0\n-12\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- rev_wi_rev_src.rb のメソッド表。 -/
def rwsMs : Methods := [RevWiRevSrc.«rev_wi_rev_down», RevWiRevSrc.«range_rev_wi_rev»]

theorem rwsMs_free : EnumrFree rwsMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rwsMs_nodef (f : String)
    (hf : f ∈ ["Range#each", "Enumerator#reverse_each", "Enumerator#with_index", "Enumerator#with_index&",
      "Enumerator#reverse_each&"]) : NoDef rwsMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `revIter 1` で逆順にした列の、後ろから `i` 番目は元の列の `i` 番目。 -/
theorem revIter_one_getElem_rev {ys : List Value} {i : Nat} (hi : i < ys.length) :
    (revIter 1 ys)[ys.length - 1 - i]'(by simp; omega) = ys[i] := by
  simp only [revIter, List.getElem_reverse]
  congr 1
  omega

/-!
### 逆順にした配列の `with_index(1)` の Enumerator を `reverse_each` で回し、位置が下限を下回ったら例外で抜ける

`rev_wi_rev_down(xs, m)` は `xs.each.reverse_each.with_index(1).reverse_each { |x, i| raise IndexError if i < m; t += x * i }` を
`rescue IndexError` で囲む。`with_index(1)` は逆順の列に 1 から位置をつけ、外の `reverse_each` がそれを後ろから渡すので、配列の
長さを `L` とすると、`i` 回目（0 から）のブロックは組 `[xs[i], L - i]` を受ける（`revChainS_wi_reverse_each_stopsE`）。
`L - i ≥ m` なら `t` に `xs[i] * (L - i)` を足し、そうでなければ IndexError で抜ける。不変条件は「`t` は `fwsum xs i`、`i ≤ K`」
（`K = (L + 1 - m).toNat` は足す回数の上限）。
-/

/-- 前から、後ろから数えた位置をつけて足した和 `Σ_{j < i} xs[j] * (L - j)`（`L` は `xs` の長さ）。 -/
def fwsum (xs : List Int) : Nat → Int
  | 0 => 0
  | i + 1 => fwsum xs i + xs.getD i 0 * ((xs.length - i : Nat) : Int)

/-- **`rev_wi_rev_down` の仕様**: 番地 `pa` の配列 `xs`（要素の数 `L`）について、`rev_wi_rev_down(xs, m)` は、前から
`min L (L + 1 - m).toNat` 個の要素に後ろから数えた位置（1 から）を掛けた和を返す（位置が `m` 以上の要素の和）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）、位置と積と途中の和が
整数のモードに収まること。 -/
theorem rev_wi_rev_down_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (1 + j) ∧
      Fits c.mode (xs.getD j 0 * ((xs.length - j : Nat) : Int)) ∧ Fits c.mode (fwsum xs j)) :
    ∃ st', table rwsMs (k + 8) "rev_wi_rev_down" [.ref "Array" pa, .int m] c st =
      (.ok (.int (fwsum xs (min xs.length ((xs.length : Int) + 1 - m).toNat))), st') ∧ st'.out = st.out := by
  let L := xs.length
  let K := ((L : Int) + 1 - m).toNat
  let ys : List Value := xs.map .int
  have hyl : ys.length = L := by simp [ys, L]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table rwsMs (k + 7)
  have hb : ∃ S2, denote T RevWiRevSrc.«rev_wi_rev_down».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } =
        (.ok (.int (fwsum xs (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevWiRevSrc.Code.«rev_wi_rev_down_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (fwsum xs j)), ("xs", Value.ref "Array" pa), ("m", Value.int m)]
    simp only [RevWiRevSrc.Code.«rev_wi_rev_down», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, fwsum]
    simp only [List.zip, List.zipWith]
    simp only [show ([("xs", Value.ref "Array" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    have hxs : (Et 0).lookup "xs" = .ref "Array" pa := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := rwsMs) (k := k + 5) (b := pa) (c := c)
      (st := { st with env := Et 0 }) rwsMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := rwsMs) (k := k + 5) (b := n0) (c := c)
      (st := { st with env := Et 0, heap := H1 }) rwsMs_free (rwsMs_nodef _ (by simp))
    erw [hrev]
    simp only [bindO_ok]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := rwsMs) (k := k + 5) (b := d) (off := 1) (c := c)
      (st := { st with env := Et 0, heap := H2 }) rwsMs_free (rwsMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChainS H3 (.arr pa) ys 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], fieldsGet_append_list hf2 _, hr2, hm2, fsA, hpa,
        fieldsGet_append_list (fieldsGet_append_list hfA _) _, hrA, hmA,
        arrGet_append_list (arrGet_append_list (arrGet_append_list ha _) _) _⟩
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_wi_reverse_each_stopsE (W := fun _ => False) (k := k) (a := w) (b := d)
      (L := H3.length) (o := 1) (h := H3) rwsMs_free (rwsMs_nodef _ (by simp)) (rwsMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) hchain (by rw [hyl]; exact hfuel)
      (by rw [hyl]; exact hmode) (fun j hj => (hfit j (by rw [hyl] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi, hi', q, rfl, -, hqg⟩ := hR
        rw [hyl] at hil
        have hj : i < xs.length := hil
        have hyi : (revIter 1 ys)[ys.length - 1 - i]'(by simp; omega) = .int (xs.getD i 0) := by
          rw [revIter_one_getElem_rev (by rw [hyl]; exact hil)]
          simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hyl] at hqg hyi
        simp only [hyi, hix] at hqg
        let Ex : Env := ((Et i).set "x" (.int (xs.getD i 0))).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (xs.getD i 0) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (fwsum xs i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt' : ((L - i : Nat) : Int) < m
        · -- 位置が m を下回った: IndexError で抜ける
          have hiK' : i = K := by simp only [K] at hiK ⊢; omega
          right; right
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by simp only [K, L] at hiK' hil ⊢; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by simp only [K] at hiK ⊢; omega
          obtain ⟨-, hfm, -⟩ := hfit i (by omega)
          obtain ⟨-, -, hfs⟩ := hfit (i + 1) (by omega)
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlx, hli]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiK', ho, ?_⟩
          show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, fwsum, L])
    rw [hyl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hKL, ho, hfr⟩
    · -- 回し切った: t は fwsum xs L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- K 回目で IndexError: t は fwsum xs K
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, Specs.WiEachStops.indexError_catches]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevWiRevSrc.«rev_wi_rev_down») rfl rfl hb, ho⟩

/-!
### 逆順にした Range の `with_index(1)` の Enumerator を `reverse_each` で回し、上限を越えたら `break` で抜ける

`range_rev_wi_rev(lo, up, m)` は `(lo..up).each.reverse_each.with_index(1).reverse_each { |x, i| break if x > m; t += x * i }`。
Range の要素の数を `L` とすると、`i` 回目（0 から）のブロックは組 `[lo + i, L - i]` を受ける（`revChainS_wi_reverse_each_stopsE`）。
`x` が `m` 以下なら `t` に `x * (L - i)` を足し、そうでなければ `break` で抜ける。要素は前から大きくなっていくので、足す回数は
`K = (m - lo + 1).toNat` 回（`L` を超えない）。不変条件は「`t` は `frr lo L i`、`i ≤ K`」。
-/

/-- 前から、後ろから数えた位置をつけて足した和 `Σ_{j < i} (lo + j) * (L - j)`。 -/
def frr (lo : Int) (L : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => frr lo L i + (lo + (i : Int)) * ((L - i : Nat) : Int)

/-- **`range_rev_wi_rev` の仕様**: `range_rev_wi_rev(lo, up, m)` は、Range `lo..up`（要素の数 `L`）の要素のうち `m` 以下のもの
（前から `min L (m - lo + 1).toNat` 個）に、後ろから 1 で数えた位置を掛けた和を返す。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは位置が Integer に収まること）、位置と積と途中の和が整数のモードに収まること。 -/
theorem range_rev_wi_rev_call (k : Nat) (lo up m : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo up false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up false < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (1 + j) ∧
      Fits c.mode ((lo + (j : Int)) * ((rangeLen lo up false - j : Nat) : Int)) ∧
      Fits c.mode (frr lo (rangeLen lo up false) j)) :
    ∃ st', table rwsMs (k + 8) "range_rev_wi_rev" [.int lo, .int up, .int m] c st =
      (.ok (.int (frr lo (rangeLen lo up false) (min (rangeLen lo up false) (m - lo + 1).toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo up false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  let K := (m - lo + 1).toNat
  let T := table rwsMs (k + 7)
  have hb : ∃ S2, denote T RevWiRevSrc.«range_rev_wi_rev».body c
        { st with env := ["lo", "up", "m"].zip [Value.int lo, .int up, .int m] } =
        (.ok (.int (frr lo L (min L K))), S2) ∧ S2.out = st.out := by
    rw [RevWiRevSrc.Code.«range_rev_wi_rev_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)]
    let Et : Nat → Env := fun j => [("t", .int (frr lo L j)), ("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)]
    simp only [RevWiRevSrc.Code.«range_rev_wi_rev», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : E0.set "t" (Value.int 0) = Et 0 := by simp [Et, E0, Env.set, frr]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("m", Value.int m)] : Env) = E0 from rfl, hEt0]
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hup : (Et 0).lookup "up" = .int up := by simp [Et, Env.lookup, List.lookup]
    simp only [hlo, hup]
    rw [rangeM_run, bindO_ok]
    obtain ⟨fs1, heach, hE⟩ := range_each_enumr (ms := rwsMs) (k := k + 5) (lo := lo) (up := up) (x := false) (c := c)
      (st := { st with env := Et 0 }) rwsMs_free (rwsMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := rwsMs) (k := k + 5) (b := n0) (c := c)
      (st := { st with env := Et 0, heap := H1 }) rwsMs_free (rwsMs_nodef _ (by simp))
    erw [hrev]
    simp only [bindO_ok]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := rwsMs) (k := k + 5) (b := d) (off := 1) (c := c)
      (st := { st with env := Et 0, heap := H2 }) rwsMs_free (rwsMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ K ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ K < L ∧
      s.out = st.out ∧ s.frames = Et K :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hE.obj
    have hrl : (rangeVals lo up false).length = L := by simp [hL]
    have hchain : RevChainS H3 (.range lo up false) (rangeVals lo up false) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], fieldsGet_append_list hf2 _, hr2, hm2, fsA,
        fieldsGet_append_list (fieldsGet_append_list hfA _) _, hrA, hmA, rfl⟩
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_wi_reverse_each_stopsE (W := fun _ => False) (k := k) (a := w) (b := d)
      (L := H3.length) (o := 1) (h := H3) rwsMs_free (rwsMs_nodef _ (by simp)) (rwsMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) hchain (by rw [hrl]; exact hfuel)
      (by rw [hrl]; exact hmode) (fun j hj => (hfit j (by rw [hrl] at hj; exact hj)).1)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiK, ho, hfr⟩ _ hR
        obtain ⟨hi, hi', q, rfl, -, hqg⟩ := hR
        rw [hrl] at hil
        have hyi : (revIter 1 (rangeVals lo up false))[(rangeVals lo up false).length - 1 - i]'(by simp; omega) =
            .int (lo + (i : Int)) := by
          rw [revIter_one_getElem_rev (by rw [hrl]; exact hil), rangeVals_getElem]
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hrl] at hqg hyi
        simp only [hyi, hix] at hqg
        let Ex : Env := ((Et i).set "x" (.int (lo + (i : Int)))).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int (lo + (i : Int)) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (frr lo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > m
        · -- 上限を越えた: break で抜ける
          have hiK' : i = K := by simp only [K] at hiK ⊢; omega
          right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by simp only [K] at hiK' ⊢; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["x", "i"] Ex :: st.frames = Et K :: st.frames
          rw [← hiK']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiK' : i + 1 ≤ K := by simp only [K] at hiK ⊢; omega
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
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, frr])
    rw [hrl] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLK, ho, hfr⟩ | ⟨e, rfl, rfl, hKL, ho, hfr⟩
    · -- 回し切った: t は frr lo L L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hLK]
    · -- K 回目で break: t は frr lo L K
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et K, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hKL)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RevWiRevSrc.«range_rev_wi_rev») rfl rfl hb, ho⟩

end SpinelSem.Specs.RevWiRevSrc
