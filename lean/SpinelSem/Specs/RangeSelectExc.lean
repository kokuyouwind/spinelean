import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeSelectExc
import SpinelSem.SelectExcLemmas
import SpinelSem.Specs.EnumRangeSelf

/-!
# tests/programs/range_select_exc.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeSelectExc.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeSelectExc.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeSelectExc.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeSelectExc

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_select_exc.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeSelectExc.program =
      { stdout := "4\n9\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumRangeSelf (enumSt_set_ne)

/-- range_select_exc.rb のメソッド表。 -/
def rseMs : Methods := [RangeSelectExc.«range_gap_sum»]

theorem rseMs_free : EnumrFree rseMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rseMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#select&", "Enumerator#%each_pack&", "Range#each"]) : NoDef rseMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Range の Enumerator の `next`（`enum_next_r` の当てはめ）: 位置 `i` が Range の長さより小さければ、`lo + i` を返し、位置を
`i + 1` に進める。ヒープは末尾に足すか Enumerator の番地 `a` を書き換えるだけ。 -/
theorem rs_next {k a i : Nat} {lo hi : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap a (.range lo hi false) (.sym "each") .nil i none) (hil : i < rangeLen lo hi false)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', dispatch (table rseMs (k + 5)) (.ref "Enumerator" a) "next" [] c st = (.ok (.int (lo + i)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap a (.range lo hi false) (.sym "each") .nil (i + 1) none ∧ HeapUpd (· = a) st.heap st'.heap := by
  obtain ⟨hpk, hok⟩ := range_enum_srcR (ms := rseMs) (c := c) rseMs_free hE.obj hfuel
  obtain ⟨v, t, s1, hnext, ⟨hi', hv⟩, he1, ho1, hf1, hE1, hl1, hq1⟩ :=
    enum_next_r (k := k + 2) rseMs_free hE hpk hok (by simpa using hil) (by simpa using hm)
  simp only [rangeVals_getElem] at hv
  subst hv
  refine ⟨s1, ?_, he1, ho1, hf1, hE1, ⟨by rw [hl1]; simp, fun j hj hW => ?_⟩⟩
  · rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
  · rw [hq1 j hW, List.getElem?_append_left hj]

/-- 最後まで回った Range の Enumerator の `next`（`enum_next_end_r` の当てはめ）: StopIteration を起こす。 -/
theorem rs_next_end {k a i : Nat} {lo hi : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap a (.range lo hi false) (.sym "each") .nil i none) (hil : rangeLen lo hi false ≤ i)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ res st', dispatch (table rseMs (k + 5)) (.ref "Enumerator" a) "next" [] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames := by
  obtain ⟨hpk, hok⟩ := range_enum_srcR (ms := rseMs) (c := c) rseMs_free hE.obj hfuel
  obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ :=
    enum_next_end_r (k := k + 2) rseMs_free hE hpk hok (by simpa using hil) (by simpa using hm)
  refine ⟨res, s1, ?_, he1, ho1, hf1⟩
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext

/-!
### `select` のブロックの `next` が起こす StopIteration

`range_gap_sum(lo, hi)` は `e = (lo..hi).each` で先に1つ `next` してから、`e.select { |x| t += e.next - x }` を `rescue StopIteration` で
囲む。`i` 回目のブロックでは `next` の位置は `i + 1` なので、`e.next` は `lo + (i + 1)` を返し、`t` は `i` から `i + 1` になる
（`rs_next`）。最後の回（`i + 1` が Range の長さ）では `e.next` が StopIteration を起こし（`rs_next_end`）、ブロックがその例外で抜けると
`select` も同じ例外で止まる（`enumr_select_stopsE` と `range_enum_stopsE`）。空の Range では最初の `next` が StopIteration を起こす。
-/

/-- **`range_gap_sum` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`range_gap_sum(lo, hi)` は `L - 1`（`L = 0` なら 0）を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_gap_sum_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table rseMs (k + 6) "range_gap_sum" [.int lo, .int hi] c st =
      (.ok (.int ((rangeLen lo hi false - 1 : Nat) : Int)), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  have hfit := fits_of_n hm
  rw [hL] at hfuel hm hfit ⊢
  let T := table rseMs (k + 5)
  have hb : ∃ S2, denote T RangeSelectExc.«range_gap_sum».body c
        { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
        (.ok (.int ((L - 1 : Nat) : Int)), S2) ∧ S2.out = st.out := by
    rw [RangeSelectExc.Code.«range_gap_sum_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    obtain ⟨fs, heach, hE⟩ := range_each_enumr (ms := rseMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := E0 }) rseMs_free (rseMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [RangeSelectExc.Code.«range_gap_sum», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [heach]
    simp only [bindO_ok, assign_run, lit_run (fits_zero' c.mode)]
    let Et : Nat → Env := fun j => [("t", .int (j : Int)), ("e", .ref "Enumerator" n0), ("lo", Value.int lo),
      ("hi", Value.int hi)]
    have hEt0 : (E0.set "e" (Value.ref "Enumerator" n0)).set "t" (Value.int 0) = Et 0 := by
      simp [Et, E0, Env.set]
    simp only [show st.heap.length = n0 from rfl, hEt0]
    have hle : ∀ j, (Et j).lookup "e" = .ref "Enumerator" n0 := by
      intro j; simp [Et, Env.lookup, List.lookup]
    -- 本体（rescue の中）は StopIteration で止まり、そのとき t は L - 1
    have hB : ∃ res sE, (do
        let _ ← dispatch T (← var "e") "next" []
        sendBlock T (← var "e") "select" [] (blockM ["x"] ["x"] (do
          assign "t" (← binop .add (← var "t") (← binop .sub (← dispatch T (← var "e") "next" []) (← var "x")))
        )) : RubyM Value) c { env := Et 0, out := st.out, heap := H1, frames := st.frames } =
          (.error (.exc "StopIteration" "iteration reached an end" res), sE) ∧
        sE.env = Et (L - 1) ∧ sE.out = st.out := by
      simp only [RubyM.bind_run, var_run, hle, bindO_ok]
      let S0 : St := { env := Et 0, out := st.out, heap := H1, frames := st.frames }
      rcases Nat.eq_zero_or_pos L with hn | hn
      · -- 空の Range: 最初の next が StopIteration
        obtain ⟨res, s1, hdn, he1, ho1, -⟩ := rs_next_end (k := k) (st := S0) hE (by omega)
          (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
        rw [hdn]
        exact ⟨res, s1, rfl, by rw [he1, hn], ho1⟩
      · -- 空でない Range: 最初の next は lo、select の最後の回の next が StopIteration
        obtain ⟨s1, hdn, he1, ho1, hf1, hE1, hu1⟩ := rs_next (k := k) (st := S0) hE (by omega)
          (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
        rw [hdn]
        obtain ⟨E1', o1, H1', F1⟩ := s1
        simp only at he1 ho1 hf1 hE1 hu1
        subst he1 ho1 hf1
        simp only [bindO_ok, S0, hle]
        rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
        simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
        generalize hY : yieldBlkO _ _ _ = Y
        have hl1 : n0 < H1'.length := by
          have h1 : H1.length ≤ H1'.length := hu1.1
          have h2 : H1.length = n0 + 1 := by simp [H1, n0]
          omega
        have hR1 : EnumRecv H1' n0 (.range lo hi false) := by
          obtain ⟨fs', hf, h1, h2, -⟩ := hE1; exact ⟨fs', hf, h1, h2⟩
        let J : Nat → List Value → St → Prop := fun i _ s' => i < L ∧ s'.out = st.out ∧
          s'.frames = Et i :: st.frames ∧ EnumSt s'.heap n0 (.range lo hi false) (.sym "each") .nil (i + 1) none
        let Q : Error → St → Prop := fun e s' => (∃ res, e = .exc "StopIteration" "iteration reached an end" res) ∧
          s'.out = st.out ∧ s'.frames = Et (L - 1) :: st.frames
        obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsE (k := k) (a := n0) (h := H1') (W0 := (· = n0))
          (n := (rangeVals lo hi false).length) (R := seqR (rangeVals lo hi false)) (f := "select")
          builtinEnumTarget_enumrSelect (rseMs_nodef _ (by simp [blockName])) (by decide)
          (fun j (hj : j = n0) => by omega) (enumRecv_of_append hR1)
          (range_enum_stopsE (k := k + 2) (.inl rfl) (rseMs_nodef _ (by simp [blockName])) (by rw [hL]; exact hfuel))
          Y { env := Et 0, out := st.out, heap := H1', frames := Et 0 :: st.frames } J Q rfl
          (fun i vs s e h => h)
          (fun i vs s t ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, h3.append t⟩)
          (fun i vs s o ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, enumSt_set_ne h3 (by omega) o⟩)
          ⟨hn, rfl, rfl, hE1⟩
          (by
            intro i hil vs s1 v ⟨hiL, ho, hfr, hE⟩ hu hl hR
            obtain ⟨-, rfl⟩ := hR
            rw [rangeVals_getElem]
            let Ex : Env := (Et i).set "x" (.int (lo + i))
            let S1 : St := { env := Ex, out := s1.out, heap := s1.heap, frames := st.frames }
            have hlx : Ex.lookup "x" = .int (lo + i) := Env.lookup_set_self _ _ _
            have hlt : Ex.lookup "t" = .int (i : Int) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
            have hle' : Ex.lookup "e" = .ref "Enumerator" n0 := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
            have hbind : bindParams (Et i) ["x"] (yieldArgs ["x"] [Value.int (lo + i)] s1.heap) = Ex := by
              simp [yieldArgs_one, bindParams, Ex]
            subst hY
            rw [yieldBlkO_cons hfr]
            simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
            simp only [show ({ s1 with env := Ex, frames := st.frames } : St) = S1 from rfl]
            rcases Nat.lt_or_ge (i + 1) L with hi1 | hi1
            · -- まだ次がある: next は lo + (i + 1)
              left
              obtain ⟨s2, hdn2, he2, ho2, hf2, hE2, hu2⟩ := rs_next (k := k) (st := S1) hE (by omega)
                (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
              replace hdn2 : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = _ := hdn2
              have hsub : lo + ((i + 1 : Nat) : Int) - (lo + i) = ((1 : Nat) : Int) := by omega
              have hadd : (i : Int) + ((1 : Nat) : Int) = ((i + 1 : Nat) : Int) := by omega
              simp only [S1, hlt, hle', hdn2, bindO_ok, he2, hlx]
              rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub (by rw [hsub]; exact hfit 1 (by omega))]
              simp only [liftE, bindO_ok, hsub]
              rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (by rw [hadd]; exact hfit (i + 1) (by omega))]
              simp only [liftE, bindO_ok, assign_run, retToO, handleO, hadd]
              refine ⟨_, _, rfl, rfl, hu2, ?_⟩
              have hrv : restoreVars (Et i) ["x"] (Ex.set "t" (.int ((i + 1 : Nat) : Int))) = Et (i + 1) := by
                simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
              refine ⟨hi1, by simp [S1] at ho2; rw [ho2, ho], by simp [S1] at hf2 he2; simp only [he2, hrv, hf2], hE2⟩
            · -- 最後の回: next が StopIteration
              right
              obtain ⟨res, s2, hdn2, he2, ho2, hf2⟩ := rs_next_end (k := k) (st := S1) hE (by omega)
                (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
              replace hdn2 : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = _ := hdn2
              simp only [S1, hlt, hle', hdn2, bindO_error, excO_error, excFix_exc, retToO, handleO]
              refine ⟨_, _, _, _, rfl, fun E => ⟨⟨res, rfl⟩, ?_, ?_⟩⟩
              · simp [S1] at ho2; simp [ho2, ho]
              · have hrv : restoreVars (Et i) ["x"] Ex = Et (L - 1) := by
                  rw [show L - 1 = i by omega]
                  simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
                simp [S1] at he2 hf2; simp [he2, hf2, hrv])
        rcases hcase with ⟨vs, rfl, -, -, -, -, hJn⟩ | ⟨cl, m, rv, rfl, ⟨res, hres⟩, ho, hfr⟩
        · exact absurd hJn.1 (by simp [hL])
        · cases hres
          have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H1', st.frames⟩) hrun
          erw [hcb]
          refine ⟨_, _, rfl, ?_, ho⟩
          simp [popFrameSt, hfr]
    obtain ⟨res, sE, hBody, heE, hoE⟩ := hB
    erw [rescueM_caught hBody (stopIter_catches _) (by simp)]
    simp only [pickM]
    refine ⟨sE, ?_, hoE⟩
    change bindO (Except.ok Value.nil, sE) _ = _
    simp only [bindO_ok, heE]
    simp [Et, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeSelectExc.«range_gap_sum») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeSelectExc
