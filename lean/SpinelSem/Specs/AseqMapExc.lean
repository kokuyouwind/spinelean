import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AseqMapExc
import SpinelSem.MapExcLemmas
import SpinelSem.Specs.EnumRangeSelf

/-!
# tests/programs/aseq_map_exc.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AseqMapExc.Code.<メソッド名>`）と、
それが評価器と一致すること（`AseqMapExc.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AseqMapExc.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AseqMapExc

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/aseq_map_exc.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AseqMapExc.program =
      { stdout := "9\n-12\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumRangeSelf (enumSt_set_ne)

/-- aseq_map_exc.rb のメソッド表。 -/
def amMs : Methods := [AseqMapExc.«aseq_gap_sum»]

theorem amMs_free : EnumrFree amMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem amMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Integer#step", "Array#%aseq_y&"]) : NoDef amMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- ArithmeticSequence の `next`（`enumr_aseq_next` の当てはめ）: 位置 `i` が列の長さより小さければ `a + i * s` を返し、位置を
`i + 1` に進める。ヒープは末尾に足すか Enumerator の番地 `e` を書き換えるだけ。 -/
theorem am_next {k e w i : Nat} {a b s : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap e (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [.int a, .int a, .int b, .int s, .bool false]) (hs : s ≠ 0)
    (hil : i < (stepVals a b false s).length) (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807) :
    ∃ st', dispatch (table amMs (k + 5)) (.ref "Enumerator" e) "next" [] c st = (.ok (.int (a + i * s)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap e (.ref "Array" w) (.sym aseqName) .nil (i + 1) none ∧ HeapUpd (· = e) st.heap st'.heap := by
  obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ :=
    enumr_aseq_next (k := k) amMs_free (amMs_nodef _ (by simp)) hE hw (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
  refine ⟨s1, ?_, he1, ho1, hf1, hE1, ⟨by rw [hl1]; simp, fun j hj hW => ?_⟩⟩
  · rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
  · rw [hq1 j hW, List.getElem?_append_left hj]

/-- 最後まで回った ArithmeticSequence の `next`（`enumr_aseq_next_end` の当てはめ）: StopIteration を起こす。ヒープは末尾に足すか
Enumerator の番地 `e` を書き換えるだけ。 -/
theorem am_next_end {k e w i : Nat} {a b s : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap e (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [.int a, .int a, .int b, .int s, .bool false]) (hs : s ≠ 0)
    (hil : (stepVals a b false s).length ≤ i) (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807) :
    ∃ res st', dispatch (table amMs (k + 5)) (.ref "Enumerator" e) "next" [] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames := by
  obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ :=
    enumr_aseq_next_end (k := k) amMs_free (amMs_nodef _ (by simp)) hE hw (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
  refine ⟨res, s1, ?_, he1, ho1, hf1⟩
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext

/-!
### `map` のブロックの `next` が起こす StopIteration

`aseq_gap_sum(a, b, s)` は `e = a.step(b, s)` で先に1つ `next` してから、`e.map { |x| t += e.next - x }` を `rescue StopIteration` で
囲む。`i` 回目のブロックでは `next` の位置は `i + 1` なので、`e.next` は `a + (i + 1) * s` を返し、`t` は `i * s` から `(i + 1) * s` に
なる（`am_next`）。最後の回（`i + 1` が列の長さ）では `e.next` が StopIteration を起こし（`am_next_end`）、ブロックがその例外で抜けると
`map` も同じ例外で止まる（`enumr_map_stopsE` と `aseq_enum_chunkStopsE`）。例外で抜けたときの状態の前提には、呼び出し元の変数の積み
`frames` の先頭（メソッドのローカル変数）で `t` が `(L - 1) * s` になっていることを入れる。`rescue` のあとはその変数を読む。
空の列では最初の `next` が StopIteration を起こす。
-/

/-- **`aseq_gap_sum` の仕様**: 列 `a.step(b, s)` の長さを `L` とすると、`aseq_gap_sum(a, b, s)` は `(L - 1) * s`（`L = 0` なら 0）を
返す（隣どうしの差はどれも `s`）。出力は変えない。前提は、幅が 0 でないこと、`j ≤ L` の `j * s` が整数のモードに収まること、列の長さが
繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem aseq_gap_sum_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ (stepVals a b false s).length → Fits c.mode (j * s)) :
    ∃ st', table amMs (k + 6) "aseq_gap_sum" [.int a, .int b, .int s] c st =
      (.ok (.int (((stepVals a b false s).length - 1 : Nat) * s)), st') ∧ st'.out = st.out := by
  obtain ⟨L, hL⟩ : ∃ L, (stepVals a b false s).length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hm hfit ⊢
  let T := table amMs (k + 5)
  have hb : ∃ S2, denote T AseqMapExc.«aseq_gap_sum».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.int (((L - 1 : Nat) : Int) * s)), S2) ∧ S2.out = st.out := by
    rw [AseqMapExc.Code.«aseq_gap_sum_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := int_step_aseq (ms := amMs) (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := E0 }) amMs_free (amMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]
    simp only [AseqMapExc.Code.«aseq_gap_sum», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl,
      show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    erw [hstep]
    simp only [bindO_ok, assign_run, lit_run (fits_zero' c.mode)]
    let Et : Nat → Env := fun j => [("t", .int (j * s)), ("e", .ref "Enumerator" (n0 + 1)), ("a", Value.int a),
      ("b", Value.int b), ("s", Value.int s)]
    have hEt0 : (E0.set "e" (Value.ref "Enumerator" (n0 + 1))).set "t" (Value.int 0) = Et 0 := by
      simp [Et, E0, Env.set]
    simp only [show st.heap.length = n0 from rfl, hEt0]
    have hw : arrGet H1 n0 = some [.int a, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    have hle : ∀ j, (Et j).lookup "e" = .ref "Enumerator" (n0 + 1) := by
      intro j; simp [Et, Env.lookup, List.lookup]
    -- 本体（rescue の中）は StopIteration で止まり、そのとき t は (L - 1) * s
    have hB : ∃ res sE, (do
        let _ ← dispatch T (← var "e") "next" []
        sendBlock T (← var "e") "map" [] (blockM ["x"] ["x"] (do
          assign "t" (← binop .add (← var "t") (← binop .sub (← dispatch T (← var "e") "next" []) (← var "x")))
        )) : RubyM Value) c { env := Et 0, out := st.out, heap := H1, frames := st.frames } =
          (.error (.exc "StopIteration" "iteration reached an end" res), sE) ∧
        sE.env = Et (L - 1) ∧ sE.out = st.out := by
      simp only [RubyM.bind_run, var_run, hle, bindO_ok]
      let S0 : St := { env := Et 0, out := st.out, heap := H1, frames := st.frames }
      rcases Nat.eq_zero_or_pos L with hn | hn
      · -- 空の列: 最初の next が StopIteration
        obtain ⟨res, s1, hdn, he1, ho1, -⟩ := am_next_end (k := k) (st := S0) hE hw hs (by omega)
          (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
        rw [hdn]
        exact ⟨res, s1, rfl, by rw [he1, hn], ho1⟩
      · -- 空でない列: 最初の next は a、map の最後の回の next が StopIteration
        obtain ⟨s1, hdn, he1, ho1, hf1, hE1, hu1⟩ := am_next (k := k) (st := S0) hE hw hs (by omega)
          (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
        rw [hdn]
        obtain ⟨E1', o1, H1', F1⟩ := s1
        simp only at he1 ho1 hf1 hE1 hu1
        subst he1 ho1 hf1
        simp only [bindO_ok, S0, hle]
        rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
        simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
        generalize hY : yieldBlkO _ _ _ = Y
        have hw1 : arrGet H1' n0 = some [.int a, .int a, .int b, .int s, .bool false] := hu1.arrGet (by omega) hw
        have hl1 : n0 + 1 < H1'.length := by
          have h1 : H1.length ≤ H1'.length := hu1.1
          have h2 : H1.length = n0 + 2 := by simp [H1, n0]
          omega
        let J : Nat → List Value → St → Prop := fun i _ s' => i < L ∧ s'.out = st.out ∧
          s'.frames = Et i :: st.frames ∧ EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil (i + 1) none
        let Q : Error → St → Prop := fun e s' => (∃ res, e = .exc "StopIteration" "iteration reached an end" res) ∧
          s'.out = st.out ∧ s'.frames = Et (L - 1) :: st.frames
        obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE (k := k) (a := n0 + 1) (h := H1') (W0 := (· = n0 + 1))
          (n := (stepVals a b false s).length) (R := seqR (stepVals a b false s))
          (amMs_nodef _ (by simp)) hE1.obj.valsOther (fun j (hj : j = n0 + 1) => by omega) (aseqRecv_of_append hE1.aseqRecv)
          (aseq_enum_chunkStopsE (k := k) (amMs_nodef _ (by simp)) (amMs_nodef _ (by simp))
            (fun h => by rcases h with h | h <;> omega)
            (arrGet_append_list hw1 _) (.inl ⟨rfl, rfl⟩) hs (by rw [hL]; exact hfuel))
          Y { env := Et 0, out := st.out, heap := H1', frames := Et 0 :: st.frames } J Q rfl
          (fun i vs s e h => h)
          (fun i vs s t ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, h3.append t⟩)
          (fun i vs s o ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, enumSt_set_ne h3 (by omega) o⟩)
          ⟨hn, rfl, rfl, hE1⟩
          (by
            intro i hil vs s1 v ⟨hiL, ho, hfr, hE⟩ hu hl hR
            obtain ⟨-, rfl⟩ := hR
            rw [stepVals_getElem]
            have hw2 : arrGet s1.heap n0 = some [.int a, .int a, .int b, .int s, .bool false] :=
              hu.arrGet (by omega) hw1
            let Ex : Env := (Et i).set "x" (.int (a + i * s))
            let S1 : St := { env := Ex, out := s1.out, heap := s1.heap, frames := st.frames }
            have hlx : Ex.lookup "x" = .int (a + i * s) := Env.lookup_set_self _ _ _
            have hlt : Ex.lookup "t" = .int (i * s) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
            have hle' : Ex.lookup "e" = .ref "Enumerator" (n0 + 1) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
            have hbind : bindParams (Et i) ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) = Ex := by
              simp [yieldArgs_one, bindParams, Ex]
            subst hY
            rw [yieldBlkO_cons hfr]
            simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
            simp only [show ({ s1 with env := Ex, frames := st.frames } : St) = S1 from rfl]
            rcases Nat.lt_or_ge (i + 1) L with hi1 | hi1
            · -- まだ次がある: next は a + (i + 1) * s
              left
              obtain ⟨s2, hdn2, he2, ho2, hf2, hE2, hu2⟩ := am_next (k := k) (st := S1) hE hw2 hs (by omega)
                (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
              replace hdn2 : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = _ := hdn2
              have hsub : a + ((i + 1 : Nat) : Int) * s - (a + i * s) = ((1 : Nat) : Int) * s := by
                simp [Int.add_mul]; omega
              have hadd : (i : Int) * s + ((1 : Nat) : Int) * s = ((i + 1 : Nat) : Int) * s := by
                simp [Int.add_mul]
              simp only [S1, hlt, hle', hdn2, bindO_ok, he2, hlx]
              rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub (by rw [hsub]; exact hfit 1 (by omega))]
              simp only [liftE, bindO_ok, hsub]
              rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (by rw [hadd]; exact hfit (i + 1) (by omega))]
              simp only [liftE, bindO_ok, assign_run, retToO, handleO, hadd]
              refine ⟨_, _, rfl, rfl, hu2, ?_⟩
              have hrv : restoreVars (Et i) ["x"] (Ex.set "t" (.int (((i + 1 : Nat) : Int) * s))) = Et (i + 1) := by
                simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
              refine ⟨hi1, by simp [S1] at ho2; rw [ho2, ho], by simp [S1] at hf2 he2; simp only [he2, hrv, hf2], hE2⟩
            · -- 最後の回: next が StopIteration
              right
              obtain ⟨res, s2, hdn2, he2, ho2, hf2⟩ := am_next_end (k := k) (st := S1) hE hw2 hs (by omega)
                (by rw [hL]; exact hfuel) (by rw [hL]; exact hm)
              replace hdn2 : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = _ := hdn2
              simp only [S1, hlt, hle', hdn2, bindO_error, excO_error, excFix_exc, retToO, handleO]
              refine ⟨_, _, _, _, rfl, fun E => ⟨⟨res, rfl⟩, ?_, ?_⟩⟩
              · simp [S1] at ho2; simp [ho2, ho]
              · have hrv : restoreVars (Et i) ["x"] Ex = Et (L - 1) := by
                  rw [show L - 1 = i by omega]
                  simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
                simp [S1] at he2 hf2; simp [he2, hf2, hrv])
        rcases hcase with ⟨vs, rfl, -, -, -, -, hJn⟩ | ⟨cl, m, rv, rfl, ⟨res, hres⟩, ho, hfr⟩
        · exact absurd hJn.1 (by rw [hL]; omega)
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
  exact ⟨_, table_call (m := AseqMapExc.«aseq_gap_sum») rfl rfl hb, ho⟩

end SpinelSem.Specs.AseqMapExc
