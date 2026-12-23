import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AseqSelf
import SpinelSem.AseqSelfLemmas
import SpinelSem.Specs.EnumRangeSelf

/-!
# tests/programs/aseq_self.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AseqSelf.Code.<メソッド名>`）と、
それが評価器と一致すること（`AseqSelf.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AseqSelf.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AseqSelf

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/aseq_self.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AseqSelf.program =
      { stdout := "[9, 1, 1, 9, 25, 49]\n[]\n[100, 49, 16, 1, 4]\n[2, 5]\n[-4, -1]\n[4, 8, 12, 16]\n[1, 25, 81]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumSelfSelect (posL nonposL twicePosL posL_succ nonposL_succ twicePosL_succ fits_zero)
open SpinelSem.Specs.EnumRangeSelf (sqL sqL_succ enumSt_set_ne)

/-- aseq_self.rb のメソッド表。 -/
def asMs : Methods := [AseqSelf.«aseq_sq», AseqSelf.«aseq_pos_by_next», AseqSelf.«aseq_nonpos_by_next»,
  AseqSelf.«aseq_twice_pos», AseqSelf.«range_step_sq»]

theorem asMs_free : EnumrFree asMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem asMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#select&", "Enumerator#reject&", "Enumerator#filter_map&", "Integer#step",
      "Array#%aseq_y&", "Range#step"]) :
    NoDef asMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `a.step(b, s)` が渡す整数の列（`stepVals a b false s` の中身）。 -/
def sv (a b s : Int) : List Int := (List.range (aseqIntSize a b s false).toNat).map (fun i : Nat => a + i * s)

@[simp] theorem sv_length (a b s : Int) : (sv a b s).length = (stepVals a b false s).length := by simp [sv]

@[simp] theorem sv_getElem (a b s : Int) (i : Nat) (h : i < (sv a b s).length) : (sv a b s)[i] = a + i * s := by simp [sv]

/-- ArithmeticSequence の `next`（`enumr_aseq_next` の当てはめ）: 位置 `i` が列の長さより小さければ、`a + i * s` を返し、位置を
`i + 1` に進める。ヒープは末尾に足すか Enumerator の番地 `e` を書き換えるだけ。 -/
theorem aseq_next {k e w i : Nat} {r : Value} {a b s : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap e (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [r, .int a, .int b, .int s, .bool false])
    (hr : (r = .int a ∧ false = false) ∨ r = .range a b false) (hs : s ≠ 0)
    (hil : i < (stepVals a b false s).length) (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807) :
    ∃ st', dispatch (table asMs (k + 5)) (.ref "Enumerator" e) "next" [] c st = (.ok (.int (a + i * s)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap e (.ref "Array" w) (.sym aseqName) .nil (i + 1) none ∧ HeapUpd (· = e) st.heap st'.heap := by
  obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ :=
    enumr_aseq_next (k := k) asMs_free (asMs_nodef _ (by simp)) hE hw hr hs hil hfuel hm
  refine ⟨s1, ?_, he1, ho1, hf1, hE1, ⟨by rw [hl1]; simp, fun j hj hW => ?_⟩⟩
  · rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
  · rw [hq1 j hW, List.getElem?_append_left hj]

/-!
### ArithmeticSequence 自身を書き換えるブロックを渡す `map`

`aseq_sq(a, b, s)` は `e = a.step(b, s)` の `e.map { |x| x * e.next }`。`map` は覚えた内部の配列を最初に読むだけなので、
列の値を順に渡し続ける（`enumr_pack_map_mut` と `aseq_enum_packYieldsW`）。`i` 回目のブロックでは `next` の位置も `i` なので、
`e.next` は `a + i * s` を返す（`aseq_next`）。
-/

/-- **`aseq_sq` の仕様**: `aseq_sq(a, b, s)` は列 `a.step(b, s)` の値の 2 乗を順に並べた新しい配列を返す（ブロックの中の `e.next` が、
`map` が渡すのと同じ値を返す）。出力は変えない。前提は、幅が 0 でないこと、2 乗が整数のモードに収まること、列の長さが繰り返しの
上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem aseq_sq_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807)
    (hfit : ∀ x ∈ sv a b s, Fits c.mode (x * x)) :
    ∃ st', table asMs (k + 6) "aseq_sq" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some (sqL (sv a b s)) := by
  let T := table asMs (k + 5)
  have hb : ∃ S2, denote T AseqSelf.«aseq_sq».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some (sqL (sv a b s)) := by
    rw [AseqSelf.Code.«aseq_sq_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := int_step_aseq (ms := asMs) (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := E0 }) asMs_free (asMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]
    simp -implicitDefEqProofs only [AseqSelf.Code.«aseq_sq», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl,
      show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    erw [hstep]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" (st.heap.length + 1))) =
        some (.ref "Enumerator" (st.heap.length + 1)) := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" (n0 + 1))
    let J : Nat → List Value → St → Prop := fun i vs s' => s'.out = st.out ∧ s'.frames = E1 :: st.frames ∧
      EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil i none ∧ vs = sqL ((sv a b s).take i)
    have hH1l : H1.length = n0 + 2 := by simp [H1, n0]
    have hw : arrGet H1 n0 = some [.int a, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_pack_map_mut (k := k) (a := n0 + 1)
      (W0 := (· = n0 + 1)) (ys := stepVals a b false s)
      (asMs_nodef _ (by simp)) hE.obj.valsOther (fun j hj => by rw [hH1l]; omega) (aseqRecv_of_append hE.aseqRecv)
      (aseq_enum_packYieldsW (k := k) asMs_free (asMs_nodef _ (by simp)) (by omega) hw (.inl ⟨rfl, rfl⟩) hs hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [sqL]⟩
      (by
        intro i hil vs s1 ⟨ho, hfr, hE, hvs⟩ hu hl
        have hw1 : arrGet s1.heap n0 = some [.int a, .int a, .int b, .int s, .bool false] :=
          hu.arrGet (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) hw
        let S1 : St := { env := E1.set "x" (.int (a + i * s)), out := s1.out, heap := s1.heap, frames := st.frames }
        obtain ⟨s2, hdn0, he1, ho1, hf1, hE1', hu1⟩ := aseq_next (k := k) (st := S1) hE hw1 (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
        have hdn : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = (.ok (.int (a + i * s)), s2) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (a + i * s))).lookup "e" = .ref "Enumerator" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s2.env = E1.set "x" (.int (a + i * s)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) =
            E1.set "x" (.int (a + i * s)) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [stepVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s1 with env := E1.set "x" (.int (a + i * s)), frames := st.frames } : St) = S1 from rfl]
        have hfi : Fits c.mode ((a + i * s) * (a + i * s)) := hfit _ (by simp [sv]; exact ⟨i, by simpa using hil, rfl⟩)
        have hlx : (E1.set "x" (.int (a + i * s))).lookup "x" = .int (a + i * s) := Env.lookup_set_self _ _ _
        simp -implicitDefEqProofs only [S1, hlx, hle, hdn, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfi]
        simp -implicitDefEqProofs only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (a + i * s))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, sqL_succ (sv a b s) i (by simpa using hil)]
        simp)
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := AseqSelf.«aseq_sq») rfl rfl hb, ho, ha'⟩

/-!
### `select` 版

`aseq_pos_by_next(a, b, s)` は `e.select { |x| e.next > 0 }`。`i` 回目のブロックの `e.next` は `a + i * s` を返す。
-/

/-- **`aseq_pos_by_next` の仕様**: `aseq_pos_by_next(a, b, s)` は列 `a.step(b, s)` の正の値を順に並べた新しい配列を返す。
出力は変えない。前提は、幅が 0 でないこと、列の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem aseq_pos_by_next_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807) :
    ∃ st', table asMs (k + 6) "aseq_pos_by_next" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some (posL (sv a b s)) := by
  let T := table asMs (k + 5)
  have hb : ∃ S2, denote T AseqSelf.«aseq_pos_by_next».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some (posL (sv a b s)) := by
    rw [AseqSelf.Code.«aseq_pos_by_next_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := int_step_aseq (ms := asMs) (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := E0 }) asMs_free (asMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]
    simp -implicitDefEqProofs only [AseqSelf.Code.«aseq_pos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl,
      show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    erw [hstep]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" (st.heap.length + 1))) =
        some (.ref "Enumerator" (st.heap.length + 1)) := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" (n0 + 1))
    let J : Nat → List Value → St → Prop := fun i vs s' => s'.out = st.out ∧ s'.frames = E1 :: st.frames ∧
      EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil i none ∧ vs = posL ((sv a b s).take i)
    have hH1l : H1.length = n0 + 2 := by simp [H1, n0]
    have hw : arrGet H1 n0 = some [.int a, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_pack_select_mut (k := k) (a := n0 + 1) (f := "select")
      (W0 := (· = n0 + 1)) (ys := stepVals a b false s)
      builtinEnumTarget_enumrSelect (asMs_nodef _ (by simp [blockName])) (by decide)
      (fun j hj => by rw [hH1l]; omega) (aseqRecv_of_append hE.aseqRecv)
      (aseq_enum_packYieldsW (k := k) asMs_free (asMs_nodef _ (by simp)) (by omega) hw (.inl ⟨rfl, rfl⟩) hs hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [posL]⟩
      (by
        intro i hil vs s1 ⟨ho, hfr, hE, hvs⟩ hu hl
        have hw1 : arrGet s1.heap n0 = some [.int a, .int a, .int b, .int s, .bool false] :=
          hu.arrGet (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) hw
        let S1 : St := { env := E1.set "x" (.int (a + i * s)), out := s1.out, heap := s1.heap, frames := st.frames }
        obtain ⟨s2, hdn0, he1, ho1, hf1, hE1', hu1⟩ := aseq_next (k := k) (st := S1) hE hw1 (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
        have hdn : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = (.ok (.int (a + i * s)), s2) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (a + i * s))).lookup "e" = .ref "Enumerator" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s2.env = E1.set "x" (.int (a + i * s)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) =
            E1.set "x" (.int (a + i * s)) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [stepVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s1 with env := E1.set "x" (.int (a + i * s)), frames := st.frames } : St) = S1 from rfl]
        simp -implicitDefEqProofs only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (a + i * s))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, posL_succ (sv a b s) i (by simpa using hil)]
        by_cases h0 : 0 < a + (i : Int) * s <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := AseqSelf.«aseq_pos_by_next») rfl rfl hb, ho, ha'⟩

/-!
### `reject` 版

`aseq_nonpos_by_next(a, b, s)` は `e.reject { |x| e.next > 0 }`。`i` 回目のブロックの `e.next` は `a + i * s` を返す。
-/

/-- **`aseq_nonpos_by_next` の仕様**（`reject` 版）: `aseq_nonpos_by_next(a, b, s)` は列 `a.step(b, s)` の正でない値を順に並べた新しい配列を返す。
出力は変えない。前提は、幅が 0 でないこと、列の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem aseq_nonpos_by_next_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807) :
    ∃ st', table asMs (k + 6) "aseq_nonpos_by_next" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some (nonposL (sv a b s)) := by
  let T := table asMs (k + 5)
  have hb : ∃ S2, denote T AseqSelf.«aseq_nonpos_by_next».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some (nonposL (sv a b s)) := by
    rw [AseqSelf.Code.«aseq_nonpos_by_next_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := int_step_aseq (ms := asMs) (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := E0 }) asMs_free (asMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]
    simp -implicitDefEqProofs only [AseqSelf.Code.«aseq_nonpos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl,
      show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    erw [hstep]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" (st.heap.length + 1))) =
        some (.ref "Enumerator" (st.heap.length + 1)) := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reject") = "Enumerator#reject" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" (n0 + 1))
    let J : Nat → List Value → St → Prop := fun i vs s' => s'.out = st.out ∧ s'.frames = E1 :: st.frames ∧
      EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil i none ∧ vs = nonposL ((sv a b s).take i)
    have hH1l : H1.length = n0 + 2 := by simp [H1, n0]
    have hw : arrGet H1 n0 = some [.int a, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_pack_reject_mut (k := k) (a := n0 + 1)
      (W0 := (· = n0 + 1)) (ys := stepVals a b false s)
      (asMs_nodef _ (by simp))
      (fun j hj => by rw [hH1l]; omega) (aseqRecv_of_append hE.aseqRecv)
      (aseq_enum_packYieldsW (k := k) asMs_free (asMs_nodef _ (by simp)) (by omega) hw (.inl ⟨rfl, rfl⟩) hs hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [nonposL]⟩
      (by
        intro i hil vs s1 ⟨ho, hfr, hE, hvs⟩ hu hl
        have hw1 : arrGet s1.heap n0 = some [.int a, .int a, .int b, .int s, .bool false] :=
          hu.arrGet (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) hw
        let S1 : St := { env := E1.set "x" (.int (a + i * s)), out := s1.out, heap := s1.heap, frames := st.frames }
        obtain ⟨s2, hdn0, he1, ho1, hf1, hE1', hu1⟩ := aseq_next (k := k) (st := S1) hE hw1 (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
        have hdn : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = (.ok (.int (a + i * s)), s2) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (a + i * s))).lookup "e" = .ref "Enumerator" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s2.env = E1.set "x" (.int (a + i * s)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) =
            E1.set "x" (.int (a + i * s)) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [stepVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s1 with env := E1.set "x" (.int (a + i * s)), frames := st.frames } : St) = S1 from rfl]
        simp -implicitDefEqProofs only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (a + i * s))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, nonposL_succ (sv a b s) i (by simpa using hil)]
        by_cases h0 : 0 < a + (i : Int) * s <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := AseqSelf.«aseq_nonpos_by_next») rfl rfl hb, ho, ha'⟩

/-!
### `filter_map` 版

`aseq_twice_pos(a, b, s)` は `e.filter_map { |x| y = e.next; x + y if x > 0 }`。`i` 回目のブロックの `e.next` は `a + i * s` を返す。
-/

/-- **`aseq_twice_pos` の仕様**: `aseq_twice_pos(a, b, s)` は列 `a.step(b, s)` の正の値を 2 倍して順に並べた新しい配列を返す
（ブロックの中の `e.next` が、`filter_map` が渡すのと同じ値を返す）。出力は変えない。前提は、幅が 0 でないこと、正の値の 2 倍が
整数のモードに収まること、列の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem aseq_twice_pos_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807)
    (hfit : ∀ x ∈ sv a b s, 0 < x → Fits c.mode (x + x)) :
    ∃ st', table asMs (k + 6) "aseq_twice_pos" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some (twicePosL (sv a b s)) := by
  let T := table asMs (k + 5)
  have hb : ∃ S2, denote T AseqSelf.«aseq_twice_pos».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some (twicePosL (sv a b s)) := by
    rw [AseqSelf.Code.«aseq_twice_pos_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := int_step_aseq (ms := asMs) (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := E0 }) asMs_free (asMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]
    simp -implicitDefEqProofs only [AseqSelf.Code.«aseq_twice_pos», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl,
      show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    erw [hstep]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" (st.heap.length + 1))) =
        some (.ref "Enumerator" (st.heap.length + 1)) := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "filter_map") = "Enumerator#filter_map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" (n0 + 1))
    let J : Nat → List Value → St → Prop := fun i vs s' => s'.out = st.out ∧ s'.frames = E1 :: st.frames ∧
      EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil i none ∧ vs = twicePosL ((sv a b s).take i)
    have hH1l : H1.length = n0 + 2 := by simp [H1, n0]
    have hw : arrGet H1 n0 = some [.int a, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_pack_filter_map_mut (k := k) (a := n0 + 1)
      (W0 := (· = n0 + 1)) (ys := stepVals a b false s)
      (asMs_nodef _ (by simp)) hE.obj.valsOther (fun j hj => by rw [hH1l]; omega) (aseqRecv_of_append hE.aseqRecv)
      (aseq_enum_packYieldsW (k := k) asMs_free (asMs_nodef _ (by simp)) (by omega) hw (.inl ⟨rfl, rfl⟩) hs hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [twicePosL]⟩
      (by
        intro i hil vs s1 ⟨ho, hfr, hE, hvs⟩ hu hl
        have hw1 : arrGet s1.heap n0 = some [.int a, .int a, .int b, .int s, .bool false] :=
          hu.arrGet (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) hw
        let S1 : St := { env := E1.set "x" (.int (a + i * s)), out := s1.out, heap := s1.heap, frames := st.frames }
        obtain ⟨s2, hdn0, he1, ho1, hf1, hE1', hu1⟩ := aseq_next (k := k) (st := S1) hE hw1 (.inl ⟨rfl, rfl⟩) hs hil hfuel hm
        have hdn : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = (.ok (.int (a + i * s)), s2) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (a + i * s))).lookup "e" = .ref "Enumerator" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s2.env = E1.set "x" (.int (a + i * s)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) =
            E1.set "x" (.int (a + i * s)) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [stepVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s1 with env := E1.set "x" (.int (a + i * s)), frames := st.frames } : St) = S1 from rfl]
        let E2 : Env := (E1.set "x" (.int (a + i * s))).set "y" (.int (a + i * s))
        have hlx : E2.lookup "x" = .int (a + i * s) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_set_self _ _ _
        have hly : E2.lookup "y" = .int (a + i * s) := Env.lookup_set_self _ _ _
        have hrv : restoreVars E1 ["x", "y"] E2 = E1 := by
          simp [restoreVars, E2, E1, E0, Env.set, List.filter, List.lookup]
        simp -implicitDefEqProofs only [S1, hle, hdn, bindO_ok, assign_run, hs1e]
        simp -implicitDefEqProofs only [show (E1.set "x" (.int (a + i * s))).set "y" (.int (a + i * s)) = E2 from rfl, hlx,
          lit_run (fits_zero c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, bindO_ok, truthy_bool]
        have hxi : i < (sv a b s).length := by simpa using hil
        by_cases h0 : 0 < a + (i : Int) * s
        · have hfi : Fits c.mode ((a + i * s) + (a + i * s)) :=
            hfit _ (by simp [sv]; exact ⟨i, by simpa using hil, rfl⟩) h0
          simp -implicitDefEqProofs only [show (a + (i : Int) * s > 0) = (0 < a + (i : Int) * s) from rfl, h0, decide_true, ite_true,
            RubyM.bind_run, var_run, hlx, hly, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
          simp -implicitDefEqProofs only [liftE, retToO, handleO]
          refine ⟨_, _, rfl, rfl, hu1, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ (sv a b s) i hxi]
          simp [h0]
        · simp -implicitDefEqProofs only [show (a + (i : Int) * s > 0) = (0 < a + (i : Int) * s) from rfl, h0, decide_false]
          simp -implicitDefEqProofs only [Bool.false_eq_true, ite_false, retToO, handleO, pure]
          refine ⟨_, _, rfl, rfl, hu1, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ (sv a b s) i hxi]
          simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := AseqSelf.«aseq_twice_pos») rfl rfl hb, ho, ha'⟩

/-!
### Range の `step` で作る列

`range_step_sq(a, b, s)` は `e = (a..b).step(s)` の `e.map { |x| x * e.next }`。内部の配列の先頭が Range になるだけで、`aseq_sq` と同じ。
-/

/-- **`range_step_sq` の仕様**: `range_step_sq(a, b, s)` は列 `(a..b).step(s)`（`a.step(b, s)` と同じ値の列）の値の 2 乗を順に並べた新しい配列を返す（ブロックの中の `e.next` が、
`map` が渡すのと同じ値を返す）。出力は変えない。前提は、幅が 0 でないこと、2 乗が整数のモードに収まること、列の長さが繰り返しの
上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_step_sq_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a b false s).length < 9223372036854775807)
    (hfit : ∀ x ∈ sv a b s, Fits c.mode (x * x)) :
    ∃ st', table asMs (k + 6) "range_step_sq" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some (sqL (sv a b s)) := by
  let T := table asMs (k + 5)
  have hb : ∃ S2, denote T AseqSelf.«range_step_sq».body c
        { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some (sqL (sv a b s)) := by
    rw [AseqSelf.Code.«range_step_sq_eq»]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    obtain ⟨fs, hstep, hE⟩ := range_step_aseq (ms := asMs) (k := k + 3) (a := a) (b := b) (s := s) (x := false) (c := c)
      (st := { st with env := E0 }) asMs_free (asMs_nodef _ (by simp)) hs
    simp only at hstep hE
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.arr [.range a b false, .int a, .int b, .int s, .bool false], .fields fs]
    simp -implicitDefEqProofs only [AseqSelf.Code.«range_step_sq», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [hstep]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" (st.heap.length + 1))) =
        some (.ref "Enumerator" (st.heap.length + 1)) := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" (n0 + 1))
    let J : Nat → List Value → St → Prop := fun i vs s' => s'.out = st.out ∧ s'.frames = E1 :: st.frames ∧
      EnumSt s'.heap (n0 + 1) (.ref "Array" n0) (.sym aseqName) .nil i none ∧ vs = sqL ((sv a b s).take i)
    have hH1l : H1.length = n0 + 2 := by simp [H1, n0]
    have hw : arrGet H1 n0 = some [.range a b false, .int a, .int b, .int s, .bool false] := by
      simp [H1, n0, arrGet]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_pack_map_mut (k := k) (a := n0 + 1)
      (W0 := (· = n0 + 1)) (ys := stepVals a b false s)
      (asMs_nodef _ (by simp)) hE.obj.valsOther (fun j hj => by rw [hH1l]; omega) (aseqRecv_of_append hE.aseqRecv)
      (aseq_enum_packYieldsW (k := k) asMs_free (asMs_nodef _ (by simp)) (by omega) hw (.inr rfl) hs hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [sqL]⟩
      (by
        intro i hil vs s1 ⟨ho, hfr, hE, hvs⟩ hu hl
        have hw1 : arrGet s1.heap n0 = some [.range a b false, .int a, .int b, .int s, .bool false] :=
          hu.arrGet (by simp -implicitDefEqProofs only [n0, List.length_append, List.length_cons, List.length_nil]; omega) hw
        let S1 : St := { env := E1.set "x" (.int (a + i * s)), out := s1.out, heap := s1.heap, frames := st.frames }
        obtain ⟨s2, hdn0, he1, ho1, hf1, hE1', hu1⟩ := aseq_next (k := k) (st := S1) hE hw1 (.inr rfl) hs hil hfuel hm
        have hdn : dispatch T (.ref "Enumerator" (n0 + 1)) "next" [] c S1 = (.ok (.int (a + i * s)), s2) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (a + i * s))).lookup "e" = .ref "Enumerator" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s2.env = E1.set "x" (.int (a + i * s)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (a + i * s)] s1.heap) =
            E1.set "x" (.int (a + i * s)) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [stepVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s1 with env := E1.set "x" (.int (a + i * s)), frames := st.frames } : St) = S1 from rfl]
        have hfi : Fits c.mode ((a + i * s) * (a + i * s)) := hfit _ (by simp [sv]; exact ⟨i, by simpa using hil, rfl⟩)
        have hlx : (E1.set "x" (.int (a + i * s))).lookup "x" = .int (a + i * s) := Env.lookup_set_self _ _ _
        simp -implicitDefEqProofs only [S1, hlx, hle, hdn, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfi]
        simp -implicitDefEqProofs only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (a + i * s))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, sqL_succ (sv a b s) i (by simpa using hil)]
        simp)
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := AseqSelf.«range_step_sq») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.AseqSelf
