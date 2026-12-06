import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumRangeSelf
import SpinelSem.EnumSelectMutLemmas
import SpinelSem.Specs.EnumSelfSelect

/-!
# tests/programs/enum_range_self.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumRangeSelf.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumRangeSelf.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumRangeSelf.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumRangeSelf

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_range_self.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumRangeSelf.program =
      { stdout := "[4, 1, 0, 1, 4, 9]\n[]\n[1, 2, 3]\n[-2, -1, 0]\n[2, 4, 6, 8]\n[6, 3, 9]\n[]\n[2, 4, 6]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


open SpinelSem.Specs.EnumSelfSelect (posL nonposL twicePosL posL_succ nonposL_succ twicePosL_succ fits_zero)

/-- enum_range_self.rb のメソッド表。 -/
def ersMs : Methods := [EnumRangeSelf.«range_sq», EnumRangeSelf.«range_pos_by_next», EnumRangeSelf.«range_nonpos_by_next»,
  EnumRangeSelf.«range_twice_pos», EnumRangeSelf.«shifted_pos»]

theorem ersMs_free : EnumrFree ersMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ersMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#select&", "Enumerator#reject&", "Enumerator#filter_map&", "Range#each"]) :
    NoDef ersMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Range `lo..hi` の整数を順に並べた列。 -/
def rl (lo hi : Int) : List Int := (List.range (rangeLen lo hi false)).map (fun i : Nat => lo + i)

@[simp] theorem rl_length (lo hi : Int) : (rl lo hi).length = rangeLen lo hi false := by simp [rl]

@[simp] theorem rl_getElem (lo hi : Int) (i : Nat) (h : i < (rl lo hi).length) : (rl lo hi)[i] = lo + i := by simp [rl]

theorem enumSt_set_ne {h : Heap} {a i q : Nat} {r m g : Value} {pk : Option Value} (hE : EnumSt h a r m g i pk) (hq : q ≠ a)
    (o : HeapObj) : EnumSt (h.set q o) a r m g i pk := by
  obtain ⟨fs, hf, h1⟩ := hE
  refine ⟨fs, ?_, h1⟩
  simp only [fieldsGet, List.getElem?_set, hq, ite_false] at hf ⊢
  exact hf

/-- Range の Enumerator の `next`（`enum_next_r` の当てはめ）: 位置 `i` が Range の長さより小さければ、`lo + i` を返し、位置を
`i + 1` に進める。ヒープは末尾に足すか Enumerator の番地 `a` を書き換えるだけ。 -/
theorem range_next {k a i : Nat} {lo hi : Int} {c : Ctx} {st : St}
    (hE : EnumSt st.heap a (.range lo hi false) (.sym "each") .nil i none) (hil : i < rangeLen lo hi false)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', dispatch (table ersMs (k + 5)) (.ref "Enumerator" a) "next" [] c st = (.ok (.int (lo + i)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap a (.range lo hi false) (.sym "each") .nil (i + 1) none ∧ HeapUpd (· = a) st.heap st'.heap := by
  obtain ⟨hpk, hok⟩ := range_enum_srcR (ms := ersMs) (c := c) ersMs_free hE.obj hfuel
  obtain ⟨v, t, s1, hnext, ⟨hi', hv⟩, he1, ho1, hf1, hE1, hl1, hq1⟩ :=
    enum_next_r (k := k + 2) ersMs_free hE hpk hok (by simpa using hil) (by simpa using hm)
  simp only [rangeVals_getElem] at hv
  subst hv
  refine ⟨s1, ?_, he1, ho1, hf1, hE1, ⟨by rw [hl1]; simp, fun j hj hW => ?_⟩⟩
  · rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
  · rw [hq1 j hW, List.getElem?_append_left hj]

/-!
### 段階111: Range の Enumerator 自身を書き換えるブロックを渡す `select`

`range_pos_by_next(lo, hi)` は `e = (lo..hi).each` の `e.select { |x| e.next > 0 }`。`select` は覚えた Range を最初に読むだけなので、
Range の要素を順に渡し続ける（`enumr_each_select_mut` と `range_enum_packYieldsW`）。`i` 回目のブロックでは `next` の位置も `i` なので、
`e.next` は `lo + i` を返す（`range_next`）。
-/

/-- **`range_pos_by_next` の仕様**: `range_pos_by_next(lo, hi)` は Range `lo..hi` の正の整数を順に並べた新しい配列を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_pos_by_next_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table ersMs (k + 6) "range_pos_by_next" [.int lo, .int hi] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (posL (rl lo hi)) := by
  let T := table ersMs (k + 5)
  have hb : ∃ S2, denote T EnumRangeSelf.«range_pos_by_next».body c
        { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (posL (rl lo hi)) := by
    rw [EnumRangeSelf.Code.«range_pos_by_next_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    obtain ⟨fs, heach, hE⟩ := range_each_enumr (ms := ersMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := E0 }) ersMs_free (ersMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumRangeSelf.Code.«range_pos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [heach]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      EnumSt s.heap n0 (.range lo hi false) (.sym "each") .nil i none ∧ vs = posL ((rl lo hi).take i)
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    have hR0 : EnumRecv H1 n0 (.range lo hi false) := by
      obtain ⟨fs', hf, h1, h2, -⟩ := hE; exact ⟨fs', hf, h1, h2⟩
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_each_select_mut (k := k) (a := n0) (f := "select")
      (W0 := (· = n0)) (ys := rangeVals lo hi false)
      builtinEnumTarget_enumrSelect (ersMs_nodef _ (by simp [blockName])) (by decide)
      (fun j hj => by omega) hR0 (range_enum_packYieldsW (k := k) ersMs_free hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [posL]⟩
      (by
        intro i hil vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hiL : i < rangeLen lo hi false := by simpa using hil
        let S1 : St := { env := E1.set "x" (.int (lo + i)), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hdn0, he1, ho1, hf1, hE1', hu1⟩ := range_next (k := k) (st := S1) hE hiL hfuel hm
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int (lo + i)), s1) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (lo + i))).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int (lo + i)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (lo + i)] s.heap) = E1.set "x" (.int (lo + i)) := by
          simp [yieldArgs_one, bindParams]
        simp only [rangeVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int (lo + i)), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (lo + i))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, posL_succ (rl lo hi) i (by simpa using hiL)]
        by_cases h0 : 0 < lo + (i : Int) <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumRangeSelf.«range_pos_by_next») rfl rfl hb, ho, ha'⟩

/-!
### 段階111: `reject` 版
-/

/-- **`range_nonpos_by_next` の仕様**（`reject` 版）: `range_nonpos_by_next(lo, hi)` は Range `lo..hi` の正でない整数を順に並べた新しい配列を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_nonpos_by_next_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table ersMs (k + 6) "range_nonpos_by_next" [.int lo, .int hi] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (nonposL (rl lo hi)) := by
  let T := table ersMs (k + 5)
  have hb : ∃ S2, denote T EnumRangeSelf.«range_nonpos_by_next».body c
        { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (nonposL (rl lo hi)) := by
    rw [EnumRangeSelf.Code.«range_nonpos_by_next_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    obtain ⟨fs, heach, hE⟩ := range_each_enumr (ms := ersMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := E0 }) ersMs_free (ersMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumRangeSelf.Code.«range_nonpos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [heach]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reject") = "Enumerator#reject" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      EnumSt s.heap n0 (.range lo hi false) (.sym "each") .nil i none ∧ vs = nonposL ((rl lo hi).take i)
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    have hR0 : EnumRecv H1 n0 (.range lo hi false) := by
      obtain ⟨fs', hf, h1, h2, -⟩ := hE; exact ⟨fs', hf, h1, h2⟩
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_each_reject_mut (k := k) (a := n0)
      (W0 := (· = n0)) (ys := rangeVals lo hi false)
      (ersMs_nodef _ (by simp))
      (fun j hj => by omega) hR0 (range_enum_packYieldsW (k := k) ersMs_free hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [nonposL]⟩
      (by
        intro i hil vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hiL : i < rangeLen lo hi false := by simpa using hil
        let S1 : St := { env := E1.set "x" (.int (lo + i)), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hdn0, he1, ho1, hf1, hE1', hu1⟩ := range_next (k := k) (st := S1) hE hiL hfuel hm
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int (lo + i)), s1) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (lo + i))).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int (lo + i)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (lo + i)] s.heap) = E1.set "x" (.int (lo + i)) := by
          simp [yieldArgs_one, bindParams]
        simp only [rangeVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int (lo + i)), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (lo + i))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, nonposL_succ (rl lo hi) i (by simpa using hiL)]
        by_cases h0 : 0 < lo + (i : Int) <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumRangeSelf.«range_nonpos_by_next») rfl rfl hb, ho, ha'⟩

/-- 整数を 2 乗して並べる。 -/
def sqL (xs : List Int) : List Value := xs.map (fun x => .int (x * x))

theorem sqL_succ (xs : List Int) (i : Nat) (hi : i < xs.length) :
    sqL (xs.take (i + 1)) = sqL (xs.take i) ++ [.int (xs[i] * xs[i])] := by
  unfold sqL
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append]
  rfl

/-!
### 段階111: `map` 版

`range_sq(lo, hi)` は `e.map { |x| x * e.next }`。`i` 回目のブロックの `e.next` は `lo + i` を返すので、要素の 2 乗を集める。
-/

/-- **`range_sq` の仕様**: `range_sq(lo, hi)` は Range `lo..hi` の整数の 2 乗を順に並べた新しい配列を返す
（ブロックの中の `e.next` が、`map` が渡すのと同じ要素を返す）。出力は変えない。前提は、2 乗が整数のモードに収まること、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_sq_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807)
    (hfit : ∀ x ∈ rl lo hi, Fits c.mode (x * x)) :
    ∃ st', table ersMs (k + 6) "range_sq" [.int lo, .int hi] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (sqL (rl lo hi)) := by
  let T := table ersMs (k + 5)
  have hb : ∃ S2, denote T EnumRangeSelf.«range_sq».body c
        { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (sqL (rl lo hi)) := by
    rw [EnumRangeSelf.Code.«range_sq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    obtain ⟨fs, heach, hE⟩ := range_each_enumr (ms := ersMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := E0 }) ersMs_free (ersMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumRangeSelf.Code.«range_sq», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [heach]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      EnumSt s.heap n0 (.range lo hi false) (.sym "each") .nil i none ∧ vs = sqL ((rl lo hi).take i)
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    have hR0 : EnumRecv H1 n0 (.range lo hi false) := by
      obtain ⟨fs', hf, h1, h2, -⟩ := hE; exact ⟨fs', hf, h1, h2⟩
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_each_map_mut (k := k) (a := n0)
      (W0 := (· = n0)) (ys := rangeVals lo hi false)
      (ersMs_nodef _ (by simp))
      (fun j hj => by omega) hR0 (range_enum_packYieldsW (k := k) ersMs_free hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [sqL]⟩
      (by
        intro i hil vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hiL : i < rangeLen lo hi false := by simpa using hil
        let S1 : St := { env := E1.set "x" (.int (lo + i)), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hdn0, he1, ho1, hf1, hE1', hu1⟩ := range_next (k := k) (st := S1) hE hiL hfuel hm
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int (lo + i)), s1) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (lo + i))).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int (lo + i)) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (lo + i)] s.heap) = E1.set "x" (.int (lo + i)) := by
          simp [yieldArgs_one, bindParams]
        simp only [rangeVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int (lo + i)), frames := st.frames } : St) = S1 from rfl]
        have hfi : Fits c.mode ((lo + i) * (lo + i)) := hfit _ (by simp [rl]; exact ⟨i, hiL, rfl⟩)
        have hlx : (E1.set "x" (.int (lo + i))).lookup "x" = .int (lo + i) := Env.lookup_set_self _ _ _
        simp only [S1, hlx, hle, hdn, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfi]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, hu1, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int (lo + i))) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
        rw [hvs, sqL_succ (rl lo hi) i (by simpa using hiL)]
        simp)
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumRangeSelf.«range_sq») rfl rfl hb, ho, ha'⟩

/-!
### 段階111: `filter_map` 版

`range_twice_pos(lo, hi)` は `e.filter_map { |x| y = e.next; x + y if x > 0 }`。`i` 回目のブロックの `e.next` は `lo + i` を返す。
-/

/-- **`range_twice_pos` の仕様**: `range_twice_pos(lo, hi)` は Range `lo..hi` の正の整数を 2 倍して順に並べた新しい配列を返す
（ブロックの中の `e.next` が、`filter_map` が渡すのと同じ要素を返す）。出力は変えない。前提は、正の要素の 2 倍が整数のモードに
収まること、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem range_twice_pos_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807)
    (hfit : ∀ x ∈ rl lo hi, 0 < x → Fits c.mode (x + x)) :
    ∃ st', table ersMs (k + 6) "range_twice_pos" [.int lo, .int hi] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (twicePosL (rl lo hi)) := by
  let T := table ersMs (k + 5)
  have hb : ∃ S2, denote T EnumRangeSelf.«range_twice_pos».body c
        { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (twicePosL (rl lo hi)) := by
    rw [EnumRangeSelf.Code.«range_twice_pos_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    obtain ⟨fs, heach, hE⟩ := range_each_enumr (ms := ersMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := E0 }) ersMs_free (ersMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumRangeSelf.Code.«range_twice_pos», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl]
    rw [rangeM_run, bindO_ok]
    erw [heach]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "filter_map") = "Enumerator#filter_map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      EnumSt s.heap n0 (.range lo hi false) (.sym "each") .nil i none ∧ vs = twicePosL ((rl lo hi).take i)
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    have hR0 : EnumRecv H1 n0 (.range lo hi false) := by
      obtain ⟨fs', hf, h1, h2, -⟩ := hE; exact ⟨fs', hf, h1, h2⟩
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_each_filter_map_mut (k := k) (a := n0)
      (W0 := (· = n0)) (ys := rangeVals lo hi false)
      (ersMs_nodef _ (by simp))
      (fun j hj => by omega) hR0 (range_enum_packYieldsW (k := k) ersMs_free hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.append t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, enumSt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE, by simp [twicePosL]⟩
      (by
        intro i hil vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hiL : i < rangeLen lo hi false := by simpa using hil
        let S1 : St := { env := E1.set "x" (.int (lo + i)), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hdn0, he1, ho1, hf1, hE1', hu1⟩ := range_next (k := k) (st := S1) hE hiL hfuel hm
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int (lo + i)), s1) := hdn0
        subst hY
        rw [yieldBlkO_cons hfr]
        have hle : (E1.set "x" (.int (lo + i))).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int (lo + i)) := he1
        let E2 : Env := (E1.set "x" (.int (lo + i))).set "y" (.int (lo + i))
        have hlx : E2.lookup "x" = .int (lo + i) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_set_self _ _ _
        have hly : E2.lookup "y" = .int (lo + i) := Env.lookup_set_self _ _ _
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int (lo + i)] s.heap) = E1.set "x" (.int (lo + i)) := by
          simp [yieldArgs_one, bindParams]
        have hrv : restoreVars E1 ["x", "y"] E2 = E1 := by
          simp [restoreVars, E2, E1, E0, Env.set, List.filter, List.lookup]
        simp only [rangeVals_getElem, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int (lo + i)), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, assign_run, hs1e]
        simp only [show (E1.set "x" (.int (lo + i))).set "y" (.int (lo + i)) = E2 from rfl, hlx, lit_run (fits_zero c.mode),
          bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok, truthy_bool]
        have hxi : i < (rl lo hi).length := by simpa using hiL
        by_cases h0 : 0 < lo + (i : Int)
        · have hfi : Fits c.mode ((lo + i) + (lo + i)) := hfit _ (by simp [rl]; exact ⟨i, hiL, rfl⟩) h0
          simp only [show (lo + (i : Int) > 0) = (0 < lo + (i : Int)) from rfl, h0, decide_true, ite_true, RubyM.bind_run,
            var_run, hlx, hly, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
          simp only [liftE, retToO, handleO]
          refine ⟨_, _, rfl, rfl, hu1, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ (rl lo hi) i hxi]
          simp [h0]
        · simp only [show (lo + (i : Int) > 0) = (0 < lo + (i : Int)) from rfl, h0, decide_false]
          simp only [Bool.false_eq_true, ite_false, retToO, handleO, pure]
          refine ⟨_, _, rfl, rfl, hu1, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ (rl lo hi) i hxi]
          simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by simp)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumRangeSelf.«range_twice_pos») rfl rfl hb, ho, ha'⟩

/-!
### 段階111: `next` を呼ばない回があるブロック

`shifted_pos(xs)` は `e = xs.each` の `e.filter_map { |x| x + e.next if x > 0 }`。正でない要素では `next` を呼ばないので、
`i` 回目のブロックのときの `next` の位置は `i` ではなく、それまでに来た正の要素の数 `posCount (xs.take i)` になる。
不変条件はこの位置と、集めた値の列 `shiftedL xs i`。たとえば `[3, -1, 4, 0, 5]` では `[3 + 3, 4 + (-1), 5 + 4] = [6, 3, 9]`。
-/

open SpinelSem.Specs.EnumSelfNext (arrEnumAt_append arrEnumAt_set_ne)

/-- 正の整数の数。 -/
def posCount (xs : List Int) : Nat := (xs.filter (fun x => decide (0 < x))).length

theorem posCount_take_succ (xs : List Int) (i : Nat) (hi : i < xs.length) :
    posCount (xs.take (i + 1)) = posCount (xs.take i) + if 0 < xs[i] then 1 else 0 := by
  unfold posCount
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : 0 < xs[i] <;> simp [h]

theorem posCount_take_le (xs : List Int) (i : Nat) : posCount (xs.take i) ≤ i :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)

/-- `shifted_pos` のモデル: 前から `i` 個の要素を見て、正の要素 `xs[j]` ごとに、`xs[j]` とそのときの `next` の値
`xs[posCount (xs.take j)]` の和を集める。 -/
def shiftedL (xs : List Int) : Nat → List Value
  | 0 => []
  | i + 1 => shiftedL xs i ++
      (if 0 < xs.getD i 0 then [.int (xs.getD i 0 + xs.getD (posCount (xs.take i)) 0)] else [])

example : shiftedL [3, -1, 4, 0, 5] 5 = [.int 6, .int 3, .int 9] := by decide

/-- **`shifted_pos` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`shifted_pos(xs)` は、正の要素 `xs[j]` ごとに `xs[j]` と
`xs[posCount (xs.take j)]`（それまでに来た正の要素の数の位置の要素）の和を順に並べた新しい配列を返す（`shiftedL xs xs.length`）。
出力は変えない。前提は、要素どうしの和が整数のモードに収まること、要素の数が繰り返しの上限より小さいこと
（Spinel モードでは位置が Integer に収まること）。 -/
theorem shifted_pos_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ x ∈ xs, ∀ y ∈ xs, Fits c.mode (x + y)) :
    ∃ st', table ersMs (k + 6) "shifted_pos" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (shiftedL xs xs.length) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table ersMs (k + 5)
  have hb : ∃ S2, denote T EnumRangeSelf.«shifted_pos».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (shiftedL xs xs.length) := by
    rw [EnumRangeSelf.Code.«shifted_pos_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := ersMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) ersMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumRangeSelf.Code.«shifted_pos», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "filter_map") = "Enumerator#filter_map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ArrEnumAt s.heap n0 pa (posCount (xs.take i)) ∧ vs = shiftedL xs i
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    have hE1 : ArrEnumAt H1 n0 pa 0 := ⟨fs', hf, hrecv, hmeth, hpos⟩
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_arr_filter_map_mut (k := k) (a := n0) (W0 := (· = n0))
      (ersMs_nodef _ (by simp)) ersMs_free (fun j hj => by omega) (by omega) hE1.recv hH1a (by simpa [hyl] using hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, by simpa [posCount] using hE1, rfl⟩
      (by
        intro i hi vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by omega) hH1a
        let p := posCount (xs.take i)
        have hp : p < xs.length := Nat.lt_of_le_of_lt (posCount_take_le xs i) hxi
        let S1 : St := { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E1.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        have hlx : (E1.set "x" (.int xs[i])).lookup "x" = .int xs[i] := Env.lookup_set_self _ _ _
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int xs[i])) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1', hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) ersMs_free hE hA
          (by simpa [hyl] using hp) (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        have hyp : ys[p]'(by simpa [hyl] using hp) = .int xs[p] := by simp [ys]
        rw [hyp] at hnext
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[p]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hle : (E1.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int xs[i]) := he1
        subst hY
        rw [yieldBlkO_cons hfr]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hlx, lit_run (fits_zero c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok, truthy_bool]
        by_cases h0 : 0 < xs[i]
        · have hfi : Fits c.mode (xs[i] + xs[p]) := hfit _ (List.getElem_mem hxi) _ (List.getElem_mem hp)
          have hdn' : dispatch T (.ref "Enumerator" n0) "next" [] c
              { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames } = (.ok (.int xs[p]), s1) := hdn
          simp only [show (xs[i] > 0) = (0 < xs[i]) from rfl, h0, decide_true, ite_true, RubyM.bind_run, var_run, hlx, hle,
            hdn', bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
          simp only [liftE, retToO, handleO, hs1e]
          refine ⟨_, _, rfl, rfl, ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], ?_, ?_⟩
          · rw [posCount_take_succ xs i hxi]; simpa [h0] using hE1'
          · have hp' : posCount (xs.take i) < xs.length := hp
            rw [hvs]; simp [shiftedL, List.getElem?_eq_getElem hxi, List.getElem?_eq_getElem hp', h0]; rfl
        · simp only [show (xs[i] > 0) = (0 < xs[i]) from rfl, h0, decide_false]
          simp only [Bool.false_eq_true, ite_false, retToO, handleO, pure]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ?_⟩
          refine ⟨ho, by simp [hrv], ?_, ?_⟩
          · rw [posCount_take_succ xs i hxi]; simpa [h0] using hE
          · rw [hvs]; simp [shiftedL, List.getElem?_eq_getElem hxi, h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, hyl] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumRangeSelf.«shifted_pos») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.EnumRangeSelf
