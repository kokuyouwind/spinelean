import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumSelfSelect
import SpinelSem.EnumSelectMutLemmas
import SpinelSem.Specs.EnumSelfNext

/-!
# tests/programs/enum_self_select.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumSelfSelect.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumSelfSelect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumSelfSelect.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumSelfSelect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_self_select.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumSelfSelect.program =
      { stdout := "[3, 4, 5]\n[]\n[-1, 0]\n[6, 8, 10]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumSelfNext (arrEnumAt_append arrEnumAt_set_ne)

/-- enum_self_select.rb のメソッド表。 -/
def essMs : Methods := [EnumSelfSelect.«pos_by_next», EnumSelfSelect.«nonpos_by_next», EnumSelfSelect.«twice_pos»]

theorem essMs_free : EnumrFree essMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem essMs_nodef (f : String) (hf : f ∈ ["Enumerator#select&", "Enumerator#reject&", "Enumerator#filter_map&"]) :
    NoDef essMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem fits_zero (m : IntMode) : Fits m 0 := fits_of_le (by decide) (by decide)

/-!
### 段階110: Enumerator 自身を書き換えるブロックを渡す `select`

`pos_by_next(xs)` は `e = xs.each` の `e.select { |x| e.next > 0 }`。ブロックの中の `e.next` は Enumerator `e` の位置を書き換えるが、
`select` は覚えた配列を最初に読むだけなので、配列の要素を順に渡し続ける（`enumr_arr_select_mut`）。`i` 回目のブロックでは
`next` の位置も `i` なので、`e.next` は `xs[i]` を返す（`arr_enum_next`）。不変条件は「Enumerator の位置は `i`、集めた値は
前から `i` 個のうち正のもの」。
-/

/-- 正の整数だけを残す。 -/
def posL (xs : List Int) : List Value := (xs.filter (fun x => decide (0 < x))).map .int

theorem posL_succ (xs : List Int) (i : Nat) (hi : i < xs.length) :
    posL (xs.take (i + 1)) = if 0 < xs[i] then posL (xs.take i) ++ [.int xs[i]] else posL (xs.take i) := by
  unfold posL
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : 0 < xs[i] <;> simp [h]

/-- **`pos_by_next` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`pos_by_next(xs)` は `xs` の正の要素を順に並べた新しい配列を
返す（ブロックの中の `e.next` が、`select` が渡すのと同じ要素を返す）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem pos_by_next_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table essMs (k + 6) "pos_by_next" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (posL xs) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table essMs (k + 5)
  have hb : ∃ S2, denote T EnumSelfSelect.«pos_by_next».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (posL xs) := by
    rw [EnumSelfSelect.Code.«pos_by_next_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := essMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) essMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumSelfSelect.Code.«pos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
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
      ArrEnumAt s.heap n0 pa i ∧ vs = posL (xs.take i)
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    have hE1 : ArrEnumAt H1 n0 pa 0 := ⟨fs', hf, hrecv, hmeth, hpos⟩
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_arr_select_mut (k := k) (a := n0) (f := "select") (W0 := (· = n0))
      builtinEnumTarget_enumrSelect (essMs_nodef _ (by simp [blockName])) (by decide)
      essMs_free (fun j hj => by omega) (by omega) hE1.recv hH1a (by simpa [hyl] using hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE1, by simp [posL]⟩
      (by
        intro i hi vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by omega) hH1a
        let S1 : St := { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1', hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) essMs_free hE hA hi
          (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        rw [hyi] at hnext
        subst hY
        rw [yieldBlkO_cons hfr]
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hle : (E1.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int xs[i]) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E1.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · exact ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩
        · have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int xs[i])) = E1 := by
            simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, posL_succ xs i hxi]
          by_cases h0 : 0 < xs[i] <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by omega)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumSelfSelect.«pos_by_next») rfl rfl hb, ho, ha'⟩

/-!
### 段階110: `reject` 版
-/

/-- 正でない整数だけを残す。 -/
def nonposL (xs : List Int) : List Value := (xs.filter (fun x => !decide (0 < x))).map .int

theorem nonposL_succ (xs : List Int) (i : Nat) (hi : i < xs.length) :
    nonposL (xs.take (i + 1)) = if 0 < xs[i] then nonposL (xs.take i) else nonposL (xs.take i) ++ [.int xs[i]] := by
  unfold nonposL
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : 0 < xs[i] <;> simp [h]

/-- **`nonpos_by_next` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`nonpos_by_next(xs)` は `xs` の正でない要素を順に並べた
新しい配列を返す（`reject` 版。ブロックの中の `e.next` が、`reject` が渡すのと同じ要素を返す）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem nonpos_by_next_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table essMs (k + 6) "nonpos_by_next" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (nonposL xs) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table essMs (k + 5)
  have hb : ∃ S2, denote T EnumSelfSelect.«nonpos_by_next».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (nonposL xs) := by
    rw [EnumSelfSelect.Code.«nonpos_by_next_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := essMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) essMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumSelfSelect.Code.«nonpos_by_next», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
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
      ArrEnumAt s.heap n0 pa i ∧ vs = nonposL (xs.take i)
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    have hE1 : ArrEnumAt H1 n0 pa 0 := ⟨fs', hf, hrecv, hmeth, hpos⟩
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_arr_reject_mut (k := k) (a := n0) (W0 := (· = n0))
      (essMs_nodef _ (by simp)) essMs_free (fun j hj => by omega) (by omega) hE1.recv hH1a (by simpa [hyl] using hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE1, by simp [nonposL]⟩
      (by
        intro i hi vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by omega) hH1a
        let S1 : St := { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1', hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) essMs_free hE hA hi
          (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        rw [hyi] at hnext
        subst hY
        rw [yieldBlkO_cons hfr]
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hle : (E1.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int xs[i]) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E1.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, lit_run (fits_zero c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · exact ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩
        · have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int xs[i])) = E1 := by
            simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, nonposL_succ xs i hxi]
          by_cases h0 : 0 < xs[i] <;> simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by omega)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumSelfSelect.«nonpos_by_next») rfl rfl hb, ho, ha'⟩

/-!
### 段階110: `filter_map` 版

`twice_pos(xs)` は `e.filter_map { |x| y = e.next; x + y if x > 0 }`。`i` 回目のブロックの `e.next` は `xs[i]` を返すので、
ブロックの値は正の要素では `xs[i] + xs[i]`、そうでなければ `nil`。
-/

/-- 正の整数を 2 倍して残す。 -/
def twicePosL (xs : List Int) : List Value := xs.filterMap (fun x => if 0 < x then some (.int (x + x)) else none)

theorem twicePosL_succ (xs : List Int) (i : Nat) (hi : i < xs.length) :
    twicePosL (xs.take (i + 1)) =
      if 0 < xs[i] then twicePosL (xs.take i) ++ [.int (xs[i] + xs[i])] else twicePosL (xs.take i) := by
  unfold twicePosL
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filterMap_append]
  by_cases h : 0 < xs[i] <;> simp [h]

/-- **`twice_pos` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`twice_pos(xs)` は `xs` の正の要素を 2 倍して順に並べた新しい
配列を返す（ブロックの中の `e.next` が、`filter_map` が渡すのと同じ要素を返す）。出力は変えない。前提は、正の要素の 2 倍が整数の
モードに収まること、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem twice_pos_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ x ∈ xs, 0 < x → Fits c.mode (x + x)) :
    ∃ st', table essMs (k + 6) "twice_pos" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (twicePosL xs) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table essMs (k + 5)
  have hb : ∃ S2, denote T EnumSelfSelect.«twice_pos».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (twicePosL xs) := by
    rw [EnumSelfSelect.Code.«twice_pos_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := essMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) essMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumSelfSelect.Code.«twice_pos», RubyM.bind_run, var_run, bindO_ok]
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
      ArrEnumAt s.heap n0 pa i ∧ vs = twicePosL (xs.take i)
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    have hE1 : ArrEnumAt H1 n0 pa 0 := ⟨fs', hf, hrecv, hmeth, hpos⟩
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨vs, s', hrun, -, -, hva, -, ho, hfr, -, hvs⟩ := enumr_arr_filter_map_mut (k := k) (a := n0) (W0 := (· = n0))
      (essMs_nodef _ (by simp)) essMs_free (fun j hj => by omega) (by omega) hE1.recv hH1a (by simpa [hyl] using hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE1, by simp [twicePosL]⟩
      (by
        intro i hi vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by omega) hH1a
        let S1 : St := { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1', hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) essMs_free hE hA hi
          (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        rw [hyi] at hnext
        subst hY
        rw [yieldBlkO_cons hfr]
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hle : (E1.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int xs[i]) := he1
        let E2 : Env := (E1.set "x" (.int xs[i])).set "y" (.int xs[i])
        have hlx : E2.lookup "x" = .int xs[i] := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_set_self _ _ _
        have hly : E2.lookup "y" = .int xs[i] := Env.lookup_set_self _ _ _
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E1.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        have hrv : restoreVars E1 ["x", "y"] E2 = E1 := by
          simp [restoreVars, E2, E1, E0, Env.set, List.filter, List.lookup]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hle, hdn, bindO_ok, assign_run, hs1e]
        simp only [show (E1.set "x" (.int xs[i])).set "y" (.int xs[i]) = E2 from rfl, hlx, lit_run (fits_zero c.mode),
          bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok, truthy_bool]
        by_cases h0 : 0 < xs[i]
        · have hfi : Fits c.mode (xs[i] + xs[i]) := hfit _ (List.getElem_mem hxi) h0
          simp only [show (xs[i] > 0) = (0 < xs[i]) from rfl, h0, decide_true, ite_true, RubyM.bind_run, var_run, hlx, hly, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
          simp only [liftE, retToO, handleO]
          refine ⟨_, _, rfl, rfl, ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ xs i hxi]
          simp [h0]
        · simp only [show (xs[i] > 0) = (0 < xs[i]) from rfl, h0, decide_false]
          simp only [Bool.false_eq_true, ite_false, retToO, handleO, pure]
          refine ⟨_, _, rfl, rfl, ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩, ?_⟩
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, twicePosL_succ xs i hxi]
          simp [h0])
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, List.take_of_length_le (by omega)] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumSelfSelect.«twice_pos») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.EnumSelfSelect
