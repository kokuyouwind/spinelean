import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MapWithIndexState
import SpinelSem.MapWithIndexLemmas

/-!
# tests/programs/map_with_index_state.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MapWithIndexState.Code.<メソッド名>`）と、
それが評価器と一致すること（`MapWithIndexState.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MapWithIndexState.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MapWithIndexState

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/map_with_index_state.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MapWithIndexState.program =
      { stdout := "[3, 5, 17, 21, 46]\n[]\n[[0, 7], [1, 8], [2, 9]]\n[]\n[10, 12]\n[0, 1]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- map_with_index_state.rb のメソッド表（`running`・`pairs`・`doubled_log`）。 -/
def mwsMs : Methods := [MapWithIndexState.«running», MapWithIndexState.«pairs», MapWithIndexState.«doubled_log»]

theorem mwsMs_free : EnumrFree mwsMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem mwsMs_nodef (f : String) (hf : f ∈ ["Array#map", "Enumerator#with_index&"]) : NoDef mwsMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `pairs` の結果の配列の中身: `i` 番目は、`[i, ys[i]]` の新しい配列の番地。 -/
def IdxPairsAt (ys : List Value) (H : Heap) (vs : List Value) : Prop :=
  ∀ i (hi : i < vs.length), ∃ p, vs[i] = .ref "Array" p ∧ arrGet H p = some [.int i, ys.getD i .nil]

theorem IdxPairsAt.append {ys : List Value} {H : Heap} {vs : List Value} (h : IdxPairsAt ys H vs) (t : Heap) :
    IdxPairsAt ys (H ++ t) vs := fun i hi => by
  obtain ⟨p, h1, h2⟩ := h i hi
  exact ⟨p, h1, arrGet_append_list h2 t⟩

/-- **`pairs` の仕様**: どんな配列 `ys` でも、`pairs(ys)` は新しい配列を返し、その `i` 番目は新しい配列 `[i, ys[i]]` の番地。
ブロックの値（新しく作った配列の番地）はヒープの状態で決まるので、`PackMapsW` の形の補題（`arr_map_with_index0W`）を使う。
出力は変えない。前提は、要素の数が繰り返しの上限より小さく、Spinel のモードでは `2^63 - 1` より小さいこと。 -/
theorem pairs_call (k pa : Nat) (ys : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ q vs st', table mwsMs (k + 7) "pairs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some vs ∧ vs.length = ys.length ∧ IdxPairsAt ys st'.heap vs ∧ st'.out = st.out := by
  let T := table mwsMs (k + 6)
  let E1 : Env := [("xs", Value.ref "Array" pa)]
  obtain ⟨fs1, hmap, hE1⟩ := arr_map_enumr (ms := mwsMs) (k := k + 4) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) mwsMs_free (mwsMs_nodef _ (by simp))
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  have ha1 : arrGet H1 pa = some ys := arrGet_append_list ha _
  let S1 : St := { env := E1, out := st.out, heap := H1, frames := st.frames }
  let Y : Blk := yieldBlkO ["x", "i"] ["x", "i"] (denote T (.arr [.var "i", .var "x"]) c)
  let J : List Value → St → Prop := fun vs s => s.frames = E1 :: st.frames ∧ s.out = st.out ∧ IdxPairsAt ys s.heap vs
  obtain ⟨vs, sF, hrun, hlen, -, -, hJF, hoF, hPF⟩ := arr_map_with_index0W (k := k + 1) (W := fun _ => False) (h := H1)
    mwsMs_free (mwsMs_nodef _ (by simp)) id id hg1 hr1 hm1 ha1 hfuel hmode
    Y { S1 with frames := E1 :: st.frames } J (HeapUpd.refl _ _) (fun _ _ _ h => h)
    (fun _ _ t ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.append t⟩) ⟨rfl, rfl, fun i hi => absurd hi (by simp)⟩ (by
      intro vs s hi ⟨hF, ho, hP⟩ _
      refine ⟨.ref "Array" s.heap.length, { s with heap := s.heap ++ [.arr [.int vs.length, ys[vs.length]]] }, ?_, rfl,
        HeapUpd.append _ _ _, hF, ho, ?_⟩
      · simp only [Y]
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs, denote, rubym, var, arrLit, allocO, denoteArgs_cons, denoteArgs_nil,
          restoreVars, Env.set, E1, List.lookup, List.filter]
        exact hF.symm
      · intro i hi'
        by_cases hlt : i < vs.length
        · obtain ⟨p, h1, h2⟩ := hP i hlt
          exact ⟨p, by simp [List.getElem_append_left hlt, h1], arrGet_append_list h2 _⟩
        · have hi2 : i = vs.length := by simp at hi'; omega
          subst hi2
          refine ⟨s.heap.length, by simp, ?_⟩
          simp [arrGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  have hcb := callBlockO_ok (st := S1) hrun hJF
  have hb : denote T MapWithIndexState.«pairs».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.ref "Array" sF.heap.length),
        { env := E1, out := sF.out, heap := sF.heap ++ [.arr vs], frames := st.frames }) := by
    rw [MapWithIndexState.Code.«pairs_eq»]
    have hz : (["xs"].zip [Value.ref "Array" pa]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [MapWithIndexState.Code.«pairs», RubyM.bind_run, var_run, bindO_ok]
    rw [hz, hx1]
    erw [hmap]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    exact hcb
  refine ⟨sF.heap.length, vs, _, table_call (m := MapWithIndexState.«pairs») rfl rfl hb, ?_, hlen, ?_, by simpa using hoF⟩
  · simp [arrGet]
  · exact hPF.append _

/-- `running` の値: 和 `acc` に `x * i`（`i` は 1 から数える添字）を足していき、足したあとの和を並べたもの。 -/
def runAcc : Int → Int → List Int → List Int
  | _, _, [] => []
  | acc, i, x :: xs => (acc + x * i) :: runAcc (acc + x * i) (i + 1) xs

/-- `running` の途中の積と和が整数のモードに収まること。 -/
def RunFits (m : IntMode) : Int → Int → List Int → Prop
  | _, _, [] => True
  | acc, i, x :: xs => Fits m (x * i) ∧ Fits m (acc + x * i) ∧ RunFits m (acc + x * i) (i + 1) xs

/-- **`running` の仕様**: どんな Integer の配列 `xs` でも、`running(xs)` は新しい配列 `runAcc 0 1 xs`（`x * i` を足していった
途中の和の列）を返し、出力を変えない。ブロックの値は外の変数 `t` の値で決まるので、値の列を不変条件に入れる `PackMapsW` の形の
補題（`arr_map_with_indexW`）を使う。前提は、要素の数が繰り返しの上限より小さく、添字 `1 + j` と途中の積と和が整数のモードに
収まること。 -/
theorem running_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (1 + (j : Int))) (hrun : RunFits c.mode 0 1 xs) :
    ∃ q st', table mwsMs (k + 7) "running" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some ((runAcc 0 1 xs).map .int) ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  let T := table mwsMs (k + 6)
  let Et : Int → Env := fun a => [("t", Value.int a), ("xs", Value.ref "Array" pa)]
  have h0 : Fits c.mode 0 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  obtain ⟨fs1, hmap, hE1⟩ := arr_map_enumr (ms := mwsMs) (k := k + 4) (b := pa) (c := c)
    (st := { env := Et 0, out := st.out, heap := st.heap, frames := st.frames }) mwsMs_free (mwsMs_nodef _ (by simp))
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  have ha1 : arrGet H1 pa = some ys := arrGet_append_list ha _
  let S1 : St := { env := Et 0, out := st.out, heap := H1, frames := st.frames }
  let Y : Blk := yieldBlkO ["x", "i"] ["x", "i"] ((do
    let u ← var "t"
    let x ← var "x"
    let i ← var "i"
    let m ← binop .mul x i
    let r ← binop .add u m
    assign "t" r : RubyM Value) c)
  let J : List Value → St → Prop := fun vs s => s.out = st.out ∧ ∃ a, s.frames = Et a :: st.frames ∧
    RunFits c.mode a (1 + vs.length) (xs.drop vs.length) ∧
    vs ++ (runAcc a (1 + vs.length) (xs.drop vs.length)).map .int = (runAcc 0 1 xs).map .int
  obtain ⟨vs, sF, hrun', hlen, -, -, hoF, a, hJF, -, hvs⟩ := arr_map_with_indexW (k := k + 1) (W := fun _ => False)
    (h := H1) (o := 1) mwsMs_free (mwsMs_nodef _ (by simp)) id id hg1 hr1 hm1 ha1 (by simpa [ys] using hfuel)
    (by simpa [ys] using hfit) Y { S1 with frames := Et 0 :: st.frames } J (HeapUpd.refl _ _) (fun _ _ _ h => h)
    (fun _ _ _ h => h) ⟨rfl, 0, rfl, by simpa using hrun, by simp⟩ (by
      intro vs s hi ⟨ho, a, hF, hR, hv⟩ _
      have hi' : vs.length < xs.length := by simpa [ys] using hi
      have hd : xs.drop vs.length = xs[vs.length] :: xs.drop (vs.length + 1) := List.drop_eq_getElem_cons hi'
      rw [hd] at hR hv
      obtain ⟨hm, hs, hR'⟩ := hR
      have hyi : ys[vs.length] = .int xs[vs.length] := by simp [ys]
      obtain ⟨a', ha'⟩ : ∃ a', a' = a + xs[vs.length] * (1 + (vs.length : Int)) := ⟨_, rfl⟩
      refine ⟨.int a', { s with frames := Et a' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, a', rfl, ?_, ?_⟩
      · simp only [Y]
        rw [yieldBlkO_cons hF, hyi]
        simp [bindParams, yieldArgs, rubym, var, assign_run, binop, binopO, evalBinOp_mul hm, evalBinOp_add hs,
          liftE, restoreVars, Env.set, Et, List.lookup, List.filter, ha']
      · subst ha'; simpa [Int.add_assoc, Int.add_comm 1] using hR'
      · rw [← hv]; subst ha'; simp [runAcc, Int.add_assoc])
  have hlen' : vs.length = xs.length := by simpa [ys] using hlen
  rw [hlen', List.drop_eq_nil_of_le (Nat.le_refl _)] at hvs
  simp only [runAcc, List.map_nil, List.append_nil] at hvs
  subst hvs
  have hcb := callBlockO_ok (st := S1) hrun' hJF
  have hb : denote T MapWithIndexState.«running».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.ref "Array" sF.heap.length),
        { env := Et a, out := sF.out, heap := sF.heap ++ [.arr ((runAcc 0 1 xs).map .int)], frames := st.frames }) := by
    rw [MapWithIndexState.Code.«running_eq»]
    have hz : (["xs"].zip [Value.ref "Array" pa]) = [("xs", Value.ref "Array" pa)] := rfl
    simp only [MapWithIndexState.Code.«running», RubyM.bind_run, var_run, bindO_ok, lit_run h0, assign_run]
    rw [hz]
    have hx1 : Env.lookup (Et 0) "xs" = Value.ref "Array" pa := rfl
    simp only [Env.set, List.filter, show ("xs" != "t") = true from rfl]
    erw [hmap]
    simp only [bindO_ok, lit_run h1]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    exact hcb
  refine ⟨sF.heap.length, _, table_call (m := MapWithIndexState.«running») rfl rfl hb, by simp [arrGet], by simpa using hoF⟩

/-- **`doubled_log` の仕様**: どんな Integer の配列 `xs` と別の配列 `log`（中身 `L`）でも、`doubled_log(xs, log)` は新しい配列
`[xs[0] * 2, xs[1] * 2, ...]` を返し、`log` の末尾に添字 `0, 1, ...` を足し、出力を変えない。ブロックは外の配列 `log` を書き換えるので、
書き換えてよい番地つきの `PackMapsW` の形の補題（`arr_map_with_index0W`、番地は `log` だけ）を使う。前提は、`xs` と `log` が別の配列で、
要素の数が繰り返しの上限より小さく（Spinel のモードでは `2^63 - 1` より小さく）、積が整数のモードに収まること。 -/
theorem doubled_log_call (k pa pl : Nat) (xs : List Int) (L : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hl : arrGet st.heap pl = some L) (hne : pa ≠ pl)
    (hfuel : xs.length < c.fuel) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hmul : ∀ i, i < xs.length → Fits c.mode (xs.getD i 0 * 2)) :
    ∃ q st', table mwsMs (k + 7) "doubled_log" [.ref "Array" pa, .ref "Array" pl] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some (xs.map (fun x => .int (x * 2))) ∧
      arrGet st'.heap pl = some (L ++ (List.range xs.length).map (fun i => .int i)) ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  let E1 : Env := [("xs", Value.ref "Array" pa), ("log", Value.ref "Array" pl)]
  have hpl : pl < st.heap.length := arrGet_lt hl
  have h2 : Fits c.mode 2 := fits_of_or (.inr ⟨by decide, by decide⟩)
  obtain ⟨fs1, hmap, hE1⟩ := arr_map_enumr (ms := mwsMs) (k := k + 4) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) mwsMs_free (mwsMs_nodef _ (by simp))
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  have ha1 : arrGet H1 pa = some ys := arrGet_append_list ha _
  let S1 : St := { env := E1, out := st.out, heap := H1, frames := st.frames }
  let Y : Blk := yieldBlkO ["x", "i"] ["x", "i"] ((do
    let l ← var "log"
    let i ← var "i"
    let _ ← dispatch (table mwsMs (k + 6)) l "<<" [i]
    let x ← var "x"
    let t ← lit 2
    binop .mul x t : RubyM Value) c)
  let J : List Value → St → Prop := fun vs s => s.frames = E1 :: st.frames ∧ s.out = st.out ∧
    vs = (xs.take vs.length).map (fun x => .int (x * 2)) ∧
    arrGet s.heap pl = some (L ++ (List.range vs.length).map (fun i => .int i))
  obtain ⟨vs, sF, hrun, hlen, -, -, hJF, hoF, hvs, hlF⟩ := arr_map_with_index0W (k := k + 1) (W := (· = pl))
    (h := H1) mwsMs_free (mwsMs_nodef _ (by simp)) (by simp; omega) hne hg1 hr1 hm1 ha1 (by simpa [ys] using hfuel)
    (by simpa [ys] using hmode) Y { S1 with frames := E1 :: st.frames } J (HeapUpd.refl _ _) (fun _ _ _ h => h)
    (fun _ _ t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, arrGet_append_list h4 t⟩)
    ⟨rfl, rfl, by simp, by simpa [S1, H1] using arrGet_append_list hl _⟩ (by
      intro vs s hi ⟨hF, ho, hv, hL⟩ _
      have hi' : vs.length < xs.length := by simpa [ys] using hi
      have hyi : ys[vs.length] = .int xs[vs.length] := by simp [ys]
      have hm' : Fits c.mode (xs[vs.length] * 2) := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hmul vs.length hi'
      have hplt : pl < s.heap.length := arrGet_lt hL
      refine ⟨.int (xs[vs.length] * 2),
        { s with heap := s.heap.set pl (.arr (L ++ (List.range vs.length).map (fun i => .int i) ++ [.int vs.length])) },
        ?_, rfl, HeapUpd.set (W := (· = pl)) rfl _, hF, ho, ?_, ?_⟩
      · simp only [Y]
        rw [yieldBlkO_cons hF, hyi]
        simp [bindParams, yieldArgs, rubym, var, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, hL,
          St.setHeap, binop, binopO, evalBinOp_mul hm', liftE, restoreVars, Env.set, E1, List.lookup, List.filter,
          Env.lookup, lit_run h2]
        exact hF.symm
      · have ht : (xs.take (vs.length + 1)).map (fun x => Value.int (x * 2)) =
            (xs.take vs.length).map (fun x => Value.int (x * 2)) ++ [.int (xs[vs.length] * 2)] := by
          rw [List.take_add_one, List.map_append]; simp [List.getElem?_eq_getElem hi']
        simp only [List.length_append, List.length_singleton]
        rw [ht, ← hv]
      · simp [arrGet_set_self hplt, List.range_succ])
  have hcb := callBlockO_ok (st := S1) hrun hJF
  have hb : denote (table mwsMs (k + 6)) MapWithIndexState.«doubled_log».body c
      { st with env := ["xs", "log"].zip [Value.ref "Array" pa, Value.ref "Array" pl] } =
      (.ok (.ref "Array" sF.heap.length),
        { env := E1, out := sF.out, heap := sF.heap ++ [.arr vs], frames := st.frames }) := by
    rw [MapWithIndexState.Code.«doubled_log_eq»]
    have hz : (["xs", "log"].zip [Value.ref "Array" pa, Value.ref "Array" pl]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [MapWithIndexState.Code.«doubled_log», RubyM.bind_run, var_run, bindO_ok]
    rw [hz, hx1]
    erw [hmap]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    exact hcb
  have hlen' : vs.length = xs.length := by simpa [ys] using hlen
  rw [hlen', List.take_of_length_le (Nat.le_refl _)] at hvs
  rw [hlen'] at hlF
  subst hvs
  refine ⟨sF.heap.length, _, table_call (m := MapWithIndexState.«doubled_log») rfl rfl hb, by simp [arrGet], ?_,
    by simpa using hoF⟩
  simpa using arrGet_append_list hlF _

end SpinelSem.Specs.MapWithIndexState
