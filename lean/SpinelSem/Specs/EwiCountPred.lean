import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiCountPred
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.EnumrTwoCountLemmas
import SpinelSem.EnumrTwoPredLemmas

/-!
# tests/programs/ewi_count_pred.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiCountPred.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiCountPred.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiCountPred.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiCountPred

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_count_pred.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiCountPred.program =
      { stdout := "3\n0\n3\n0\ntrue\nfalse\nfalse\ntrue\nfalse\ntrue\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewi_count_pred.rb のメソッド表。 -/
def ecpMs : Methods := [EwiCountPred.«ewi_count_pos», EwiCountPred.«ewi_count_fixed», EwiCountPred.«ewi_any_fixed»,
  EwiCountPred.«ewi_all_pos», EwiCountPred.«ewi_none_fixed»]

theorem ecpMs_free : EnumrFree ecpMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ecpMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#any?&", "Enumerator#all?&", "Enumerator#none?&",
      "Array#each_with_index"]) : NoDef ecpMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `ewiR` の値は、`i` 番目の要素と添字の組 `[ys[i], i]`。 -/
theorem ewiR_get {ys : List Value} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : ewiR ys lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ hi : i < ys.length, x0 = ys[i] ∧ x1 = .int i := by
  obtain ⟨q, hq, -, hi, hg⟩ := hR
  cases hq
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  exact ⟨hi, hg.1, hg.2⟩

/-!
### 要素だけを受けるブロックの `count`

`ewi_count_pos(xs)` は `xs.each_with_index.count { |x| x > 0 }`。each_with_index の Enumerator の `count` は、要素と添字の2つの値を
分けてブロックに渡し（`enumr_count_two`）、引数が1つのブロックは要素だけを受ける。
-/

/-- **`ewi_count_pos` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_count_pos(xs)` は正の要素の数を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem ewi_count_pos_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table ecpMs (k + 8) "ewi_count_pos" [.ref "Array" pa] c st =
      (.ok (.int (xs.countP (· > 0))), st') ∧ st'.out = st.out := by
  let T := table ecpMs (k + 7)
  have hb : ∃ S2, denote T EwiCountPred.«ewi_count_pos».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (xs.countP (· > 0))), S2) ∧ S2.out = st.out := by
    rw [EwiCountPred.Code.«ewi_count_pos_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EwiCountPred.Code.«ewi_count_pos», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := ecpMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecpMs_free (ecpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (xs.take i).countP (· > 0)
    have hpack := arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
      (ys := xs.map Value.int) ecpMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := n0) (h := H1)
      (ecpMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (by simpa using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, lit_run (fits_zero' c.mode), bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, hfr, List.lookup]
        · rw [hm, List.take_add_one, List.getElem?_eq_getElem hi', List.countP_append]
          by_cases hx : xs[i] > 0 <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm]; simp
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiCountPred.«ewi_count_pos») rfl rfl hb, ho⟩

/-- **`ewi_count_fixed` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_count_fixed(xs)` は添字と等しい要素の数を返す（ブロックは要素と添字を受ける）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem ewi_count_fixed_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table ecpMs (k + 8) "ewi_count_fixed" [.ref "Array" pa] c st =
      (.ok (.int ((List.range xs.length).countP (fun j => xs.getD j 0 = (j : Int)))), st') ∧ st'.out = st.out := by
  let T := table ecpMs (k + 7)
  have hb : ∃ S2, denote T EwiCountPred.«ewi_count_fixed».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int ((List.range xs.length).countP (fun j => xs.getD j 0 = (j : Int)))), S2) ∧ S2.out = st.out := by
    rw [EwiCountPred.Code.«ewi_count_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EwiCountPred.Code.«ewi_count_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := ecpMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecpMs_free (ecpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (List.range i).countP (fun j => xs.getD j 0 = (j : Int))
    have hpack := arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
      (ys := xs.map Value.int) ecpMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := n0) (h := H1)
      (ecpMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (by simpa using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_eq]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, hfr, List.lookup]
        · rw [hm, List.range_succ, List.countP_append]
          by_cases hx : xs[i] = (i : Int) <;> simp [hx, List.getElem?_eq_getElem hi'])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm]; simp
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiCountPred.«ewi_count_fixed») rfl rfl hb, ho⟩

/-- **`ewi_any_fixed` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_any_fixed(xs)` は添字と等しい要素があれば true、なければ false を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_any_fixed_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ b st', table ecpMs (k + 8) "ewi_any_fixed" [.ref "Array" pa] c st = (.ok (.bool b), st') ∧ st'.out = st.out ∧
      (b = true ↔ ∃ j, ∃ hj : j < xs.length, xs[j] = j) := by
  let T := table ecpMs (k + 7)
  have hb : ∃ b S2, denote T EwiCountPred.«ewi_any_fixed».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.bool b), S2) ∧ S2.out = st.out ∧
        (b = true ↔ ∃ j, ∃ hj : j < xs.length, xs[j] = j) := by
    rw [EwiCountPred.Code.«ewi_any_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EwiCountPred.Code.«ewi_any_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := ecpMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecpMs_free (ecpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∀ j (hj : j < i) (hjx : j < xs.length), xs[j] ≠ j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ j, ∃ hj : j < xs.length, xs[j] = j
    have hpack := arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
      (ys := xs.map Value.int) ecpMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_two (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ecpMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s t h => h) (fun s e h => h) ⟨rfl, rfl, by intro j hj; omega⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_eq]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht; exact ⟨i, hi', ht⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht
          intro j hj hjx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj hjx
          · exact ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, ho, hfr, hT⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro j hj; exact hJn j (by simpa using hj) hj
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simpa using hT
    · exact hF.elim
  obtain ⟨b, S2, hb, ho, hiff⟩ := hb
  exact ⟨b, _, table_call (m := EwiCountPred.«ewi_any_fixed») rfl rfl hb, ho, hiff⟩

/-- **`ewi_none_fixed` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_none_fixed(xs)` は添字と等しい要素がなければ true、あれば false を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_none_fixed_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ b st', table ecpMs (k + 8) "ewi_none_fixed" [.ref "Array" pa] c st = (.ok (.bool b), st') ∧ st'.out = st.out ∧
      (b = true ↔ ∀ j (hj : j < xs.length), xs[j] ≠ j) := by
  let T := table ecpMs (k + 7)
  have hb : ∃ b S2, denote T EwiCountPred.«ewi_none_fixed».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.bool b), S2) ∧ S2.out = st.out ∧
        (b = true ↔ ∀ j (hj : j < xs.length), xs[j] ≠ j) := by
    rw [EwiCountPred.Code.«ewi_none_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EwiCountPred.Code.«ewi_none_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := ecpMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecpMs_free (ecpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∀ j (hj : j < i) (hjx : j < xs.length), xs[j] ≠ j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ j, ∃ hj : j < xs.length, xs[j] = j
    have hpack := arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
      (ys := xs.map Value.int) ecpMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_two (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (ecpMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s t h => h) (fun s e h => h) ⟨rfl, rfl, by intro j hj; omega⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_eq]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht; exact ⟨i, hi', ht⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht
          intro j hj hjx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj hjx
          · exact ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, ho, hfr, hT⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simp only [true_iff]
      intro j hj; exact hJn j (by simpa using hj) hj
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      obtain ⟨j, hj, hx⟩ := hT
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact fun h => h j hj hx
    · exact hF.elim
  obtain ⟨b, S2, hb, ho, hiff⟩ := hb
  exact ⟨b, _, table_call (m := EwiCountPred.«ewi_none_fixed») rfl rfl hb, ho, hiff⟩

/-- **`ewi_all_pos` の仕様**: 番地 `pa` の配列 `xs` について、`ewi_all_pos(xs)` は要素がどれも正なら true、そうでなければ false を返す（ブロックは要素だけを受ける）。 出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_all_pos_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ b st', table ecpMs (k + 8) "ewi_all_pos" [.ref "Array" pa] c st = (.ok (.bool b), st') ∧ st'.out = st.out ∧
      (b = true ↔ ∀ j (hj : j < xs.length), xs[j] > 0) := by
  let T := table ecpMs (k + 7)
  have hb : ∃ b S2, denote T EwiCountPred.«ewi_all_pos».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.bool b), S2) ∧ S2.out = st.out ∧
        (b = true ↔ ∀ j (hj : j < xs.length), xs[j] > 0) := by
    rw [EwiCountPred.Code.«ewi_all_pos_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EwiCountPred.Code.«ewi_all_pos», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := ecpMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecpMs_free (ecpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∀ j (hj : j < i) (hjx : j < xs.length), xs[j] > 0
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ j, ∃ hj : j < xs.length, ¬ xs[j] > 0
    have hpack := arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
      (ys := xs.map Value.int) ecpMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_two (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (ecpMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s t h => h) (fun s e h => h) ⟨rfl, rfl, by intro j hj; omega⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht; exact ⟨i, hi', ht⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq, decide_eq_false_iff_not] at ht
          intro j hj hjx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj hjx
          · exact ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, ho, hfr, hT⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simp only [true_iff]
      intro j hj; exact hJn j (by simpa using hj) hj
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      obtain ⟨j, hj, hx⟩ := hT
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact fun h => hx (h j hj)
    · exact hF.elim
  obtain ⟨b, S2, hb, ho, hiff⟩ := hb
  exact ⟨b, _, table_call (m := EwiCountPred.«ewi_all_pos») rfl rfl hb, ho, hiff⟩

end SpinelSem.Specs.EwiCountPred
