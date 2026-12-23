import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwoTwoApply
import SpinelSem.EwoPackStopsLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.EnumrTwoUniqLemmas

/-!
# tests/programs/ewo_two_apply.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwoTwoApply.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwoTwoApply.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwoTwoApply.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwoTwoApply

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewo_two_apply.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwoTwoApply.program =
      { stdout := "2\n0\ntrue\nfalse\n3\n0\n[3, -4, 4]\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- ewo_two_apply.rb のメソッド表。 -/
def ewoMs : Methods := [EwoTwoApply.«ewo_count_over», EwoTwoApply.«ewo_any_eq», EwoTwoApply.«range_ewo_count»,
  EwoTwoApply.«ewo_div»]

theorem ewoMs_free : EnumrFree ewoMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ewoMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#any?&", "Enumerator#map&", "Array#each_with_object",
      "Range#each_with_object"]) : NoDef ewoMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `ewoR` の値は、`i` 番目の要素と memo の組 `[ys[i], g]`。 -/
theorem ewoR_get {ys : List Value} {g : Value} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : ewoR ys g lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ hi : i < ys.length, x0 = ys[i] ∧ x1 = g := by
  obtain ⟨q, hq, -, hi, hg⟩ := hR
  cases hq
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  exact ⟨hi, hg.1, hg.2⟩

/-!
### 配列の `each_with_object(k)` の Enumerator の `count`

`ewo_count_over(xs, k)` は `xs.each_with_object(k).count { |x, m| x > m }`。`each_with_object(k)` の Enumerator の `%each_pack` は
`i` 番目に組 `[xs[i], k]` を渡す（`arr_ewo_pack_stopsE`）ので、`enumr_count_two` に重ねると `k` より大きい要素の数になる。
-/

/-- **`ewo_count_over` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `t` について、`ewo_count_over(xs, t)` は `t` より大きい要素の数を
返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem ewo_count_over_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table ewoMs (k + 8) "ewo_count_over" [.ref "Array" pa, .int t] c st =
      (.ok (.int (xs.countP (· > t))), st') ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  let T := table ewoMs (k + 7)
  have hb : ∃ S2, denote T EwoTwoApply.«ewo_count_over».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int t] } =
        (.ok (.int (xs.countP (· > t))), S2) ∧ S2.out = st.out := by
    rw [EwoTwoApply.Code.«ewo_count_over_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int t)]
    simp only [EwoTwoApply.Code.«ewo_count_over», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ewoMs) (k := k + 5) (b := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) ewoMs_free (ewoMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (xs.take i).countP (· > t)
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    have hpack := arr_ewo_pack_stopsE (W := fun _ => False) (k := k + 4) (a := n0) (b := pa) (lo := H1.length) (c := c)
      (h := H1) ewoMs_free id id hA.obj hH1a (by simpa [hyl] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := n0) (h := H1)
      (ewoMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (by simpa [hyl] using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa [hyl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, ys]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [hm, List.take_add_one, List.getElem?_eq_getElem hi', List.countP_append]
          by_cases hx : xs[i] > t <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm, List.take_of_length_le (by simp [ys])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwoTwoApply.«ewo_count_over») rfl rfl hb, ho⟩

/-- **`ewo_any_eq` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `t` について、`ewo_any_eq(xs, t)` は `t` と等しい要素があれば true、
なければ false を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewo_any_eq_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ b st', table ewoMs (k + 8) "ewo_any_eq" [.ref "Array" pa, .int t] c st = (.ok (.bool b), st') ∧ st'.out = st.out ∧
      (b = true ↔ t ∈ xs) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  let T := table ewoMs (k + 7)
  have hb : ∃ b S2, denote T EwoTwoApply.«ewo_any_eq».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int t] } = (.ok (.bool b), S2) ∧ S2.out = st.out ∧
        (b = true ↔ ∃ j, ∃ hj : j < xs.length, xs[j] = t) := by
    rw [EwoTwoApply.Code.«ewo_any_eq_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int t)]
    simp only [EwoTwoApply.Code.«ewo_any_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ewoMs) (k := k + 5) (b := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) ewoMs_free (ewoMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j (hj : j < i) (hjx : j < xs.length), xs[j] ≠ t
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ j, ∃ hj : j < xs.length, xs[j] = t
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    have hpack := arr_ewo_pack_stopsE (W := fun _ => False) (k := k + 4) (a := n0) (b := pa) (lo := H1.length) (c := c)
      (h := H1) ewoMs_free id id hA.obj hH1a (by simpa [hyl] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_two (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ewoMs_nodef _ (by simp [blockName])) hA.obj.valsTwo
      (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s t h => h) (fun s e h => h) ⟨rfl, rfl, by intro j hj; omega⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa [hyl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, ys]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_eq]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq] at ht; exact ⟨i, hi', ht⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_false_iff_not] at ht
          intro j hj hjx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hJ j hj hjx
          · exact ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, ho, hfr, hT⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro j hj; exact hJn j (by simpa [hyl] using hj) hj
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simpa using hT
    · exact hF.elim
  obtain ⟨b, S2, hb, ho, hiff⟩ := hb
  refine ⟨b, _, table_call (m := EwoTwoApply.«ewo_any_eq») rfl rfl hb, ho, hiff.trans ?_⟩
  simp [List.mem_iff_getElem]

/-!
### Range の `each_with_object(k)` の Enumerator の `count`

`range_ewo_count(lo, up, k)` は `(lo..up).each_with_object(k).count { |x, m| x > m }`。`range_ewo_pack_stopsE` を
`enumr_count_two` に重ねる。
-/

/-- **`range_ewo_count` の仕様**: Range `lo..up` と整数 `t` について、`range_ewo_count(lo, up, t)` は `t` より大きい要素の数を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem range_ewo_count_call (k : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table ewoMs (k + 8) "range_ewo_count" [.int lo, .int up, .int t] c st =
      (.ok (.int ((rangeInts lo up).countP (· > t))), st') ∧ st'.out = st.out := by
  let xs := rangeInts lo up
  have hxl : xs.length = rangeLen lo up false := by simp [xs, rangeInts]
  let T := table ewoMs (k + 7)
  have hb : ∃ S2, denote T EwoTwoApply.«range_ewo_count».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int t] } =
        (.ok (.int (xs.countP (· > t))), S2) ∧ S2.out = st.out := by
    rw [EwoTwoApply.Code.«range_ewo_count_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)]
    simp only [EwoTwoApply.Code.«range_ewo_count», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hk : E0.lookup "k" = .int t := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)] : Env) = E0 from rfl, hlo, hup, hk,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := ewoMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (g := .int t) (c := c) (st := { st with env := E0 }) ewoMs_free (ewoMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (xs.take i).countP (· > t)
    have hpack := range_ewo_pack_stopsE (W := fun _ => False) (k := k + 4) (p := H1.length) (c := c) (h := H1)
      ewoMs_free id hA.obj hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := n0) (h := H1)
      (ewoMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (by simpa using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa [hxl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [hm, List.take_add_one, List.getElem?_eq_getElem hi', List.countP_append]
          have hxi : xs[i] = lo + i := by simp [xs, rangeInts]
          by_cases hx : lo + (i : Int) > t <;> simp [hx, hxi, Value.truthy])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm, List.take_of_length_le (by simp [hxl])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwoTwoApply.«range_ewo_count») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(d)` の Enumerator の `map`（例外で抜ける）

`ewo_div(xs, d)` は `xs.each_with_object(d).map { |x, m| x / m }` を `rescue ZeroDivisionError` で囲む。`map` は値を2つ渡す
Enumerator の一般の仕様 `enumr_map_stopsE_two` に `arr_ewo_pack_stopsE` を重ねる。`d` が 0 なら最初の要素で ZeroDivisionError に
なって nil、そうでなければ（または配列が空なら）要素を `d` で割った商（小さいほうへ丸める）の新しい配列。
-/

/-- `rescue ZeroDivisionError` は ZeroDivisionError を捕まえる（ヒープによらない）。 -/
theorem zeroDiv_catches (heap : Heap) :
    rescueSelect heap "ZeroDivisionError" [{ classes := ["ZeroDivisionError"], var := none }] = some (0, none) := by
  have hc : (classAncestors "ZeroDivisionError").contains "ZeroDivisionError" = true := by decide
  have hr : (reservedClassNames.contains "ZeroDivisionError" || isExcClass "ZeroDivisionError") = true := by decide
  have h : ∀ n, (ancestorsH heap n "ZeroDivisionError").contains "ZeroDivisionError" = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  have h' := h heap.length
  simp only [List.contains] at h'
  simp [rescueSelect, RescueArm.catches, classAncestorsH]
  simpa using h'

/-- **`ewo_div` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `d` について、`d ≠ 0` か `xs` が空なら、`ewo_div(xs, d)` は各要素を `d` で
割った商（`Int.fdiv`）の新しい配列を返し、`d = 0` で `xs` が空でなければ nil を返す。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと、商が整数のモードに収まること。 -/
theorem ewo_div_call (k pa : Nat) (xs : List Int) (d : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ x ∈ xs, Fits c.mode (x.fdiv d)) :
    ∃ r st', table ewoMs (k + 8) "ewo_div" [.ref "Array" pa, .int d] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((d ≠ 0 ∨ xs = []) → ∃ p, r = .ref "Array" p ∧ arrGet st'.heap p = some (xs.map (fun x => .int (x.fdiv d)))) ∧
      (d = 0 → xs ≠ [] → r = .nil) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  let T := table ewoMs (k + 7)
  have hb : ∃ r S2, denote T EwoTwoApply.«ewo_div».body c
        { st with env := ["xs", "d"].zip [Value.ref "Array" pa, .int d] } = (.ok r, S2) ∧ S2.out = st.out ∧
        ((d ≠ 0 ∨ xs = []) → ∃ p, r = .ref "Array" p ∧ arrGet S2.heap p = some (xs.map (fun x => .int (x.fdiv d)))) ∧
        (d = 0 → xs ≠ [] → r = .nil) := by
    rw [EwoTwoApply.Code.«ewo_div_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("d", Value.int d)]
    simp only [EwoTwoApply.Code.«ewo_div», rescueM, RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("d", Value.int d)] : Env) = E0 from rfl, bindO_ok]
    have hld : List.lookup "d" E0 = some (.int d) := rfl
    simp only [hld]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := ewoMs) (k := k + 5) (b := pa) (g := .int d) (c := c)
      (st := { st with env := E0 }) ewoMs_free (ewoMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      vs = (xs.take i).map (fun x => .int (x.fdiv d)) ∧ (d = 0 → i = 0)
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "ZeroDivisionError" "divided by 0" rv) ∧ d = 0 ∧ xs ≠ [] ∧
      s.out = st.out ∧ s.frames = E0 :: st.frames
    have hpl := arrGet_lt ha
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack : ChunkStopsE (fun j => False ∨ j = H1.length)
        (fun y s => table ewoMs (k + 2 + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" n0]
          { c with blk := some y } s)
        (fun s => H1.length + 1 ≤ s.heap.length) (H1 ++ [.arr []]) ys.length
        (ewoR ys (.int d) (H1.length + 1)) :=
      arr_ewo_pack_stopsE (k := k + 4) ewoMs_free (by rw [hH1]; simp) (by rw [hH1]; simp only [false_or]; omega)
        (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa [hyl] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (ewoMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp)
      { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s t h => h) (fun i vs s o h => h) ⟨rfl, rfl, rfl, fun _ => rfl⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hvs, _⟩ _ _ hR
        obtain ⟨p, rfl, -, _hi, hp⟩ := hR
        have hi' : i < xs.length := by simpa [hyl] using hil
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        rw [hyi] at hp
        let Ex : Env := (E0.set "x" (.int xs[i])).set "m" (.int d)
        have hbind : bindParams E0 ["x", "m"] (yieldArgs ["x", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int xs[i] := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int d := by simp [Ex, E0, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        by_cases hd : d = 0
        · right
          subst hd
          simp [evalBinOp, intBinOp, liftE, excFix_exc, retToO, handleO, excO]
          refine ⟨_, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, fun E => ⟨⟨_, rfl⟩, rfl, List.ne_nil_of_length_pos (by omega), ho, ?_⟩⟩
          show restoreVars E0 ["x", "m"] Ex :: st.frames = E0 :: st.frames
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        · left
          rw [evalBinOp_div hd (hfit _ (List.getElem_mem hi'))]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
          · show restoreVars E0 ["x", "m"] Ex :: st.frames = E0 :: st.frames
            simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
          · refine ⟨?_, fun h => absurd h hd⟩
            rw [hvs, List.take_add_one, List.getElem?_eq_getElem hi']
            simp only [Option.toList, List.map_append, List.map_cons, List.map_nil])
    rw [hyl] at hcase
    rcases hcase with ⟨vs, rfl, -, -, hget, -, ho, hfr, hvs, hdz⟩ | ⟨cl, mm, rv, rfl, ⟨rv', hrv⟩, hd0, hne, ho, hfr⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [rescueO]
      refine ⟨_, _, rfl, ho, fun _ => ⟨_, rfl, ?_⟩, fun hd hne => ?_⟩
      · rw [hget, hvs, List.take_of_length_le (Nat.le_refl _)]
      · exact absurd (hdz hd) (by simpa using hne)
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hcb := callBlockO_exc (st := ⟨E0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp [pickM, E0, Env.lookup, List.lookup, zeroDiv_catches]
      refine ⟨_, _, ⟨rfl, rfl⟩, ho, fun h => ?_, fun _ _ => rfl⟩
      rcases h with h | h
      · exact absurd hd0 h
      · exact absurd h hne
  obtain ⟨r, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨r, _, table_call (m := EwoTwoApply.«ewo_div») rfl rfl hb, ho, h1, h2⟩

end SpinelSem.Specs.EwoTwoApply
