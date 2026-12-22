import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumrTwoApply
import SpinelSem.WiSelfLemmas
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.EnumrTwoUniqLemmas

/-!
# tests/programs/enumr_two_apply.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumrTwoApply.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumrTwoApply.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumrTwoApply.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumrTwoApply

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumr_two_apply.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumrTwoApply.program =
      { stdout := "3\n0\ntrue\nfalse\n3\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- enumr_two_apply.rb のメソッド表。 -/
def etaMs : Methods := [EnumrTwoApply.«wi_count_fixed», EnumrTwoApply.«wi_any_fixed», EnumrTwoApply.«range_ewi_count»]

theorem etaMs_free : EnumrFree etaMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem etaMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#any?&", "Enumerator#with_index&", "Enumerator#with_index",
      "Range#each_with_index"]) : NoDef etaMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `wiR (seqR ys)` の値は、`i` 番目の要素と添字の組 `[ys[i], off + i]`。 -/
theorem wiR_seq_get {ys : List Value} {off : Int} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : wiR (seqR ys) off lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ hi : i < ys.length, x0 = ys[i] ∧ x1 = .int (off + i) := by
  obtain ⟨q, x, hq, -, hg, hi, rfl⟩ := hR
  cases hq
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  exact ⟨hi, hg.1, hg.2⟩

/-!
### 配列の `each` の `with_index(off)` の Enumerator の `count`・`any?`

`wi_count_fixed(xs, o)` は `xs.each.with_index(o).count { |x, i| x == i }`。`with_index(o)` の Enumerator の `%each_pack` は
`i` 番目に組 `[xs[i], o + i]` を渡す（`arr_wi_chunkStopsE`）ので、`enumr_count_two` に重ねると、添字を `o` から数えた位置で
要素と添字が等しいものの数になる。`any?` は `enumr_pred_two`。
-/

/-- **`wi_count_fixed` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `o` について、`wi_count_fixed(xs, o)` は `xs[j] = o + j` となる
位置 `j` の数を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、添字と数が整数のモードに収まること。 -/
theorem wi_count_fixed_call (k pa : Nat) (xs : List Int) (o : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hoff : ∀ j : Nat, j ≤ xs.length → Fits c.mode (o + j))
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table etaMs (k + 8) "wi_count_fixed" [.ref "Array" pa, .int o] c st =
      (.ok (.int ((List.range xs.length).countP (fun j => xs.getD j 0 = o + j))), st') ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  let T := table etaMs (k + 7)
  have hb : ∃ S2, denote T EnumrTwoApply.«wi_count_fixed».body c
        { st with env := ["xs", "o"].zip [Value.ref "Array" pa, .int o] } =
        (.ok (.int ((List.range xs.length).countP (fun j => xs.getD j 0 = o + j))), S2) ∧ S2.out = st.out := by
    rw [EnumrTwoApply.Code.«wi_count_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("o", Value.int o)]
    simp only [EnumrTwoApply.Code.«wi_count_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("o", Value.int o)] : Env) = E0 from rfl, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := etaMs) (k := k + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) etaMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := etaMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) etaMs_free (etaMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [heach]
    simp only [bindO_ok]
    have hlo : List.lookup "o" E0 = some (.int o) := rfl
    simp only [hlo]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (List.range i).countP (fun j => xs.getD j 0 = o + j)
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    have hpack := arr_wi_chunkStopsE (W := fun _ => False) (k := k + 2) (a := w) (b := n0) (off := o) (c := c) (h := H2)
      etaMs_free (etaMs_nodef _ (by simp)) id hH2a (by simpa [hyl] using hfuel) (fun j hj => hoff j (by simpa [hyl] using hj))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := w) (h := H2)
      (etaMs_nodef _ (by simp)) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, fsA, hfA2, hrA, hmA⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (by simpa [hyl] using hfit)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := wiR_seq_get hR hp
        have hi' : i < xs.length := by simpa [hyl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, ys]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_eq]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [hm, List.range_succ, List.countP_append]
          by_cases hx : xs[i] = o + (i : Int) <;> simp [hx, List.getElem?_eq_getElem hi'])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm]; simp [hyl]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrTwoApply.«wi_count_fixed») rfl rfl hb, ho⟩

/-- **`wi_any_fixed` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `o` について、`wi_any_fixed(xs, o)` は `xs[j] = o + j` となる位置 `j` が
あれば true、なければ false を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、添字が整数のモードに収まること。 -/
theorem wi_any_fixed_call (k pa : Nat) (xs : List Int) (o : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hoff : ∀ j : Nat, j ≤ xs.length → Fits c.mode (o + j)) :
    ∃ b st', table etaMs (k + 8) "wi_any_fixed" [.ref "Array" pa, .int o] c st = (.ok (.bool b), st') ∧ st'.out = st.out ∧
      (b = true ↔ ∃ j, ∃ hj : j < xs.length, xs[j] = o + j) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  let T := table etaMs (k + 7)
  have hb : ∃ b S2, denote T EnumrTwoApply.«wi_any_fixed».body c
        { st with env := ["xs", "o"].zip [Value.ref "Array" pa, .int o] } = (.ok (.bool b), S2) ∧ S2.out = st.out ∧
        (b = true ↔ ∃ j, ∃ hj : j < xs.length, xs[j] = o + j) := by
    rw [EnumrTwoApply.Code.«wi_any_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("o", Value.int o)]
    simp only [EnumrTwoApply.Code.«wi_any_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("o", Value.int o)] : Env) = E0 from rfl, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := etaMs) (k := k + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) etaMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := etaMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) etaMs_free (etaMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [heach]
    simp only [bindO_ok]
    have hlo : List.lookup "o" E0 = some (.int o) := rfl
    simp only [hlo]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j (hj : j < i) (hjx : j < xs.length), xs[j] ≠ o + j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ j, ∃ hj : j < xs.length, xs[j] = o + j
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    have hpack := arr_wi_chunkStopsE (W := fun _ => False) (k := k + 2) (a := w) (b := n0) (off := o) (c := c) (h := H2)
      etaMs_free (etaMs_nodef _ (by simp)) id hH2a (by simpa [hyl] using hfuel) (fun j hj => hoff j (by simpa [hyl] using hj))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_two (k := k + 2) (a := w) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (etaMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, fsA, hfA2, hrA, hmA⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s t h => h) (fun s e h => h) ⟨rfl, rfl, by intro j hj; omega⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := wiR_seq_get hR hp
        have hi' : i < xs.length := by simpa [hyl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, ys]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_eq]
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
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro j hj; exact hJn j (by simpa [hyl] using hj) hj
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      simpa using hT
    · exact hF.elim
  obtain ⟨b, S2, hb, ho, hiff⟩ := hb
  exact ⟨b, _, table_call (m := EnumrTwoApply.«wi_any_fixed») rfl rfl hb, ho, hiff⟩

/-!
### Range を元にした each_with_index の Enumerator の `count`

`range_ewi_count(lo, up, k)` は `(lo..up).each_with_index.count { |x, i| x > k }`。Range の each_with_index の Enumerator の
`%each_pack`（`range_ewi_pack_stopsE`）を `enumr_count_two` に重ねる。
-/

/-- **`range_ewi_count` の仕様**: Range `lo..up` と整数 `t` について、`range_ewi_count(lo, up, t)` は `t` より大きい要素の数を返す。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem range_ewi_count_call (k : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table etaMs (k + 8) "range_ewi_count" [.int lo, .int up, .int t] c st =
      (.ok (.int ((rangeInts lo up).countP (· > t))), st') ∧ st'.out = st.out := by
  let xs := rangeInts lo up
  have hxl : xs.length = rangeLen lo up false := by simp [xs, rangeInts]
  let T := table etaMs (k + 7)
  have hb : ∃ S2, denote T EnumrTwoApply.«range_ewi_count».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int t] } =
        (.ok (.int (xs.countP (· > t))), S2) ∧ S2.out = st.out := by
    rw [EnumrTwoApply.Code.«range_ewi_count_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)]
    simp only [EnumrTwoApply.Code.«range_ewi_count», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)] : Env) = E0 from rfl, hlo, hup,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := etaMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) etaMs_free (etaMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (xs.take i).countP (· > t)
    have hpack := range_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (p := H1.length) (c := c) (h := H1)
      etaMs_free id hA.obj hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_two (k := k + 2) (a := n0) (h := H1)
      (etaMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (by simpa using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s t h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa [hxl] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
          show ("k" == "i") = false by decide, show ("k" == "x") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        have hk : List.lookup "k" (List.filter (fun a => a.fst != "i" && a.fst != "x") E0) = some (.int t) := rfl
        simp only [hk, evalBinOp_gt]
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
  exact ⟨_, table_call (m := EnumrTwoApply.«range_ewi_count») rfl rfl hb, ho⟩

end SpinelSem.Specs.EnumrTwoApply
