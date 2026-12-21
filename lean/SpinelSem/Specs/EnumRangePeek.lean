import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumRangePeek
import SpinelSem.EnumPeekLemmas

/-!
# tests/programs/enum_range_peek.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumRangePeek.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumRangePeek.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumRangePeek.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumRangePeek

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_range_peek.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumRangePeek.program =
      { stdout := "20\n0\n-10\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### `next`・`peek`・`rewind` の一般の仕様から

`twice_sum` は `(lo..hi).each` で作った Enumerator を、1周目は `peek` で足してから `next` で進め、`rewind` で巻き戻し、
2周目は `next` で足す。`range_each_enumr`、`enum_peek`・`enum_next_peeked`・`enum_peek_end`（1周目）、`enum_rewind`（終わった
Enumerator を戻す）、`enum_next`・`enum_next_end`（2周目）、`loop_stops` を組み合わせて、どんな Range でも要素の和の2倍を返すことを示す。
-/

/-- enum_range_peek.rb のメソッド表。 -/
def erMs : Methods := [EnumRangePeek.«twice_sum»]

theorem erMs_free : EnumrFree erMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem erMs_loop : NoDef erMs "%loop&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem erMs_rewind : NoDef erMs "Enumerator#rewind" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem erMs_range : NoDef erMs "Range#each" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- Range `lo..hi` の要素（Integer の列）。 -/
def rv (lo hi : Int) : List Int := (List.range (rangeLen lo hi false)).map (fun i : Nat => lo + (i : Int))

theorem rv_length (lo hi : Int) : (rv lo hi).length = rangeLen lo hi false := by simp [rv]

theorem rv_take_succ (lo hi : Int) {i : Nat} (h : i < rangeLen lo hi false) :
    ((rv lo hi).take (i + 1)).sum = ((rv lo hi).take i).sum + (lo + i) := by
  have hl : i < (rv lo hi).length := by rw [rv_length]; exact h
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.sum_append, List.sum_singleton]
  simp [rv]

theorem rv_take_len (lo hi : Int) : (rv lo hi).take (rangeLen lo hi false) = rv lo hi := by
  rw [← rv_length]; exact List.take_length

/-- **`twice_sum` の仕様**: どんな Range `lo..hi` でも、Enumerator で2周して足した結果は要素の和の2倍。出力は変えない。
前提は、途中の和が整数のモードに収まること、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem twice_sum_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807)
    (hfit : ∀ i, i ≤ rangeLen lo hi false →
      Fits c.mode ((rv lo hi).take i).sum ∧ Fits c.mode ((rv lo hi).sum + ((rv lo hi).take i).sum)) :
    ∃ st', table erMs (k + 5) "twice_sum" [.int lo, .int hi] c st = (.ok (.int (2 * (rv lo hi).sum)), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo hi false
  let R : Value := .range lo hi false
  have hm' : c.mode = .cruby ∨ (rangeVals lo hi false).length < 9223372036854775807 := by simpa using hm
  have hfits := fits_of_hm hm'
  let T := table erMs (k + 4)
  let S0 : St := { st with env := [("lo", .int lo), ("hi", .int hi)] }
  obtain ⟨fs, heach, hE0⟩ := range_each_enumr (ms := erMs) (k := k + 2) (lo := lo) (up := hi) (x := false) (c := c) (st := S0)
    erMs_free erMs_range
  let n0 := st.heap.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" n0) f [] c s =
      table erMs (k + 1 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" n0] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  have hsrc : ∀ h i pk, EnumSt h n0 R (.sym "each") .nil i pk →
      PackSeq erMs c h n0 (rangeVals lo hi false) ∧ NextOkNil erMs h n0 := fun h i pk hE =>
    range_enum_src erMs_free hE.obj hfuel
  -- 1周目: t += e.peek; e.next
  let BODY1 : RubyM Value := do
    let _ ← assign "t" (← binop .add (← var "t") (← dispatch T (← var "e") "peek" []))
    dispatch T (← var "e") "next" []
  let I1 : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    s.env.lookup "t" = .int ((rv lo hi).take n).sum ∧ EnumSt s.heap n0 R (.sym "each") .nil n none
  let Q1 : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    s.env.lookup "t" = .int (rv lo hi).sum ∧ EnumDone s.heap n0 R (.sym "each") .nil
  have hstep1 : ∀ n s, I1 n s → s.frames = S0.frames →
      (∃ v s', BODY1 c s = (.ok v, s') ∧ s'.frames = S0.frames ∧ I1 (n + 1) { s' with env := restoreVars s.env [] s'.env }) ∨
      (∃ m r s', BODY1 c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = S0.frames ∧
        Q1 { s' with env := restoreVars s.env [] s'.env, frames := S0.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE⟩ hsf
    obtain ⟨hpack, hok⟩ := hsrc _ _ _ hE
    by_cases hlt : n < L
    · left
      have hlt' : n < (rangeVals lo hi false).length := by simpa using hlt
      obtain ⟨s1, hpeek, he1, ho1, hf1, hE1, -, -⟩ := enum_peek (k := k + 1) erMs_free hE hpack hok hlt' hm'
      have hadd : Fits c.mode (((rv lo hi).take n).sum + (lo + n)) := by
        have := (hfit (n + 1) (by omega)).1; rwa [rv_take_succ lo hi hlt] at this
      let s1' : St := { s1 with env := s1.env.set "t" (.int (((rv lo hi).take n).sum + (lo + n))) }
      have hE1' : EnumSt s1'.heap n0 R (.sym "each") .nil n (some (.int (lo + n))) := by
        simpa using hE1
      have hfi : Fits c.mode ((n : Int) + 1) := by have := hfits (n + 1) (by simp; omega); simpa using this
      obtain ⟨s2, hnext, he2, ho2, hf2, hE2, -, -⟩ := enum_next_peeked (k := k + 1) erMs_free hE1'
        (hsrc _ _ _ hE1').2 hfi
      refine ⟨.int (lo + n), s2, ?_, by simp [hf2, s1', hf1, hsf], ?_⟩
      · have he1' : s1.env.lookup "e" = .ref "Enumerator" n0 := by rw [he1]; exact hse
        have hpeek' : dispatch T (.ref "Enumerator" n0) "peek" [] c s = (.ok (.int (lo + n)), s1) := by
          rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hpeek
        have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s1' = (.ok (.int (lo + n)), s2) := by
          rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hnext
        simp only [BODY1, RubyM.bind_run, var_run, bindO_ok, hse, hpeek', hst]
        simp only [binop, binopO, evalBinOp_add hadd, liftE, bindO_ok, assign_run]
        simp [s1', Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), he1'] at hnext' ⊢
        exact hnext'
      · refine ⟨by omega, by simp [ho2, s1', ho1, hso], ?_, ?_, by simpa using hE2⟩
        · simp [restoreVars, he2, s1', Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), he1, hse]
        · simp [restoreVars, he2, s1', Env.lookup_set_self, rv_take_succ lo hi hlt]
    · right
      have hle : (rangeVals lo hi false).length ≤ n := by simp; omega
      obtain ⟨res, s1, hpeek, he1, ho1, hf1, hD1, -, -, -⟩ := enum_peek_end (k := k + 1) erMs_free hE hpack hok hle hm'
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · have hpeek' : dispatch T (.ref "Enumerator" n0) "peek" [] c s =
            (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
          rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hpeek
        simp only [BODY1, RubyM.bind_run, var_run, bindO_ok, hse, hpeek', hst]
        rfl
      · have hnl : n = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], by simp [restoreVars, he1, hse], ?_, hD1⟩
        simp [restoreVars, he1, hst, L, rv_take_len]
  have hz0 : Fits c.mode 0 := fits_zero' _
  let H1 : Heap := st.heap ++ [.fields fs]
  let E2 : Env := Env.set (Env.set [("lo", Value.int lo), ("hi", Value.int hi)] "e" (Value.ref "Enumerator" n0)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hI0 : I1 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide),
    Env.lookup_set_self], by simp [S2, E2, Env.lookup_set_self], hE0⟩
  obtain ⟨sF1, hloop1, hQo1, hQe1, hQt1, hD1⟩ := loop_stops (ms := erMs) (k := k + 3) (ls := []) (body := BODY1) (c := c)
    (st := S2) erMs_loop I1 Q1 (fun n s hI => by have := hI.1; omega) hI0 hstep1
  -- rewind
  obtain ⟨s3, hrew, he3, ho3, hf3, hE3, -, -⟩ := enum_rewind (k := k + 3) (c := c) (st := sF1) erMs_rewind hD1.obj ⟨rfl, rfl⟩
  have hrew' : dispatch T (.ref "Enumerator" n0) "rewind" [] c sF1 = (.ok (.ref "Enumerator" n0), s3) := by
    rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hrew
  -- 2周目: t += e.next
  let BODY2 : RubyM Value := do
    assign "t" (← binop .add (← var "t") (← dispatch T (← var "e") "next" []))
  let I2 : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    s.env.lookup "t" = .int ((rv lo hi).sum + ((rv lo hi).take n).sum) ∧ EnumSt s.heap n0 R (.sym "each") .nil n none
  let Q2 : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int ((rv lo hi).sum + (rv lo hi).sum)
  have hstep2 : ∀ n s, I2 n s → s.frames = s3.frames →
      (∃ v s', BODY2 c s = (.ok v, s') ∧ s'.frames = s3.frames ∧ I2 (n + 1) { s' with env := restoreVars s.env [] s'.env }) ∨
      (∃ m r s', BODY2 c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = s3.frames ∧
        Q2 { s' with env := restoreVars s.env [] s'.env, frames := s3.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE⟩ hsf
    obtain ⟨hpack, hok⟩ := hsrc _ _ _ hE
    by_cases hlt : n < L
    · left
      have hlt' : n < (rangeVals lo hi false).length := by simpa using hlt
      obtain ⟨s1, hnext, he1, ho1, hf1, hE1, -, -⟩ := enum_next (k := k + 1) erMs_free hE hpack hok hlt' hm'
      have hadd : Fits c.mode ((rv lo hi).sum + ((rv lo hi).take n).sum + (lo + n)) := by
        have := (hfit (n + 1) (by omega)).2; rwa [rv_take_succ lo hi hlt, ← Int.add_assoc] at this
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s = (.ok (.int (lo + n)), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      refine ⟨.int ((rv lo hi).sum + ((rv lo hi).take n).sum + (lo + n)),
        { s1 with env := s1.env.set "t" (.int ((rv lo hi).sum + ((rv lo hi).take n).sum + (lo + n))) }, ?_, ?_, ?_⟩
      · simp only [BODY2, RubyM.bind_run, var_run, bindO_ok, hse, hnext', hst]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, rv_take_succ lo hi hlt, Int.add_assoc]
    · right
      have hle : (rangeVals lo hi false).length ≤ n := by simp; omega
      obtain ⟨res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ := enum_next_end (k := k + 1) erMs_free hE hpack hok hle hm'
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hnext
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY2, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · have hnl : n = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hst, L, rv_take_len]
  have hI20 : I2 0 s3 := ⟨Nat.zero_le _, by rw [ho3]; exact hQo1, by rw [he3]; exact hQe1,
    by rw [he3, hQt1]; simp, hE3⟩
  obtain ⟨sF2, hloop2, hQo2, hQt2⟩ := loop_stops (ms := erMs) (k := k + 3) (ls := []) (body := BODY2) (c := c)
    (st := s3) erMs_loop I2 Q2 (fun n s hI => by have := hI.1; omega) hI20 hstep2
  have hb : denote T EnumRangePeek.«twice_sum».body c { st with env := ["lo", "hi"].zip [Value.int lo, Value.int hi] } =
      (.ok (.int (2 * (rv lo hi).sum)), sF2) := by
    rw [EnumRangePeek.Code.«twice_sum_eq»]
    have heach' : dispatch T (Value.range lo hi false) "each" [] c
        { env := [("lo", Value.int lo), ("hi", Value.int hi)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := [("lo", Value.int lo), ("hi", Value.int hi)], out := st.out, heap := H1, frames := st.frames }) := heach
    have hz : (["lo", "hi"].zip [Value.int lo, Value.int hi]) = [("lo", Value.int lo), ("hi", Value.int hi)] := rfl
    have hx1 : Env.lookup [("lo", Value.int lo), ("hi", Value.int hi)] "lo" = Value.int lo := rfl
    have hx2 : Env.lookup [("lo", Value.int lo), ("hi", Value.int hi)] "hi" = Value.int hi := rfl
    simp only [EnumRangePeek.Code.«twice_sum», RubyM.bind_run, var_run, bindO_ok, assign_run, lit_run hz0]
    rw [hz, hx1, hx2]
    simp only [rangeM_run, bindO_ok]
    rw [heach']
    simp only [bindO_ok]
    have hloop1' : callBlockM T "%loop" [] (blockM [] [] BODY1) c S2 = (.ok .nil, sF1) := hloop1
    rw [hloop1']
    simp only [bindO_ok, hQe1]
    rw [hrew']
    simp only [bindO_ok]
    have hloop2' : callBlockM T "%loop" [] (blockM [] [] BODY2) c s3 = (.ok .nil, sF2) := hloop2
    rw [hloop2']
    simp [hQt2]
    omega
  exact ⟨_, table_call (m := EnumRangePeek.«twice_sum») rfl rfl hb, by simp [hQo2]⟩

end SpinelSem.Specs.EnumRangePeek
