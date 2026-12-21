import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeEwiNext
import SpinelSem.EwiEnumLemmas
import SpinelSem.Specs.EnumWithIndex

/-!
# tests/programs/range_ewi_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeEwiNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeEwiNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeEwiNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeEwiNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_ewi_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeEwiNext.program =
      { stdout := "44\n0\n10\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### ブロックなしの `(a..b).each_with_index` の Enumerator の `next`

`range_isum` は `(a..b).each_with_index` の Enumerator を `next` で最後まで回し、組 `[x, i]` の積を足す。
ブロックなしの Range の `each_with_index` が Enumerator を作ること（`range_each_with_index_enumr`）、その Enumerator が `PackSeqR` を
満たすこと（`range_ewi_enum_src`）、ヒープが伸びてよい形の `next` の一般の仕様（`enum_next_r`・`enum_next_end_r`）と、`loop_stops` を
組み合わせる。配列の版（`Specs.EachWithIndexEnum.idx_sum_call`）と同じ形で、`i` 番目の要素は `a + i`。
-/

/-- range_ewi_next.rb のメソッド表。 -/
def rnMs : Methods := [RangeEwiNext.«range_isum»]

theorem rnMs_free : EnumrFree rnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rnMs_loop : NoDef rnMs "%loop&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem rnMs_ewi : NoDef rnMs "Range#each_with_index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `a` から始まる Range の先頭の `n` 個の「要素 × 添字」の和 `a * 0 + (a + 1) * 1 + ...`。 -/
def rpart (a : Int) (n : Nat) : Int := ((List.range n).map (fun i : Nat => (a + (i : Int)) * (i : Int))).sum

theorem rpart_succ (a : Int) (n : Nat) : rpart a (n + 1) = rpart a n + (a + (n : Int)) * (n : Int) := by
  simp [rpart, List.range_succ, List.sum_append]

/-- **`range_isum` の仕様**: どんな Integer `a`・`b` でも、`(a..b).each_with_index` の Enumerator を `next` で最後まで回して
`pair[0] * pair[1]` を足した結果は、`a * 0 + (a + 1) * 1 + ... + b * (b - a)`（`rpart a L`、`L` は Range の長さ）。出力は変えない。
前提は、Range の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）と、途中の積と和が整数のモードに
収まること。 -/
theorem range_isum_call (k : Nat) (a b : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen a b false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen a b false < 9223372036854775807)
    (hfit : ∀ n, n < rangeLen a b false → Fits c.mode ((a + (n : Int)) * (n : Int)) ∧ Fits c.mode (rpart a (n + 1))) :
    ∃ st', table rnMs (k + 6) "range_isum" [.int a, .int b] c st = (.ok (.int (rpart a (rangeLen a b false))), st') ∧
      st'.out = st.out := by
  let ys : List Value := rangeVals a b false
  let L := rangeLen a b false
  have hL : ys.length = L := by simp [ys, L]
  let T := table rnMs (k + 5)
  let S0 : St := { st with env := [("a", .int a), ("b", .int b)] }
  obtain ⟨fs1, hewi, hW0⟩ := range_each_with_index_enumr (ms := rnMs) (k := k + 3) (lo := a) (up := b) (x := false) (c := c)
    (st := S0) rnMs_free rnMs_ewi
  let w := st.heap.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" w) f [] c s =
      table rnMs (k + 2 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" w] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  let BODY : RubyM Value := do
    let _ ← assign "pair" (← dispatch T (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch T (← var "pair") "[]" [← lit 0])
      (← dispatch T (← var "pair") "[]" [← lit 1])))
  let I : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" w ∧
    s.env.lookup "t" = .int (rpart a n) ∧ EnumSt s.heap w (.range a b false) (.sym "each_with_index") .nil n none
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int (rpart a L)
  have hstep : ∀ n s, I n s → s.frames = S0.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = S0.frames ∧ I (n + 1) { s' with env := restoreVars s.env ["pair"] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = S0.frames ∧
        Q { s' with env := restoreVars s.env ["pair"] s'.env, frames := S0.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE⟩ hsf
    have hsrc := range_ewi_enum_src (c := c) rnMs_free hE.obj hfuel
    by_cases hlt : n < L
    · left
      obtain ⟨v, t, s1, hnext, hR, he1, ho1, hf1, hE1, hlen1, hq1⟩ :=
        enum_next_r (k := k + 2) rnMs_free hE hsrc.1 hsrc.2 (by simpa [L] using hlt) (by simpa [L] using hm)
      obtain ⟨p, rfl, hpl, hi, hpg⟩ := hR
      have hpw : p ≠ w := by have := fieldsGet_lt hE.choose_spec.1; simp only [w] at this ⊢; omega
      have hpg1 : arrGet s1.heap p = some [(rangeVals a b false)[n], .int n] := by
        rw [Specs.EnumWithIndex.arrGet_of_getElem? (hq1 p hpw), hpg]
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s = (.ok (.ref "Array" p), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      have hyn : (rangeVals a b false)[n] = .int (a + (n : Int)) := by simp
      have hmul := (hfit n hlt).1
      have hadd : Fits c.mode (rpart a n + (a + (n : Int)) * (n : Int)) := by rw [← rpart_succ]; exact (hfit n hlt).2
      have h0 : Fits c.mode 0 := fits_zero' _
      have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
      refine ⟨.int (rpart a n + (a + (n : Int)) * (n : Int)),
        { s1 with env := (s1.env.set "pair" (.ref "Array" p)).set "t" (.int (rpart a n + (a + (n : Int)) * (n : Int))) },
        ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext', assign_run]
        have hpr : (s1.env.set "pair" (Value.ref "Array" p)).lookup "pair" = .ref "Array" p := Env.lookup_set_self _ _ _
        have htt : (s1.env.set "pair" (Value.ref "Array" p)).lookup "t" = .int (rpart a n) := by
          rw [Env.lookup_set_of_ne _ _ (by decide), he1, hst]
        simp only [lit_run h0, lit_run h1, bindO_ok, hpr, htt]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        simp only [bindO_ok, hpr]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        have hi0 : arrIndex [(rangeVals a b false)[n], Value.int (n : Int)] 0 = .int (a + (n : Int)) := by rw [← hyn]; rfl
        have hi1 : arrIndex [(rangeVals a b false)[n], Value.int (n : Int)] 1 = .int n := rfl
        simp only [hi0, hi1, binop, binopO, evalBinOp_mul hmul, liftE, bindO_ok, evalBinOp_add hadd]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1⟩
        · simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "e" ≠ "pair" by decide)]
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), he1, hse]
        · simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), Env.lookup_set_self, rpart_succ]
    · right
      have hnl : n = L := by omega
      subst hnl
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ :=
        enum_next_end_r (k := k + 2) rnMs_free hE hsrc.1 hsrc.2 (by simp [L]) (by simpa [L] using hm)
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · refine ⟨by simp [ho1, hso], ?_⟩
        simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), he1, hst]
  have hz0 : Fits c.mode 0 := fits_zero' _
  let H1 : Heap := st.heap ++ [.fields fs1]
  let E1 : Env := [("a", Value.int a), ("b", Value.int b)]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" w)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hI0 : I 0 S2 := by
    refine ⟨Nat.zero_le _, rfl, ?_, ?_, hW0⟩
    · simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), Env.lookup_set_self]
    · simp [S2, E2, Env.lookup_set_self, rpart]
  obtain ⟨sF, hloop, hQo, hQt⟩ := loop_stops (ms := rnMs) (k := k + 4) (ls := ["pair"]) (body := BODY) (c := c)
    (st := S2) rnMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T RangeEwiNext.«range_isum».body c { st with env := ["a", "b"].zip [Value.int a, Value.int b] } =
      (.ok (.int (rpart a L)), sF) := by
    rw [RangeEwiNext.Code.«range_isum_eq»]
    have hewi' : dispatch T (Value.range a b false) "each_with_index" [] c
        { env := E1, out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" w), { env := E1, out := st.out, heap := H1, frames := st.frames }) := hewi
    have hz : (["a", "b"].zip [Value.int a, Value.int b]) = E1 := rfl
    have hxa : Env.lookup E1 "a" = Value.int a := rfl
    have hxb : Env.lookup E1 "b" = Value.int b := rfl
    simp only [RangeEwiNext.Code.«range_isum», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hxa, hxb]
    simp only [rangeM_run, bindO_ok]
    rw [hewi']
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] ["pair"] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQt]
  exact ⟨_, table_call (m := RangeEwiNext.«range_isum») rfl rfl hb, by simp [hQo]⟩

end SpinelSem.Specs.RangeEwiNext
