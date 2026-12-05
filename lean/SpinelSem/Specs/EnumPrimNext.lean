import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumPrimNext
import SpinelSem.EnumPrimLemmas

/-!
# tests/programs/enum_prim_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumPrimNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumPrimNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumPrimNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumPrimNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_prim_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumPrimNext.program =
      { stdout := "5\n0\n15\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 段階54: Integer・String の Enumerator の `next`

`char_count` は `s.each_char` で作った Enumerator を `next` で最後まで回して数え、`down_sum` は `hi.downto(lo)` の Enumerator を
`next` で回して足す。Enumerator を作る `each_char_enumr`・`downto_enumr`、値の列の前提 `each_char_enum_src`・`downto_enum_src`
（EnumPrimLemmas.lean）と、段階53 の `enum_next`・`enum_next_end`、段階52 の `loop_stops` を組み合わせる。
-/

/-- enum_prim_next.rb のメソッド表。 -/
def epMs : Methods := [EnumPrimNext.«char_count», EnumPrimNext.«down_sum»]

theorem epMs_free : EnumrFree epMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem epMs_loop : NoDef epMs "%loop&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem epMs_char : NoDef epMs "String#each_char" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem epMs_down : NoDef epMs "Integer#downto" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`char_count` の仕様**: どんな文字列 `s` でも、`each_char` の Enumerator を `next` で最後まで回した回数は文字の数。出力は変えない。
前提は、文字の数が繰り返しの上限より小さいこと（Spinel モードでは Integer に収まること）。 -/
theorem char_count_call (k : Nat) (s : String) (c : Ctx) (st : St)
    (hfuel : (strChars s).length < c.fuel) (hm : c.mode = .cruby ∨ (strChars s).length < 9223372036854775807) :
    ∃ st', table epMs (k + 5) "char_count" [.str s] c st = (.ok (.int (strChars s).length), st') ∧ st'.out = st.out := by
  let L := (strChars s).length
  have hm' : c.mode = .cruby ∨ (charVals s).length < 9223372036854775807 := by simpa using hm
  have hfits := fits_of_hm hm'
  let T := table epMs (k + 4)
  let S0 : St := { st with env := [("s", .str s)] }
  obtain ⟨fs, heach, hE0⟩ := each_char_enumr (ms := epMs) (k := k + 2) (str := s) (c := c) (st := S0) epMs_free epMs_char
  let n0 := st.heap.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" n0) f [] c s =
      table epMs (k + 1 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" n0] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  let BODY : RubyM Value := do
    let _ ← dispatch T (← var "e") "next" []
    assign "n" (← binop .add (← var "n") (← lit 1))
  let I : Nat → St → Prop := fun n s' => n ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" n0 ∧
    s'.env.lookup "n" = .int n ∧ EnumSt s'.heap n0 (.str s) (.sym "each_char") .nil n none
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "n" = .int L
  have hstep : ∀ n s', I n s' → s'.frames = S0.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S0.frames ∧ I (n + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S0.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S0.frames }) := by
    intro n s' ⟨hn, hso, hse, hst, hE⟩ hsf
    obtain ⟨hpack, hok⟩ := each_char_enum_src epMs_free hE.obj hfuel
    by_cases hlt : n < L
    · left
      have hlt' : n < (charVals s).length := by simpa using hlt
      obtain ⟨s1, hnext, he1, ho1, hf1, hE1, -, -⟩ := enum_next (k := k + 1) epMs_free hE hpack hok hlt' hm'
      have hadd : Fits c.mode ((n : Int) + 1) := by have := hfits (n + 1) (by simp; omega); simpa using this
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s' = (.ok (charVals s)[n], s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      have h1 : Fits c.mode 1 := by have := hfits 1 (by simp; omega); simpa using this
      refine ⟨.int ((n : Int) + 1), { s1 with env := s1.env.set "n" (.int ((n : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hst, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "n" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
    · right
      have hle : (charVals s).length ≤ n := by simp; omega
      obtain ⟨res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ := enum_next_end (k := k + 1) epMs_free hE hpack hok hle hm'
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s' =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hnext
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · have hnl : n = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hst]
  have hz0 : Fits c.mode 0 := fits_zero' _
  let H1 : Heap := st.heap ++ [.fields fs]
  let E2 : Env := Env.set (Env.set [("s", Value.str s)] "e" (Value.ref "Enumerator" n0)) "n" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hI0 : I 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "n" by decide),
    Env.lookup_set_self], by simp [S2, E2, Env.lookup_set_self], hE0⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := epMs) (k := k + 3) (ls := []) (body := BODY) (c := c)
    (st := S2) epMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumPrimNext.«char_count».body c { st with env := ["s"].zip [Value.str s] } =
      (.ok (.int L), sF) := by
    rw [EnumPrimNext.Code.«char_count_eq»]
    have heach' : dispatch T (Value.str s) "each_char" [] c
        { env := [("s", Value.str s)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := [("s", Value.str s)], out := st.out, heap := H1, frames := st.frames }) := heach
    have hz : (["s"].zip [Value.str s]) = [("s", Value.str s)] := rfl
    have hx1 : Env.lookup [("s", Value.str s)] "s" = Value.str s := rfl
    simp only [EnumPrimNext.Code.«char_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hx1, heach']
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumPrimNext.«char_count») rfl rfl hb, by simp [hQo]⟩

/-- `hi.downto(lo)` の値（Integer の列）。 -/
def dv (hi lo : Int) : List Int := (List.range (downLen hi lo)).map (fun i : Nat => hi - (i : Int))

theorem dv_length (hi lo : Int) : (dv hi lo).length = downLen hi lo := by simp [dv]

theorem dv_take_succ (hi lo : Int) {i : Nat} (h : i < downLen hi lo) :
    ((dv hi lo).take (i + 1)).sum = ((dv hi lo).take i).sum + (hi - i) := by
  have hl : i < (dv hi lo).length := by rw [dv_length]; exact h
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.sum_append, List.sum_singleton]
  simp [dv]

theorem dv_take_len (hi lo : Int) : (dv hi lo).take (downLen hi lo) = dv hi lo := by
  rw [← dv_length]; exact List.take_length

/-- **`down_sum` の仕様**: どんな `hi`・`lo` でも、`hi.downto(lo)` の Enumerator を `next` で最後まで回して足した結果は
`hi, hi-1, ..., lo` の和（`lo > hi` なら 0）。出力は変えない。前提は、途中の和が整数のモードに収まること、
回数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem down_sum_call (k : Nat) (hi lo : Int) (c : Ctx) (st : St)
    (hfuel : downLen hi lo < c.fuel) (hm : c.mode = .cruby ∨ downLen hi lo < 9223372036854775807)
    (hfit : ∀ i, i ≤ downLen hi lo → Fits c.mode ((dv hi lo).take i).sum) :
    ∃ st', table epMs (k + 5) "down_sum" [.int hi, .int lo] c st = (.ok (.int (dv hi lo).sum), st') ∧ st'.out = st.out := by
  let L := downLen hi lo
  have hm' : c.mode = .cruby ∨ (downVals hi lo).length < 9223372036854775807 := by simpa using hm
  let T := table epMs (k + 4)
  let S0 : St := { st with env := [("hi", .int hi), ("lo", .int lo)] }
  obtain ⟨fs, heach, hE0⟩ := downto_enumr (ms := epMs) (k := k + 2) (n := hi) (m := lo) (c := c) (st := S0) epMs_free epMs_down
  let n0 := st.heap.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" n0) f [] c s =
      table epMs (k + 1 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" n0] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  let BODY : RubyM Value := do
    assign "t" (← binop .add (← var "t") (← dispatch T (← var "e") "next" []))
  let I : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    s.env.lookup "t" = .int ((dv hi lo).take n).sum ∧ EnumSt s.heap n0 (.int hi) (.sym "downto") (.int lo) n none
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int (dv hi lo).sum
  have hstep : ∀ n s, I n s → s.frames = S0.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = S0.frames ∧ I (n + 1) { s' with env := restoreVars s.env [] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = S0.frames ∧
        Q { s' with env := restoreVars s.env [] s'.env, frames := S0.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE⟩ hsf
    obtain ⟨hpack, hok⟩ := downto_enum_src epMs_free hE.obj hfuel
    by_cases hlt : n < L
    · left
      have hlt' : n < (downVals hi lo).length := by simpa using hlt
      obtain ⟨s1, hnext, he1, ho1, hf1, hE1, -, -⟩ := enum_next (k := k + 1) epMs_free hE hpack hok hlt' hm'
      have hadd : Fits c.mode (((dv hi lo).take n).sum + (hi - n)) := by
        have := hfit (n + 1) (by omega); rwa [dv_take_succ hi lo hlt] at this
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s = (.ok (.int (hi - n)), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      refine ⟨.int (((dv hi lo).take n).sum + (hi - n)),
        { s1 with env := s1.env.set "t" (.int (((dv hi lo).take n).sum + (hi - n))) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext', hst]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, dv_take_succ hi lo hlt]
    · right
      have hle : (downVals hi lo).length ≤ n := by simp; omega
      obtain ⟨res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ := enum_next_end (k := k + 1) epMs_free hE hpack hok hle hm'
      have hnext' : dispatch T (.ref "Enumerator" n0) "next" [] c s =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hnext
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · have hnl : n = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hst, L, dv_take_len]
  have hz0 : Fits c.mode 0 := fits_zero' _
  let H1 : Heap := st.heap ++ [.fields fs]
  let E2 : Env := Env.set (Env.set [("hi", Value.int hi), ("lo", Value.int lo)] "e" (Value.ref "Enumerator" n0)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hI0 : I 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide),
    Env.lookup_set_self], by simp [S2, E2, Env.lookup_set_self], hE0⟩
  obtain ⟨sF, hloop, hQo, hQt⟩ := loop_stops (ms := epMs) (k := k + 3) (ls := []) (body := BODY) (c := c)
    (st := S2) epMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumPrimNext.«down_sum».body c { st with env := ["hi", "lo"].zip [Value.int hi, Value.int lo] } =
      (.ok (.int (dv hi lo).sum), sF) := by
    rw [EnumPrimNext.Code.«down_sum_eq»]
    have heach' : dispatch T (Value.int hi) "downto" [Value.int lo] c
        { env := [("hi", Value.int hi), ("lo", Value.int lo)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := [("hi", Value.int hi), ("lo", Value.int lo)], out := st.out, heap := H1, frames := st.frames }) := heach
    have hz : (["hi", "lo"].zip [Value.int hi, Value.int lo]) = [("hi", Value.int hi), ("lo", Value.int lo)] := rfl
    have hx1 : Env.lookup [("hi", Value.int hi), ("lo", Value.int lo)] "hi" = Value.int hi := rfl
    have hx2 : Env.lookup [("hi", Value.int hi), ("lo", Value.int lo)] "lo" = Value.int lo := rfl
    simp only [EnumPrimNext.Code.«down_sum», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hx1, hx2]
    rw [heach']
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQt]
  exact ⟨_, table_call (m := EnumPrimNext.«down_sum») rfl rfl hb, by simp [hQo]⟩

end SpinelSem.Specs.EnumPrimNext
