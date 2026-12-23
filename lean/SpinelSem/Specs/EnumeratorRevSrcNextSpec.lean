import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorRevSrcNextSpec
import SpinelSem.EnumrRevSrcLemmas
import SpinelSem.EwiStopsLemmas

/-!
# tests/programs/enumerator_rev_src_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorRevSrcNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorRevSrcNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorRevSrcNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorRevSrcNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_rev_src_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorRevSrcNextSpec.program =
      { stdout := "5\n1\n0\n3\n-2\nnil\n17\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `(lo..hi).each.reverse_each.reverse_each.reverse_each` の Enumerator の `next`

Range の `each` の Enumerator を作る `range_each_enumr`、その `reverse_each` の Enumerator を作る `enumr_reverse_each_enumr`（3回）と、
一番内側の種類によらない `next` の補題 `revS_next`・`revS_next_end`（EnumrRevSrcLemmas.lean）を `m = 2`・`RevSrc.range` で使う。
-/

/-- enumerator_rev_src_next_spec.rb のメソッド表。 -/
def errMs : Methods :=
  [EnumeratorRevSrcNextSpec.«rrev3_count», EnumeratorRevSrcNextSpec.«rrev3_last», EnumeratorRevSrcNextSpec.«arev2_wsum»]

theorem errMs_free : EnumrFree errMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem errMs_nodef (f : String)
    (hf : f ∈ ["Range#each", "Enumerator#reverse_each", "Enumerator#reverse_each&", "Enumerator#%restartable", "%loop&"]) :
    NoDef errMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `(lo..hi).each.reverse_each.reverse_each.reverse_each` を作る: 番地 `st.heap.length` に Range の `each` の Enumerator、続く3つの
番地にそれを `reverse_each` で1段ずつ包んだ Enumerator を作る。いちばん外（位置 0）は、2段重ねた Enumerator（`RevChainS` の
`m = 2`）の `reverse_each`。 -/
theorem range_rev3_mk {k : Nat} {lo hi : Int} {c : Ctx} {st : St} :
    ∃ fsa fsb fsc fsd, dispatch (table errMs (k + 2)) (.range lo hi false) "each" [] c st =
        (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fsa] }) ∧
      dispatch (table errMs (k + 2)) (.ref "Enumerator" st.heap.length) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] } =
        (.ok (.ref "Enumerator" (st.heap.length + 1)), { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) ∧
      dispatch (table errMs (k + 2)) (.ref "Enumerator" (st.heap.length + 1)) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)),
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] }) ∧
      dispatch (table errMs (k + 2)) (.ref "Enumerator" (st.heap.length + 2)) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] } =
        (.ok (.ref "Enumerator" (st.heap.length + 3)),
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd] }) ∧
      RevChainS (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]) (.range lo hi false)
        (rangeVals lo hi false) 2 (st.heap.length + 2) ∧
      EnumSt (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]) (st.heap.length + 3)
        (.ref "Enumerator" (st.heap.length + 2)) (.sym "reverse_each") .nil 0 none := by
  obtain ⟨fsa, hmk1, hEa⟩ := range_each_enumr (ms := errMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c) (st := st)
    errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsa', hga, hra, hma, -⟩ := hEa.obj
  obtain ⟨fsb, hmk2, hgb, hrb, hmb, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k) (b := st.heap.length)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] }) errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsc, hmk3, hgc, hrc, hmc, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k) (b := st.heap.length + 1)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsd, hmk4, hgd, hrd, hmd, had, hpd, hdd, hkd⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k)
    (b := st.heap.length + 2) (c := c) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] })
    errMs_free (errMs_nodef _ (by simp))
  have hga : RevChainS (st.heap ++ [.fields fsa]) (.range lo hi false) (rangeVals lo hi false) 0 st.heap.length :=
    ⟨fsa', hga, hra, hma, rfl⟩
  have hgb' : RevChainS (st.heap ++ [.fields fsa] ++ [.fields fsb]) (.range lo hi false) (rangeVals lo hi false) 1
      (st.heap.length + 1) :=
    ⟨fsb, st.heap.length, by omega, by simpa using hgb, hrb, hmb, hga.append _⟩
  have hgc' : RevChainS (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc]) (.range lo hi false)
      (rangeVals lo hi false) 2 (st.heap.length + 2) :=
    ⟨fsc, st.heap.length + 1, by omega, by simpa using hgc, hrc, hmc, hgb'.append _⟩
  refine ⟨fsa, fsb, fsc, fsd, hmk1, by simpa using hmk2, by simpa using hmk3, by simpa using hmk4, hgc'.append _,
    fsd, ?_, hrd, hmd, had, .inr ⟨rfl, hpd⟩, ?_, ?_⟩
  · simpa using hgd
  · simp [hdd, Value.truthy]
  · simp [hkd, Value.truthy]

/-- 3段並べ直した列の `i` 番目は、後ろから `i` 番目の要素 `lo + (L - 1 - i)`。 -/
theorem revIter3_range_get (lo hi : Int) (i : Nat) (hi' : i < (revIter (2 + 1) (rangeVals lo hi false)).length) :
    (revIter (2 + 1) (rangeVals lo hi false))[i] = .int (lo + ((rangeLen lo hi false - 1 - i : Nat) : Int)) := by
  have hl : i < rangeLen lo hi false := by simpa using hi'
  simp -implicitDefEqProofs only [revIter_eq, show ((2 + 1) % 2 = 0) = False from by decide, ite_false, List.getElem_reverse, rangeVals_getElem]
  simp -implicitDefEqProofs only [rangeVals_length]

/-- **`rrev3_count` の仕様**: `rrev3_count(lo, hi)` は、`(lo..hi).each.reverse_each.reverse_each.reverse_each` の Enumerator を `next`
で最後まで回した回数（Range の長さ `rangeLen lo hi false`）を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは要素の数が Integer に収まること）。 -/
theorem rrev3_count_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rrev3_count" [.int lo, .int hi] c st =
      (.ok (.int (rangeLen lo hi false : Nat)), st') ∧ st'.out = st.out := by
  let L := rangeLen lo hi false
  have hfits := fits_of_n hmode
  have hfuel' : (rangeVals lo hi false).length < c.fuel := by simpa using hfuel
  have hmode' : c.mode = .cruby ∨ (rangeVals lo hi false).length < 9223372036854775807 := by simpa using hmode
  let E1 : Env := [("lo", .int lo), ("hi", .int hi)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsc, fsd, hmk1, hmk2, hmk3, hmk4, hch, hE0⟩ :=
    range_rev3_mk (k := k + 7) (lo := lo) (hi := hi) (c := c) (st := S0)
  let b := st.heap.length + 2
  let d := st.heap.length + 3
  let T := table errMs (k + 9)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table errMs (k + 2 * 2 + 5) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    let _ ← dispatch T (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "cnt" = .int i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none ∧
    RevChainS s'.heap (.range lo hi false) (rangeVals lo hi false) 2 b
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "cnt" = .int L
  let H4 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "cnt" (Value.int 0)
  let S4 : St := { env := E2, out := st.out, heap := H4, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S4.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S4.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S4.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S4.frames }) := by
    intro i s' ⟨hiL, hso, hse, hsc, hE, hch'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := revS_next (k := k) (m := 2) (s := .range lo hi false) (st := s') trivial errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by simpa using hlt) hfuel' hmode'
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have h1 : Fits c.mode 1 := by have := hfits 1 (by omega); simpa using this
      refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "cnt" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hsc, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
        · exact (hch'.append t).of_get (fun p hp => hrest p (by omega))
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := revS_next_end (k := k) (m := 2) (s := .range lo hi false) (st := s') trivial errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by simp; omega) hfuel' hmode'
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsc]
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hI0 : I 0 S4 := ⟨Nat.zero_le _, rfl, by simp [S4, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide),
    Env.lookup_set_self], by simp [S4, E2, Env.lookup_set_self], hE0, hch⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := errMs) (k := k + 8) (ls := []) (body := BODY) (c := c)
    (st := S4) (errMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevSrcNextSpec.«rrev3_count».body c
      { st with env := ["lo", "hi"].zip [Value.int lo, Value.int hi] } = (.ok (.int L), sF) := by
    rw [EnumeratorRevSrcNextSpec.Code.«rrev3_count_eq»]
    simp -implicitDefEqProofs only [EnumeratorRevSrcNextSpec.Code.«rrev3_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["lo", "hi"].zip [Value.int lo, Value.int hi]) = E1 := rfl
    rw [hz]
    simp -implicitDefEqProofs only [show Env.lookup E1 "lo" = .int lo from rfl, show Env.lookup E1 "hi" = .int hi from rfl, rangeM_run, bindO_ok]
    erw [hmk1]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk2]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk3]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk4]
    simp -implicitDefEqProofs only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S4 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevSrcNextSpec.«rrev3_count») rfl rfl hb, by simp [hQo]⟩

/-- `next` を `i` 回呼んだあと最後に返った値: `i` が 0 なら nil、そうでなければ `lo + (L - i)`（後ろから並べた列 `hi, …, lo` の
`i - 1` 番目）。 -/
def lastOf (lo : Int) (L i : Nat) : Value := if i = 0 then .nil else .int (lo + ((L - i : Nat) : Int))

/-- **`rrev3_last` の仕様**: `rrev3_last(lo, hi)` は、`(lo..hi).each.reverse_each.reverse_each.reverse_each` の Enumerator を `next`
で最後まで回したとき最後に返った値を返す。後ろから3回並べ直すので値は `hi, …, lo` の順に返り、結果は `lastOf lo L L`
（`lo ≤ hi` なら `lo`、そうでなければ nil）。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは要素の数が Integer に収まること）。 -/
theorem rrev3_last_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rrev3_last" [.int lo, .int hi] c st =
      (.ok (lastOf lo (rangeLen lo hi false) (rangeLen lo hi false)), st') ∧ st'.out = st.out := by
  let L := rangeLen lo hi false
  have hfuel' : (rangeVals lo hi false).length < c.fuel := by simpa using hfuel
  have hmode' : c.mode = .cruby ∨ (rangeVals lo hi false).length < 9223372036854775807 := by simpa using hmode
  let E1 : Env := [("lo", .int lo), ("hi", .int hi)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsc, fsd, hmk1, hmk2, hmk3, hmk4, hch, hE0⟩ :=
    range_rev3_mk (k := k + 7) (lo := lo) (hi := hi) (c := c) (st := S0)
  let b := st.heap.length + 2
  let d := st.heap.length + 3
  let T := table errMs (k + 9)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table errMs (k + 2 * 2 + 5) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    assign "x" (← dispatch T (← var "e") "next" [])
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "x" = lastOf lo L i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none ∧
    RevChainS s'.heap (.range lo hi false) (rangeVals lo hi false) 2 b
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "x" = lastOf lo L L
  let H4 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "x" .nil
  let S4 : St := { env := E2, out := st.out, heap := H4, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S4.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S4.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S4.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S4.frames }) := by
    intro i s' ⟨hiL, hso, hse, hsx, hE, hch'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := revS_next (k := k) (m := 2) (s := .range lo hi false) (st := s') trivial errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by simpa using hlt) hfuel' hmode'
      have hv : (revIter (2 + 1) (rangeVals lo hi false))[i]'(by simpa using hlt) =
          .int (lo + ((L - (i + 1) : Nat) : Int)) := by
        rw [revIter3_range_get]
        congr 2
        omega
      rw [hv] at hnext
      refine ⟨.int (lo + ((L - (i + 1) : Nat) : Int)),
        { s1 with env := s1.env.set "x" (.int (lo + ((L - (i + 1) : Nat) : Int))) }, ?_, ?_, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [assign_run, he1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, lastOf]
        · exact (hch'.append t).of_get (fun p hp => hrest p (by omega))
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := revS_next_end (k := k) (m := 2) (s := .range lo hi false) (st := s') trivial errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by simp; omega) hfuel' hmode'
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsx]
  have hI0 : I 0 S4 := ⟨Nat.zero_le _, rfl, by simp [S4, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide),
    Env.lookup_set_self], by simp [S4, E2, Env.lookup_set_self, lastOf], hE0, hch⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := errMs) (k := k + 8) (ls := []) (body := BODY) (c := c)
    (st := S4) (errMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevSrcNextSpec.«rrev3_last».body c
      { st with env := ["lo", "hi"].zip [Value.int lo, Value.int hi] } = (.ok (lastOf lo L L), sF) := by
    rw [EnumeratorRevSrcNextSpec.Code.«rrev3_last_eq»]
    simp -implicitDefEqProofs only [EnumeratorRevSrcNextSpec.Code.«rrev3_last», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["lo", "hi"].zip [Value.int lo, Value.int hi]) = E1 := rfl
    rw [hz]
    simp -implicitDefEqProofs only [show Env.lookup E1 "lo" = .int lo from rfl, show Env.lookup E1 "hi" = .int hi from rfl, rangeM_run, bindO_ok]
    erw [hmk1]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk2]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk3]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk4]
    simp -implicitDefEqProofs only [bindO_ok]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S4 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevSrcNextSpec.«rrev3_last») rfl rfl hb, by simp [hQo]⟩

/-- `lo ≤ hi` なら、`rrev3_last(lo, hi)` は `lo` を返す（3段並べ直すと最後の値は先頭の要素）。 -/
theorem rrev3_last_pos (k : Nat) (lo hi : Int) (c : Ctx) (st : St) (hle : lo ≤ hi)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rrev3_last" [.int lo, .int hi] c st = (.ok (.int lo), st') ∧ st'.out = st.out := by
  have h0 : rangeLen lo hi false ≠ 0 := by simp [rangeLen]; omega
  have hl : lastOf lo (rangeLen lo hi false) (rangeLen lo hi false) = .int lo := by simp [lastOf, h0]
  obtain ⟨st', h1, h2⟩ := rrev3_last_call k lo hi c st hfuel hmode
  exact ⟨st', by rw [h1, hl], h2⟩

/-!
### 配列の `each` を `reverse_each` で2段包んだ Enumerator の `each_with_index`

`arev2_wsum(a)` は `a.each.reverse_each.reverse_each.each_with_index { |x, i| t += x * i }`。`each_with_index` の一般の仕様
`revChainS_each_with_index_stopsW`（EwiStopsLemmas.lean）を、一番内側が配列の `RevChainS`（`m = 2`）で使う。2回並べ直すので、
`i` 回目のブロックは `a[i]` と添字 `i` を受ける。
-/

theorem errMs_ewi : NoDef errMs "Enumerator#each_with_index&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`arev2_wsum` の仕様**: 番地 `p` の配列が整数の列 `zs` なら、`arev2_wsum(a)` は `zs` の要素に添字（0 から）を掛けた和
`Σ zs[i] * i` を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem arev2_wsum_call (k p : Nat) (zs : List Int) (c : Ctx) (st : St)
    (hp : arrGet st.heap p = some (zs.map .int))
    (hfuel : zs.length < c.fuel) (hmode : c.mode = .cruby ∨ zs.length < 9223372036854775807)
    (hfit : ∀ j, j < zs.length → Fits c.mode (zs.getD j 0 * j) ∧ Fits c.mode (ewiSumTo zs (j + 1))) :
    ∃ st', table errMs (k + 10) "arev2_wsum" [.ref "Array" p] c st =
      (.ok (.int (ewiSumTo zs zs.length)), st') ∧ st'.out = st.out := by
  let ws := zs
  let L := zs.length
  have hwl : ws.length = L := by simp [ws, L]
  have hb : ∃ S2, denote (table errMs (k + 9)) EnumeratorRevSrcNextSpec.«arev2_wsum».body c
        { st with env := ["a"].zip [Value.ref "Array" p] } =
        (.ok (.int (ewiSumTo ws L)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorRevSrcNextSpec.Code.«arev2_wsum_eq»]
    let Et : Nat → Env := fun j => [("t", .int (ewiSumTo ws j)), ("a", Value.ref "Array" p)]
    simp -implicitDefEqProofs only [EnumeratorRevSrcNextSpec.Code.«arev2_wsum», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("a", Value.ref "Array" p)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, ewiSumTo]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have ha : (Et 0).lookup "a" = .ref "Array" p := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [ha]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := errMs) (k := k + 7) (b := p) (c := c) (st := S0) errMs_free
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k + 7) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) errMs_free (errMs_nodef _ (by simp))
    erw [hrev]
    simp -implicitDefEqProofs only [bindO_ok]
    let d1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    obtain ⟨fs3, hrev2, hf3, hr3, hm3, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k + 7) (b := d1) (c := c)
      (st := { S0 with heap := H2 }) errMs_free (errMs_nodef _ (by simp))
    erw [hrev2]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp -implicitDefEqProofs only [show List.length H2 = d from rfl, hH3]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain1 : RevChainS H2 (.arr p) (zs.map .int) 1 d1 :=
      ⟨fs2, n0, by simp [d1, H1, n0], hf2, hr2, hm2, fsA, arrGet_lt hp, fieldsGet_append_list hfA _, hrA, hmA,
        arrGet_append_list (arrGet_append_list hp _) _⟩
    have hchain : RevChainS H3 (.arr p) (zs.map .int) 2 d :=
      ⟨fs3, d1, by simp [d, d1, H2], hf3, hr3, hm3, hchain1.append _⟩
    have hws : revIter 2 (zs.map Value.int) = ws.map Value.int := by simp [revIter, ws]
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun _ _ => False
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_each_with_index_stopsW (W := fun _ => False) (k := k) (L := H3.length)
      errMs_free (errMs_nodef _ (by simp)) errMs_ewi hchain (fun _ h => h.elim) (Nat.le_refl _)
      (fun _ _ h => h) (by simpa using hfuel) (by simpa using hmode)
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨rfl, rfl⟩
      (by
        intro i hil s v ⟨ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < ws.length := by simpa [hwl] using hil
        have hv : (revIter 2 (zs.map Value.int))[i] = .int ws[i] := by simp -implicitDefEqProofs only [hws, List.getElem_map]
        rw [hv]
        let Ex : Env := ((Et i).set "x" (.int ws[i])).set "i" (.int i)
        have hbind : bindParams (Et i) ["x", "i"] (yieldArgs ["x", "i"] [Value.int ws[i], .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int ws[i] := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int (ewiSumTo ws i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        left
        obtain ⟨hfm, hfs⟩ := hfit i (by omega)
        have hgd : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hiL]
        rw [show zs = ws from rfl, hgd] at hfm
        simp -implicitDefEqProofs only [show zs = ws from rfl, ewiSumTo, hgd] at hfs
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlt, hlx, hli]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
        show restoreVars (Et i) ["x", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
        simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, ewiSumTo, hiL])
    simp -implicitDefEqProofs only [List.length_map] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr⟩ | ⟨e, -, hQ⟩
    · have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et L, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, L]
    · exact hQ.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorRevSrcNextSpec.«arev2_wsum») rfl rfl hb, ho⟩

end SpinelSem.Specs.EnumeratorRevSrcNextSpec
