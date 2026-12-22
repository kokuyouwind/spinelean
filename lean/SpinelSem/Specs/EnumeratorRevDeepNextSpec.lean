import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorRevDeepNextSpec
import SpinelSem.EnumrRevDeepLemmas

/-!
# tests/programs/enumerator_rev_deep_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorRevDeepNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorRevDeepNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorRevDeepNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorRevDeepNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_rev_deep_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorRevDeepNextSpec.program =
      { stdout := "5\n1\n0\n0\n0\n0\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `n.times.reverse_each.reverse_each.reverse_each` の Enumerator の `next`

`n.times` の Enumerator を作る `times_enumr`、その `reverse_each` の Enumerator を作る `enumr_reverse_each_enumr`（3回）と、
段数によらない `next` の補題 `times_revN_next`・`times_revN_next_end`（EnumrRevDeepLemmas.lean）を `m = 2` で使う。
-/

/-- enumerator_rev_deep_next_spec.rb のメソッド表。 -/
def errMs : Methods := [EnumeratorRevDeepNextSpec.«rev3_count», EnumeratorRevDeepNextSpec.«rev3_last»]

theorem errMs_free : EnumrFree errMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem errMs_nodef (f : String)
    (hf : f ∈ ["Integer#times", "Enumerator#reverse_each", "Enumerator#reverse_each&", "Enumerator#%restartable", "%loop&"]) :
    NoDef errMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `n.times.reverse_each.reverse_each.reverse_each` を作る: 番地 `st.heap.length` に `n.times` の Enumerator、続く3つの番地に
それを `reverse_each` で1段ずつ包んだ Enumerator を作る。いちばん外（位置 0）は、2段重ねた Enumerator（`RevChain` の `m = 2`）の
`reverse_each`。 -/
theorem times_rev3_mk {k : Nat} {n : Int} {c : Ctx} {st : St} :
    ∃ fsa fsb fsc fsd, dispatch (table errMs (k + 2)) (.int n) "times" [] c st =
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
      RevChain (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]) n 2 (st.heap.length + 2) ∧
      EnumSt (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]) (st.heap.length + 3)
        (.ref "Enumerator" (st.heap.length + 2)) (.sym "reverse_each") .nil 0 none := by
  obtain ⟨fsa, hmk1, ga, hga, hra, hma, -⟩ := times_enumr (ms := errMs) (k := k) (n := n) (c := c) (st := st) errMs_free
    (errMs_nodef _ (by simp))
  obtain ⟨fsb, hmk2, hgb, hrb, hmb, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k) (b := st.heap.length)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] }) errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsc, hmk3, hgc, hrc, hmc, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k) (b := st.heap.length + 1)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsd, hmk4, hgd, hrd, hmd, had, hpd, hdd, hkd⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k)
    (b := st.heap.length + 2) (c := c) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] })
    errMs_free (errMs_nodef _ (by simp))
  simp only [fieldsGet_append_self, Option.some.injEq] at hga
  subst hga
  have hga : RevChain (st.heap ++ [.fields fsa]) n 0 st.heap.length := ⟨fsa, by simp, hra, hma⟩
  have hgb' : RevChain (st.heap ++ [.fields fsa] ++ [.fields fsb]) n 1 (st.heap.length + 1) :=
    ⟨fsb, st.heap.length, by omega, by simpa using hgb, hrb, hmb, hga.append _⟩
  have hgc' : RevChain (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc]) n 2 (st.heap.length + 2) :=
    ⟨fsc, st.heap.length + 1, by omega, by simpa using hgc, hrc, hmc, hgb'.append _⟩
  refine ⟨fsa, fsb, fsc, fsd, hmk1, by simpa using hmk2, by simpa using hmk3, by simpa using hmk4, hgc'.append _,
    fsd, ?_, hrd, hmd, had, .inr ⟨rfl, hpd⟩, ?_, ?_⟩
  · simpa using hgd
  · simp [hdd, Value.truthy]
  · simp [hkd, Value.truthy]

/-- **`rev3_count` の仕様**: `rev3_count(n)` は、`n.times.reverse_each.reverse_each.reverse_each` の Enumerator を `next` で
最後まで回した回数 `n.toNat`（`n` が負なら 0）を返す。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem rev3_count_call (k : Nat) (n : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rev3_count" [.int n] c st = (.ok (.int (n.toNat : Nat)), st') ∧
      st'.out = st.out := by
  let L := n.toNat
  have hfits := fits_of_n hmode
  let E1 : Env := [("n", .int n)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsc, fsd, hmk1, hmk2, hmk3, hmk4, hch, hE0⟩ :=
    times_rev3_mk (k := k + 7) (n := n) (c := c) (st := S0)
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
    RevChain s'.heap n 2 b
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "cnt" = .int L
  let H4 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "cnt" (Value.int 0)
  let S4 : St := { env := E2, out := st.out, heap := H4, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S4.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S4.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S4.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S4.frames }) := by
    intro i s' ⟨hi, hso, hse, hsc, hE, hch'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := times_revN_next (k := k) (m := 2) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' hlt hfuel hmode
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have h1 : Fits c.mode 1 := by have := hfits 1 (by omega); simpa using this
      refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "cnt" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hsc, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
        · exact (hch'.append t).of_get (fun p hp => hrest p (by omega))
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_revN_next_end (k := k) (m := 2) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by omega) hfuel hmode
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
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
  have hb : denote T EnumeratorRevDeepNextSpec.«rev3_count».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (.int L), sF) := by
    rw [EnumeratorRevDeepNextSpec.Code.«rev3_count_eq»]
    simp only [EnumeratorRevDeepNextSpec.Code.«rev3_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n"].zip [Value.int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    erw [hmk3]
    simp only [bindO_ok]
    erw [hmk4]
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S4 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevDeepNextSpec.«rev3_count») rfl rfl hb, by simp [hQo]⟩

/-- `next` を `i` 回呼んだあと最後に返った値: `i` が 0 なら nil、そうでなければ `L - i`（3段並べ直した列 `L - 1, …, 0` の
`i - 1` 番目）。 -/
def lastOf (L i : Nat) : Value := if i = 0 then .nil else .int ((L - i : Nat) : Int)

/-- **`rev3_last` の仕様**: `rev3_last(n)` は、`n.times.reverse_each.reverse_each.reverse_each` の Enumerator を `next` で
最後まで回したとき最後に返った値を返す。後ろから3回並べ直すので値は `n - 1, …, 0` の順に返り、結果は `lastOf n.toNat n.toNat`
（`0 < n` なら 0、そうでなければ nil。2段なら `n - 1` になる）。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem rev3_last_call (k : Nat) (n : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rev3_last" [.int n] c st = (.ok (lastOf n.toNat n.toNat), st') ∧ st'.out = st.out := by
  let L := n.toNat
  let E1 : Env := [("n", .int n)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsc, fsd, hmk1, hmk2, hmk3, hmk4, hch, hE0⟩ :=
    times_rev3_mk (k := k + 7) (n := n) (c := c) (st := S0)
  let b := st.heap.length + 2
  let d := st.heap.length + 3
  let T := table errMs (k + 9)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table errMs (k + 2 * 2 + 5) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    assign "x" (← dispatch T (← var "e") "next" [])
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "x" = lastOf L i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none ∧
    RevChain s'.heap n 2 b
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "x" = lastOf L L
  let H4 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsc] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "x" .nil
  let S4 : St := { env := E2, out := st.out, heap := H4, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S4.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S4.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S4.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S4.frames }) := by
    intro i s' ⟨hi, hso, hse, hsx, hE, hch'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := times_revN_next (k := k) (m := 2) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' hlt hfuel hmode
      have hv : (if (2 + 1) % 2 = 0 then (i : Int) else ((n.toNat - 1 - i : Nat) : Int)) = ((L - (i + 1) : Nat) : Int) := by
        simp only [show ((2 + 1) % 2 = 0) = False from by decide, ite_false, L]
        omega
      rw [hv] at hnext
      refine ⟨.int ((L - (i + 1) : Nat) : Int), { s1 with env := s1.env.set "x" (.int ((L - (i + 1) : Nat) : Int)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [assign_run, he1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, lastOf]
        · exact (hch'.append t).of_get (fun p hp => hrest p (by omega))
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_revN_next_end (k := k) (m := 2) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE (by omega) hch' (by omega) hfuel hmode
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsx]
  have hI0 : I 0 S4 := ⟨Nat.zero_le _, rfl, by simp [S4, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide),
    Env.lookup_set_self], by simp [S4, E2, Env.lookup_set_self, lastOf], hE0, hch⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := errMs) (k := k + 8) (ls := []) (body := BODY) (c := c)
    (st := S4) (errMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevDeepNextSpec.«rev3_last».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (lastOf L L), sF) := by
    rw [EnumeratorRevDeepNextSpec.Code.«rev3_last_eq»]
    simp only [EnumeratorRevDeepNextSpec.Code.«rev3_last», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n"].zip [Value.int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    erw [hmk3]
    simp only [bindO_ok]
    erw [hmk4]
    simp only [bindO_ok]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S4 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevDeepNextSpec.«rev3_last») rfl rfl hb, by simp [hQo]⟩

/-- `0 < n` なら、`rev3_last(n)` は 0 を返す（3段並べ直すと最後の値は 0）。 -/
theorem rev3_last_pos (k : Nat) (n : Int) (c : Ctx) (st : St) (hn : 0 < n)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 10) "rev3_last" [.int n] c st = (.ok (.int 0), st') ∧ st'.out = st.out := by
  have h0 : n.toNat ≠ 0 := by omega
  have hl : lastOf n.toNat n.toNat = .int 0 := by simp [lastOf, h0]
  rw [← hl]
  exact rev3_last_call k n c st hfuel hmode

end SpinelSem.Specs.EnumeratorRevDeepNextSpec
