import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorRevRevNextSpec
import SpinelSem.EnumrRevRevLemmas

/-!
# tests/programs/enumerator_rev_rev_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorRevRevNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorRevRevNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorRevRevNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorRevRevNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_rev_rev_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorRevRevNextSpec.program =
      { stdout := "5\n1\n0\n0\n4\n0\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `n.times.reverse_each.reverse_each` の Enumerator の `next`

`n.times` の Enumerator を作る `times_enumr`、その `reverse_each` の Enumerator を作る `enumr_reverse_each_enumr`（2回）と、
`next` の補題 `times_rev_rev_next`・`times_rev_rev_next_end`（EnumrRevRevLemmas.lean）を組み合わせる。
-/

/-- enumerator_rev_rev_next_spec.rb のメソッド表。 -/
def errMs : Methods := [EnumeratorRevRevNextSpec.«rev_rev_count», EnumeratorRevRevNextSpec.«rev_rev_last»]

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

/-- `n.times.reverse_each.reverse_each` を作る: 番地 `st.heap.length` に `n.times` の Enumerator、その次に `reverse_each` の
Enumerator、その次にそれをさらに `reverse_each` で包んだ Enumerator（位置 0）を作る。 -/
theorem times_rev_rev_mk {k : Nat} {n : Int} {c : Ctx} {st : St} :
    ∃ fsa fsb fsd, dispatch (table errMs (k + 2)) (.int n) "times" [] c st =
        (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fsa] }) ∧
      dispatch (table errMs (k + 2)) (.ref "Enumerator" st.heap.length) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] } =
        (.ok (.ref "Enumerator" (st.heap.length + 1)), { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) ∧
      dispatch (table errMs (k + 2)) (.ref "Enumerator" (st.heap.length + 1)) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)),
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd] }) ∧
      fieldsGet (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) st.heap.length = some fsa ∧
      Env.lookup fsa enumrRecv = .int n ∧ Env.lookup fsa enumrMeth = .sym "times" ∧
      fieldsGet (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) (st.heap.length + 1) = some fsb ∧
      Env.lookup fsb enumrRecv = .ref "Enumerator" st.heap.length ∧ Env.lookup fsb enumrMeth = .sym "reverse_each" ∧
      EnumSt (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) (st.heap.length + 2)
        (.ref "Enumerator" (st.heap.length + 1)) (.sym "reverse_each") .nil 0 none := by
  obtain ⟨fsa, hmk1, ga, hga, hra, hma, -⟩ := times_enumr (ms := errMs) (k := k) (n := n) (c := c) (st := st) errMs_free
    (errMs_nodef _ (by simp))
  obtain ⟨fsb, hmk2, hgb, hrb, hmb, -⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k) (b := st.heap.length)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] }) errMs_free (errMs_nodef _ (by simp))
  obtain ⟨fsd, hmk3, hgd, hrd, hmd, had, hpd, hdd, hkd⟩ := enumr_reverse_each_enumr (ms := errMs) (k := k)
    (b := st.heap.length + 1) (c := c) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] })
    errMs_free (errMs_nodef _ (by simp))
  simp only [fieldsGet_append_self, Option.some.injEq] at hga
  subst hga
  refine ⟨fsa, fsb, fsd, hmk1, by simpa using hmk2, by simpa using hmk3, ?_, hra, hma, ?_, hrb, hmb,
    fsd, ?_, hrd, hmd, had, .inr ⟨rfl, hpd⟩, ?_, ?_⟩
  · exact fieldsGet_append_list (fieldsGet_append_list (by simp) _) _
  · exact fieldsGet_append_list (by simpa using hgb) _
  · simpa using hgd
  · simp [hdd, Value.truthy]
  · simp [hkd, Value.truthy]

/-- **`rev_rev_count` の仕様**: `rev_rev_count(n)` は、`n.times.reverse_each.reverse_each` の Enumerator を `next` で
最後まで回した回数 `n.toNat`（`n` が負なら 0）を返す。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem rev_rev_count_call (k : Nat) (n : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 8) "rev_rev_count" [.int n] c st = (.ok (.int (n.toNat : Nat)), st') ∧
      st'.out = st.out := by
  let L := n.toNat
  have hfits := fits_of_n hmode
  let E1 : Env := [("n", .int n)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsd, hmk1, hmk2, hmk3, hfa, hra, hma, hfb, hrb, hmb, hE0⟩ :=
    times_rev_rev_mk (k := k + 5) (n := n) (c := c) (st := S0)
  let a := st.heap.length
  let b := st.heap.length + 1
  let d := st.heap.length + 2
  let T := table errMs (k + 7)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table errMs (k + 7) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    let _ ← dispatch T (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "cnt" = .int i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none ∧
    fieldsGet s'.heap a = some fsa ∧ fieldsGet s'.heap b = some fsb
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "cnt" = .int L
  let H3 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "cnt" (Value.int 0)
  let S3 : St := { env := E2, out := st.out, heap := H3, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S3.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S3.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S3.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S3.frames }) := by
    intro i s' ⟨hi, hso, hse, hsc, hE, hfa', hfb'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := times_rev_rev_next (k := k) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma hlt hfuel hmode
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have h1 : Fits c.mode 1 := by have := hfits 1 (by omega); simpa using this
      refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "cnt" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hsc, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
        · have := fieldsGet_append_list hfa' t
          simp only [fieldsGet] at this ⊢
          rw [hrest a (by omega)]; exact this
        · have := fieldsGet_append_list hfb' t
          simp only [fieldsGet] at this ⊢
          rw [hrest b (by omega)]; exact this
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_rev_rev_next_end (k := k) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma (by omega) hfuel hmode
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsc]
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hI0 : I 0 S3 := ⟨Nat.zero_le _, rfl, by simp [S3, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide),
    Env.lookup_set_self], by simp [S3, E2, Env.lookup_set_self], hE0, hfa, hfb⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := errMs) (k := k + 6) (ls := []) (body := BODY) (c := c)
    (st := S3) (errMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevRevNextSpec.«rev_rev_count».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (.int L), sF) := by
    rw [EnumeratorRevRevNextSpec.Code.«rev_rev_count_eq»]
    simp only [EnumeratorRevRevNextSpec.Code.«rev_rev_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n"].zip [Value.int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    erw [hmk3]
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S3 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevRevNextSpec.«rev_rev_count») rfl rfl hb, by simp [hQo]⟩

/-- 最後まで回したときに最後に返った値: 回数 `i` が 0 なら nil、そうでなければ `i - 1`。 -/
def lastOf (i : Nat) : Value := if i = 0 then .nil else .int ((i - 1 : Nat) : Int)

/-- **`rev_rev_last` の仕様**: `rev_rev_last(n)` は、`n.times.reverse_each.reverse_each` の Enumerator を `next` で
最後まで回したとき最後に返った値を返す。後ろから2回並べ直すので値は `0, 1, …, n - 1` の順に返り、結果は `lastOf n.toNat`
（`0 < n` なら `n - 1`、そうでなければ nil。ひとつの `reverse_each` なら 0 になる）。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem rev_rev_last_call (k : Nat) (n : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 8) "rev_rev_last" [.int n] c st = (.ok (lastOf n.toNat), st') ∧ st'.out = st.out := by
  let L := n.toNat
  let E1 : Env := [("n", .int n)]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsd, hmk1, hmk2, hmk3, hfa, hra, hma, hfb, hrb, hmb, hE0⟩ :=
    times_rev_rev_mk (k := k + 5) (n := n) (c := c) (st := S0)
  let a := st.heap.length
  let b := st.heap.length + 1
  let d := st.heap.length + 2
  let T := table errMs (k + 7)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table errMs (k + 7) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    assign "x" (← dispatch T (← var "e") "next" [])
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "x" = lastOf i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none ∧
    fieldsGet s'.heap a = some fsa ∧ fieldsGet s'.heap b = some fsb
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "x" = lastOf L
  let H3 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" d)) "x" .nil
  let S3 : St := { env := E2, out := st.out, heap := H3, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S3.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S3.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S3.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S3.frames }) := by
    intro i s' ⟨hi, hso, hse, hsx, hE, hfa', hfb'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨t, s1, hnext, he1, ho1, hf1, hE1, -, hrest⟩ := times_rev_rev_next (k := k) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma hlt hfuel hmode
      refine ⟨.int (i : Int), { s1 with env := s1.env.set "x" (.int (i : Int)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [assign_run, he1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, lastOf]
        · have := fieldsGet_append_list hfa' t
          simp only [fieldsGet] at this ⊢
          rw [hrest a (by omega)]; exact this
        · have := fieldsGet_append_list hfb' t
          simp only [fieldsGet] at this ⊢
          rw [hrest b (by omega)]; exact this
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_rev_rev_next_end (k := k) (st := s') errMs_free
        (errMs_nodef _ (by simp)) (errMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma (by omega) hfuel hmode
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsx]
  have hI0 : I 0 S3 := ⟨Nat.zero_le _, rfl, by simp [S3, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "x" by decide),
    Env.lookup_set_self], by simp [S3, E2, Env.lookup_set_self, lastOf], hE0, hfa, hfb⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := errMs) (k := k + 6) (ls := []) (body := BODY) (c := c)
    (st := S3) (errMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevRevNextSpec.«rev_rev_last».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (lastOf L), sF) := by
    rw [EnumeratorRevRevNextSpec.Code.«rev_rev_last_eq»]
    simp only [EnumeratorRevRevNextSpec.Code.«rev_rev_last», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n"].zip [Value.int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    erw [hmk3]
    simp only [bindO_ok]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S3 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevRevNextSpec.«rev_rev_last») rfl rfl hb, by simp [hQo]⟩

/-- `0 < n` なら、`rev_rev_last(n)` は `n - 1` を返す。 -/
theorem rev_rev_last_pos (k : Nat) (n : Int) (c : Ctx) (st : St) (hn : 0 < n)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table errMs (k + 8) "rev_rev_last" [.int n] c st = (.ok (.int (n - 1)), st') ∧ st'.out = st.out := by
  have h0 : n.toNat ≠ 0 := by omega
  have hl : lastOf n.toNat = .int (n - 1) := by
    simp only [lastOf, h0, ite_false, Value.int.injEq]
    omega
  rw [← hl]
  exact rev_rev_last_call k n c st hfuel hmode

end SpinelSem.Specs.EnumeratorRevRevNextSpec
