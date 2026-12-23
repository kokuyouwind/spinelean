import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorRevChainNextSpec
import SpinelSem.EnumrRevChainLemmas

/-!
# tests/programs/enumerator_rev_chain_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorRevChainNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorRevChainNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorRevChainNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorRevChainNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_rev_chain_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorRevChainNextSpec.program =
      { stdout := "3\n2\n0\n0\n[4, 3]\n[1, 0]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `n.times.reverse_each.each_slice(w)` の Enumerator の `next`

`n.times` の Enumerator を作る `times_enumr`、その `reverse_each` の Enumerator を作る `enumr_reverse_each_enumr`、
その `each_slice(w)` の Enumerator を作る `enumr_each_slice_enumr` と、`next` の補題 `times_rev_slice_next`・
`times_rev_slice_next_end`（EnumrRevChainLemmas.lean）を組み合わせる。
-/

/-- enumerator_rev_chain_next_spec.rb のメソッド表。 -/
def ercMs : Methods := [EnumeratorRevChainNextSpec.«rev_slice_count», EnumeratorRevChainNextSpec.«first_rev_slice»]

theorem ercMs_free : EnumrFree ercMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ercMs_nodef (f : String)
    (hf : f ∈ ["Integer#times", "Enumerator#reverse_each", "Enumerator#reverse_each&", "Enumerator#each_slice",
      "Enumerator#each_slice&", "Enumerator#%restartable", "%loop&"]) :
    NoDef ercMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `n.times.reverse_each.each_slice(w)` を作る: 番地 `st.heap.length` に `n.times` の Enumerator、その次に `reverse_each` の
Enumerator、その次に `each_slice(w)` の Enumerator（位置 0）を作る。 -/
theorem times_rev_slice_mk {k : Nat} {n : Int} {w : Nat} {c : Ctx} {st : St} (hw : 0 < w) (hw' : w < 2 ^ 62) :
    ∃ fsa fsb fsd, dispatch (table ercMs (k + 2)) (.int n) "times" [] c st =
        (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fsa] }) ∧
      dispatch (table ercMs (k + 2)) (.ref "Enumerator" st.heap.length) "reverse_each" [] c
          { st with heap := st.heap ++ [.fields fsa] } =
        (.ok (.ref "Enumerator" (st.heap.length + 1)), { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) ∧
      dispatch (table ercMs (k + 2)) (.ref "Enumerator" (st.heap.length + 1)) "each_slice" [.int w] c
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)),
          { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd] }) ∧
      fieldsGet (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) st.heap.length = some fsa ∧
      Env.lookup fsa enumrRecv = .int n ∧ Env.lookup fsa enumrMeth = .sym "times" ∧
      fieldsGet (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) (st.heap.length + 1) = some fsb ∧
      Env.lookup fsb enumrRecv = .ref "Enumerator" st.heap.length ∧ Env.lookup fsb enumrMeth = .sym "reverse_each" ∧
      EnumSt (st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd]) (st.heap.length + 2)
        (.ref "Enumerator" (st.heap.length + 1)) (.sym "each_slice") (.int w) 0 none := by
  obtain ⟨fsa, hmk1, ga, hga, hra, hma, -⟩ := times_enumr (ms := ercMs) (k := k) (n := n) (c := c) (st := st) ercMs_free
    (ercMs_nodef _ (by simp))
  obtain ⟨fsb, hmk2, hgb, hrb, hmb, -⟩ := enumr_reverse_each_enumr (ms := ercMs) (k := k) (b := st.heap.length)
    (c := c) (st := { st with heap := st.heap ++ [.fields fsa] }) ercMs_free (ercMs_nodef _ (by simp))
  obtain ⟨fsd, hmk3, hgd, hrd, hmd, had, hpd, hdd, hkd⟩ := enumr_each_slice_enumr (ms := ercMs) (k := k)
    (b := st.heap.length + 1) (c := c) (n := w) (st := { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] })
    ercMs_free (ercMs_nodef _ (by simp)) (by omega) (by omega)
  simp -implicitDefEqProofs only [fieldsGet_append_self, Option.some.injEq] at hga
  subst hga
  refine ⟨fsa, fsb, fsd, hmk1, by simpa using hmk2, by simpa using hmk3, ?_, hra, hma, ?_, hrb, hmb,
    fsd, ?_, hrd, hmd, had, .inr ⟨rfl, hpd⟩, ?_, ?_⟩
  · exact fieldsGet_append_list (fieldsGet_append_list (by simp) _) _
  · exact fieldsGet_append_list (by simpa using hgb) _
  · simpa using hgd
  · simp [hdd, Value.truthy]
  · simp [hkd, Value.truthy]

/-- **`first_rev_slice` の仕様**: `n > 0` なら、`first_rev_slice(n, w)`（`n.times.reverse_each.each_slice(w).next`）は、
最初の組 `[n - 1, n - 2, …]`（`n - 1` から 0 までの先頭 `w` 個）の新しい配列を返す。出力は変えない。
前提は `0 < w < 2^62` と、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem first_rev_slice_call (k : Nat) (n : Int) (w : Nat) (c : Ctx) (st : St) (hw : 0 < w) (hw' : w < 2 ^ 62) (hn : 0 < n)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ q st', table ercMs (k + 8) "first_rev_slice" [.int n, .int w] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some ((timesVals n).reverse.take w) ∧ st'.out = st.out := by
  let E1 : Env := [("n", .int n), ("w", .int (w : Int))]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsd, hmk1, hmk2, hmk3, hfa, hra, hma, hfb, hrb, hmb, hE⟩ :=
    times_rev_slice_mk (k := k + 5) (n := n) (c := c) (st := S0) hw hw'
  let S3 : St := { S0 with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] ++ [.fields fsd] }
  have hil : 0 < sliceLen n.toNat w := by
    rw [lt_sliceLen_iff hw]; omega
  obtain ⟨q, t, st', hnext, hq, -, ho, -, -, hlen, hrest⟩ := times_rev_slice_next (k := k) (st := S3) ercMs_free
    (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) hE hfb hrb hmb hfa hra hma hw hw' hil
    hfuel hmode
  have hqd : q ≠ st.heap.length + 2 := by
    rintro rfl
    have : (S3.heap ++ t)[st.heap.length + 2]? = some (.fields fsd) := by
      rw [List.getElem?_append_left (by simp [S3])]; simp [S3]
    simp [arrGet, this] at hq
  have hb : denote (table ercMs (k + 7)) EnumeratorRevChainNextSpec.«first_rev_slice».body c
      { st with env := ["n", "w"].zip [Value.int n, Value.int (w : Int)] } = (.ok (.ref "Array" q), st') := by
    rw [EnumeratorRevChainNextSpec.Code.«first_rev_slice_eq»]
    simp -implicitDefEqProofs only [EnumeratorRevChainNextSpec.Code.«first_rev_slice», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["n", "w"].zip [Value.int n, Value.int (w : Int)]) = E1 := rfl
    rw [hz]
    simp -implicitDefEqProofs only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk2]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk3]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    exact hnext
  refine ⟨q, _, table_call (m := EnumeratorRevChainNextSpec.«first_rev_slice») rfl rfl hb, ?_, ho⟩
  have h0 : sliceAt (timesVals n).reverse w 0 = (timesVals n).reverse.take w := by simp [sliceAt]
  rw [← h0]
  simp -implicitDefEqProofs only [arrGet, hrest q hqd]
  simpa [arrGet] using hq

/-- **`rev_slice_count` の仕様**: `rev_slice_count(n, w)` は、`n.times.reverse_each.each_slice(w)` の Enumerator を `next` で
最後まで回した回数、つまり `n - 1` から 0 までを `w` 個ずつ組にしたときの組の数 `sliceLen n.toNat w` を返す。出力は変えない。
前提は `0 < w < 2^62` と、`n` が繰り返しの上限より小さいこと（Spinel モードでは `n` が Integer に収まること）。 -/
theorem rev_slice_count_call (k : Nat) (n : Int) (w : Nat) (c : Ctx) (st : St) (hw : 0 < w) (hw' : w < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table ercMs (k + 8) "rev_slice_count" [.int n, .int w] c st = (.ok (.int (sliceLen n.toNat w)), st') ∧
      st'.out = st.out := by
  let L := sliceLen n.toNat w
  have hL : L ≤ n.toNat := sliceLen_le hw
  have hfits := fits_of_n hmode
  let E1 : Env := [("n", .int n), ("w", .int (w : Int))]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, fsd, hmk1, hmk2, hmk3, hfa, hra, hma, hfb, hrb, hmb, hE0⟩ :=
    times_rev_slice_mk (k := k + 5) (n := n) (c := c) (st := S0) hw hw'
  let a := st.heap.length
  let b := st.heap.length + 1
  let d := st.heap.length + 2
  let T := table ercMs (k + 7)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" d) "next" [] c s =
      table ercMs (k + 7) "Enumerator#next" [.ref "Enumerator" d] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    let _ ← dispatch T (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" d ∧
    s'.env.lookup "cnt" = .int i ∧ EnumSt s'.heap d (.ref "Enumerator" b) (.sym "each_slice") (.int w) i none ∧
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
      obtain ⟨q, t, s1, hnext, -, he1, ho1, hf1, hE1, -, hrest⟩ := times_rev_slice_next (k := k) (st := s') ercMs_free
        (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma hw hw'
        hlt hfuel hmode
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have h1 : Fits c.mode 1 := by have := hfits 1 (by omega); simpa using this
      refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "cnt" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hsc, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
        · have := fieldsGet_append_list hfa' t
          simp -implicitDefEqProofs only [fieldsGet] at this ⊢
          rw [hrest a (by omega)]; exact this
        · have := fieldsGet_append_list hfb' t
          simp -implicitDefEqProofs only [fieldsGet] at this ⊢
          rw [hrest b (by omega)]; exact this
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_rev_slice_next_end (k := k) (st := s') ercMs_free
        (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) (ercMs_nodef _ (by simp)) hE hfb' hrb hmb hfa' hra hma hw hw'
        (by omega) hfuel hmode
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp -implicitDefEqProofs only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsc]
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hI0 : I 0 S3 := ⟨Nat.zero_le _, rfl, by simp [S3, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide),
    Env.lookup_set_self], by simp [S3, E2, Env.lookup_set_self], hE0, hfa, hfb⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := ercMs) (k := k + 6) (ls := []) (body := BODY) (c := c)
    (st := S3) (ercMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorRevChainNextSpec.«rev_slice_count».body c
      { st with env := ["n", "w"].zip [Value.int n, Value.int (w : Int)] } = (.ok (.int L), sF) := by
    rw [EnumeratorRevChainNextSpec.Code.«rev_slice_count_eq»]
    simp -implicitDefEqProofs only [EnumeratorRevChainNextSpec.Code.«rev_slice_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n", "w"].zip [Value.int n, Value.int (w : Int)]) = E1 := rfl
    rw [hz]
    simp -implicitDefEqProofs only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk2]
    simp -implicitDefEqProofs only [bindO_ok]
    erw [hmk3]
    simp -implicitDefEqProofs only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S3 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorRevChainNextSpec.«rev_slice_count») rfl rfl hb, by simp [hQo]⟩


end SpinelSem.Specs.EnumeratorRevChainNextSpec
