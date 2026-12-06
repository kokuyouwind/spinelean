import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorChainNextSpec
import SpinelSem.EnumrSliceNextLemmas

/-!
# tests/programs/enumerator_chain_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorChainNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorChainNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorChainNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorChainNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_chain_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorChainNextSpec.program =
      { stdout := "3\n2\n0\n0\n[0, 1]\n[0, 1]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階126: `n.times.each_slice(w)` の Enumerator の `next`

`n.times` の Enumerator を作る `times_enumr`、その `each_slice(w)` の Enumerator を作る `enumr_each_slice_enumr`（段階124）と、
`next` の補題 `times_slice_next`・`times_slice_next_end`（EnumrSliceNextLemmas.lean）を組み合わせる。
-/

/-- enumerator_chain_next_spec.rb のメソッド表。 -/
def ecnMs : Methods := [EnumeratorChainNextSpec.«slice_count», EnumeratorChainNextSpec.«first_slice»]

theorem ecnMs_free : EnumrFree ecnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ecnMs_nodef (f : String)
    (hf : f ∈ ["Integer#times", "Enumerator#each_slice", "Enumerator#each_slice&", "Enumerator#%restartable", "%loop&"]) :
    NoDef ecnMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `n.times.each_slice(w)` を作る: 番地 `st.heap.length` に `n.times` の Enumerator、その次の番地に
`each_slice(w)` の Enumerator（位置 0）を作る。 -/
theorem times_each_slice_mk {k : Nat} {n : Int} {w : Nat} {c : Ctx} {st : St} (hw : 0 < w) (hw' : w < 2 ^ 62) :
    ∃ fsa fsb, dispatch (table ecnMs (k + 2)) (.int n) "times" [] c st =
        (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fsa] }) ∧
      dispatch (table ecnMs (k + 2)) (.ref "Enumerator" st.heap.length) "each_slice" [.int w] c
          { st with heap := st.heap ++ [.fields fsa] } =
        (.ok (.ref "Enumerator" (st.heap.length + 1)), { st with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }) ∧
      fieldsGet (st.heap ++ [.fields fsa] ++ [.fields fsb]) st.heap.length = some fsa ∧
      Env.lookup fsa enumrRecv = .int n ∧ Env.lookup fsa enumrMeth = .sym "times" ∧
      EnumSt (st.heap ++ [.fields fsa] ++ [.fields fsb]) (st.heap.length + 1) (.ref "Enumerator" st.heap.length)
        (.sym "each_slice") (.int w) 0 none := by
  obtain ⟨fsa, hmk1, ga, hga, hra, hma, -⟩ := times_enumr (ms := ecnMs) (k := k) (n := n) (c := c) (st := st) ecnMs_free
    (ecnMs_nodef _ (by simp))
  obtain ⟨fsb, hmk2, hgb, hrb, hmb, hab, hpb, hdb, hkb⟩ := enumr_each_slice_enumr (ms := ecnMs) (k := k) (b := st.heap.length)
    (c := c) (n := w) (st := { st with heap := st.heap ++ [.fields fsa] }) ecnMs_free (ecnMs_nodef _ (by simp))
    (by omega) (by omega)
  simp only [fieldsGet_append_self, Option.some.injEq] at hga
  subst hga
  refine ⟨fsa, fsb, hmk1, ?_, fieldsGet_append_list (by simp) _, hra, hma, fsb, ?_, hrb, hmb, hab, .inr ⟨rfl, hpb⟩, ?_, ?_⟩
  · simpa using hmk2
  · simpa using hgb
  · simp [hdb, Value.truthy]
  · simp [hkb, Value.truthy]

theorem sliceAt_times_zero (n : Int) (w : Nat) : sliceAt (timesVals n) w 0 = timesVals (min n w) := by
  simp only [sliceAt, timesVals, Nat.zero_mul, List.drop_zero, ← List.map_take, List.take_range]
  congr 2
  omega

/-- **`first_slice` の仕様**: `n > 0` なら、`first_slice(n, w)`（`n.times.each_slice(w).next`）は、最初の組
`[0, 1, …, min(n, w) - 1]` の新しい配列を返す。出力は変えない。
前提は `0 < w < 2^62` と、`n` が繰り返しの上限より小さいこと（Spinel モードでは組の数が Integer に収まること）。 -/
theorem first_slice_call (k : Nat) (n : Int) (w : Nat) (c : Ctx) (st : St) (hw : 0 < w) (hw' : w < 2 ^ 62) (hn : 0 < n)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ sliceLen n.toNat w < 9223372036854775807) :
    ∃ q st', table ecnMs (k + 6) "first_slice" [.int n, .int w] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some (timesVals (min n w)) ∧ st'.out = st.out := by
  let E1 : Env := [("n", .int n), ("w", .int (w : Int))]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, hmk1, hmk2, hfa, hra, hma, hE⟩ := times_each_slice_mk (k := k + 3) (n := n) (c := c) (st := S0) hw hw'
  let S2 : St := { S0 with heap := st.heap ++ [.fields fsa] ++ [.fields fsb] }
  have hil : 0 < sliceLen (timesVals n).length w := by
    rw [lt_sliceLen_iff hw]; simp; omega
  obtain ⟨q, t, st', hnext, hq, -, ho, -, -, hlen, hrest⟩ := times_slice_next (k := k) (st := S2) ecnMs_free
    (ecnMs_nodef _ (by simp)) (ecnMs_nodef _ (by simp)) hE hfa hra hma hw hw' hil (by simpa using hfuel) (by simpa using hmode)
  have hqb : q ≠ st.heap.length + 1 := by
    rintro rfl
    have : (S2.heap ++ t)[st.heap.length + 1]? = some (.fields fsb) := by
      rw [List.getElem?_append_left (by simp [S2])]; simp [S2]
    simp [arrGet, this] at hq
  have hb : denote (table ecnMs (k + 5)) EnumeratorChainNextSpec.«first_slice».body c
      { st with env := ["n", "w"].zip [Value.int n, Value.int (w : Int)] } = (.ok (.ref "Array" q), st') := by
    rw [EnumeratorChainNextSpec.Code.«first_slice_eq»]
    simp only [EnumeratorChainNextSpec.Code.«first_slice», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["n", "w"].zip [Value.int n, Value.int (w : Int)]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    exact hnext
  refine ⟨q, _, table_call (m := EnumeratorChainNextSpec.«first_slice») rfl rfl hb, ?_, ho⟩
  rw [← sliceAt_times_zero]
  simp only [arrGet, hrest q hqb]
  simpa [arrGet] using hq

/-- **`slice_count` の仕様**: `slice_count(n, w)` は、`n.times.each_slice(w)` の Enumerator を `next` で最後まで回した回数、
つまり 0 から `n - 1` までを `w` 個ずつ組にしたときの組の数 `sliceLen n.toNat w`（`n` が負なら 0 とみた `⌈n / w⌉`）を返す。出力は変えない。
前提は `0 < w < 2^62` と、`n` が繰り返しの上限より小さいこと（Spinel モードでは組の数が Integer に収まること）。 -/
theorem slice_count_call (k : Nat) (n : Int) (w : Nat) (c : Ctx) (st : St) (hw : 0 < w) (hw' : w < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ sliceLen n.toNat w < 9223372036854775807) :
    ∃ st', table ecnMs (k + 6) "slice_count" [.int n, .int w] c st = (.ok (.int (sliceLen n.toNat w)), st') ∧
      st'.out = st.out := by
  let L := sliceLen n.toNat w
  have hL : L ≤ n.toNat := by
    refine Nat.le_of_not_lt fun h => ?_
    have := (lt_sliceLen_iff hw).1 h
    have := Nat.le_mul_of_pos_right n.toNat hw
    omega
  have hfits := fits_of_hm (ys := List.replicate L Value.nil) (by simpa using hmode)
  let E1 : Env := [("n", .int n), ("w", .int (w : Int))]
  let S0 : St := { st with env := E1 }
  obtain ⟨fsa, fsb, hmk1, hmk2, hfa, hra, hma, hE0⟩ := times_each_slice_mk (k := k + 3) (n := n) (c := c) (st := S0) hw hw'
  let a := st.heap.length
  let b := st.heap.length + 1
  let T := table ecnMs (k + 5)
  have hdispE : ∀ s, dispatch T (.ref "Enumerator" b) "next" [] c s =
      table ecnMs (k + 5) "Enumerator#next" [.ref "Enumerator" b] c s := by
    intro s; rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
  let BODY : RubyM Value := do
    let _ ← dispatch T (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  let I : Nat → St → Prop := fun i s' => i ≤ L ∧ s'.out = st.out ∧ s'.env.lookup "e" = .ref "Enumerator" b ∧
    s'.env.lookup "cnt" = .int i ∧ EnumSt s'.heap b (.ref "Enumerator" a) (.sym "each_slice") (.int w) i none ∧
    fieldsGet s'.heap a = some fsa
  let Q : St → Prop := fun s' => s'.out = st.out ∧ s'.env.lookup "cnt" = .int L
  let H2 : Heap := st.heap ++ [.fields fsa] ++ [.fields fsb]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" b)) "cnt" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H2, frames := st.frames }
  have hstep : ∀ i s', I i s' → s'.frames = S2.frames →
      (∃ v s'', BODY c s' = (.ok v, s'') ∧ s''.frames = S2.frames ∧ I (i + 1) { s'' with env := restoreVars s'.env [] s''.env }) ∨
      (∃ m r s'', BODY c s' = (.error (.exc "StopIteration" m r), s'') ∧ s''.frames = S2.frames ∧
        Q { s'' with env := restoreVars s'.env [] s''.env, frames := S2.frames }) := by
    intro i s' ⟨hi, hso, hse, hsc, hE, hfa'⟩ hsf
    by_cases hlt : i < L
    · left
      obtain ⟨q, t, s1, hnext, -, he1, ho1, hf1, hE1, -, hrest⟩ := times_slice_next (k := k) (st := s') ecnMs_free
        (ecnMs_nodef _ (by simp)) (ecnMs_nodef _ (by simp)) hE hfa' hra hma hw hw' (by simpa using hlt)
        (by simpa using hfuel) (by simpa using hmode)
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by simp; omega); simpa using this
      have h1 : Fits c.mode 1 := by have := hfits 1 (by simp; omega); simpa using this
      refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "cnt" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE, he1, hsc, lit_run h1]
      · simp [hf1, hsf]
      · refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self]
        · have := fieldsGet_append_list hfa' t
          simp only [fieldsGet] at this ⊢
          rw [hrest a (by omega)]; exact this
    · right
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -⟩ := times_slice_next_end (k := k) (st := s') ecnMs_free
        (ecnMs_nodef _ (by simp)) (ecnMs_nodef _ (by simp)) hE hfa' hra hma hw hw' (by simp; omega)
        (by simpa using hfuel) (by simpa using hmode)
      refine ⟨"iteration reached an end", res, s1, ?_, hf1.trans hsf, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdispE, hnext]
        rfl
      · have hnl : i = L := by omega
        subst hnl
        refine ⟨by simp [ho1, hso], ?_⟩
        simp [restoreVars, he1, hsc]
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hI0 : I 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "cnt" by decide),
    Env.lookup_set_self], by simp [S2, E2, Env.lookup_set_self], hE0, hfa⟩
  obtain ⟨sF, hloop, hQo, hQn⟩ := loop_stops (ms := ecnMs) (k := k + 4) (ls := []) (body := BODY) (c := c)
    (st := S2) (ecnMs_nodef _ (by simp)) I Q (fun i s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumeratorChainNextSpec.«slice_count».body c
      { st with env := ["n", "w"].zip [Value.int n, Value.int (w : Int)] } = (.ok (.int L), sF) := by
    rw [EnumeratorChainNextSpec.Code.«slice_count_eq»]
    simp only [EnumeratorChainNextSpec.Code.«slice_count», RubyM.bind_run, var_run, bindO_ok, assign_run]
    have hz : (["n", "w"].zip [Value.int n, Value.int (w : Int)]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok, lit_run hz0]
    have hloop' : callBlockM T "%loop" [] (blockM [] [] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQn]
  exact ⟨_, table_call (m := EnumeratorChainNextSpec.«slice_count») rfl rfl hb, by simp [hQo]⟩

end SpinelSem.Specs.EnumeratorChainNextSpec
