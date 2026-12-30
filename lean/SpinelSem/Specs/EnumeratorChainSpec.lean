import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorChainSpec
import SpinelSem.EnumrChainLemmas
import SpinelSem.Specs.EnumeratorSizeSpec

/-!
# tests/programs/enumerator_chain_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorChainSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorChainSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorChainSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorChainSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_chain_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorChainSpec.program =
      { stdout := "3\n2\n0\n0\n3\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumeratorSizeSpec (fits_small)

/-- enumerator_chain_spec.rb のメソッド表。 -/
def ecMs : Methods := [EnumeratorChainSpec.«pair_count», EnumeratorChainSpec.«window_count»]

theorem ecMs_free : EnumrFree ecMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ecMs_nodef (f : String)
    (hf : f ∈ ["Integer#times", "Enumerator#size", "Enumerator#each_slice", "Enumerator#each_cons"]) : NoDef ecMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`pair_count` の仕様**: `pair_count(n)`（`n.times.each_slice(2).size`）は、0 から `n - 1` までを2つずつ組にしたときの組の数
`(max n 0 + 1) / 2` を返す（`n` が負なら 0）。出力は変えない。前提は `n < 2^61`（Spinel モードであふれないため）。 -/
theorem pair_count_call (k : Nat) (n : Int) (c : Ctx) (st : St) (hn : n < 2 ^ 61) :
    ∃ st', table ecMs (k + 5) "pair_count" [.int n] c st = (.ok (.int ((max n 0 + 1) / 2)), st') ∧
      st'.out = st.out := by
  let E1 : Env := [("n", .int n)]
  obtain ⟨fs1, hmk1, hE1, hu1⟩ := times_enumr_sized (ms := ecMs) (k := k + 2) (n := n) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) ecMs_free (ecMs_nodef _ (by simp))
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  obtain rfl : fs1 = g1 := by simpa [fieldsGet] using hg1
  obtain ⟨fs2, hmk2, hg2, hr2, hm2, ha2, -, -, -, hu2⟩ := enumr_each_slice_enumr_sized (ms := ecMs) (k := k + 2) (b := st.heap.length)
    (c := c) (n := 2) (st := { env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames })
    ecMs_free (ecMs_nodef _ (by simp)) (by decide) (by decide)
  have hm0 : 0 ≤ max n 0 := by omega
  have hm1' : max n 0 < 2 ^ 61 := by omega
  have hb : ∃ S2, denote (table ecMs (k + 4)) EnumeratorChainSpec.«pair_count».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (.int ((max n 0 + 1) / 2)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorChainSpec.Code.«pair_count_eq»]
    simp only [EnumeratorChainSpec.Code.«pair_count», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["n"].zip [Value.int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk1]
    simp only [bindO_ok, lit_run (fits_small (m := c.mode) (v := 2) (by decide) (by decide))]
    erw [hmk2]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    let S3 : St := { env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1] ++ [HeapObj.fields fs2],
                     frames := st.frames }
    have hg1' : fieldsGet (enumrSizeSt (st.heap ++ [HeapObj.fields fs1]).length S3).heap st.heap.length = some fs1 :=
      fieldsGet_append_list hg1 [HeapObj.fields fs2]
    erw [enumr_slice_size_enumr (k := k + 2) (m := max n 0) (st := S3) (ecMs_nodef _ (by simp)) hg2 hr2 hm2 ha2
      (enumr_times_size (k := k + 1) (ecMs_nodef _ (by simp)) hg1' hr1 hm1 hu1) (by decide)
      (fits_small (by decide) (by decide)) (fits_small (by omega) (by omega))
      (fits_small (by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; have := Int.ediv_nonneg (a := max n 0 + (2 - 1)) (b := 2) (by omega) (by omega); omega)
        (by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; have := Int.ediv_le_self (max n 0 + (2 - 1)) (by omega : (0 : Int) ≤ max n 0 + (2 - 1)); omega)) hu2]
    refine ⟨S3, ?_, rfl⟩
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    simp
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorChainSpec.«pair_count») rfl rfl hb, ho⟩

/-- **`window_count` の仕様**: 配列 `xs`（番地 `pa`）と `0 < k'` について、`window_count(xs, k')`（`xs.each.each_cons(k').size`）は、
幅 `k'` の窓の数 `max (長さ + 1 - k') 0` を返す。出力は変えない。前提は長さと `k'` が `2^61` より小さいこと。 -/
theorem window_count_call (k pa : Nat) (xs : List Value) (w : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hw : 0 < w) (hw' : w < 2 ^ 61) (hl : xs.length < 2 ^ 61) :
    ∃ st', table ecMs (k + 5) "window_count" [.ref "Array" pa, .int w] c st =
      (.ok (.int (max (xs.length + 1 - w) 0)), st') ∧ st'.out = st.out := by
  let E1 : Env := [("a", Value.ref "Array" pa), ("k", .int w)]
  obtain ⟨fs1, hmk1, hE1, hu1⟩ := arr_each_enumr_sized (ms := ecMs) (k := k + 2) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) ecMs_free
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  obtain rfl : fs1 = g1 := by simpa [fieldsGet] using hg1
  obtain ⟨fs2, hmk2, hg2, hr2, hm2, ha2, -, -, -, hu2⟩ := enumr_each_cons_enumr_sized (ms := ecMs) (k := k + 2) (b := st.heap.length)
    (c := c) (n := w) (st := { env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames })
    ecMs_free (ecMs_nodef _ (by simp)) hw (by omega)
  have hl' : ((xs.length : Nat) : Int) < 2 ^ 61 := by exact_mod_cast hl
  have hb : ∃ S2, denote (table ecMs (k + 4)) EnumeratorChainSpec.«window_count».body c
      { st with env := ["a", "k"].zip [Value.ref "Array" pa, .int w] } =
        (.ok (.int (max (xs.length + 1 - w) 0)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorChainSpec.Code.«window_count_eq»]
    simp only [EnumeratorChainSpec.Code.«window_count», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["a", "k"].zip [Value.ref "Array" pa, .int w]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "a" = .ref "Array" pa from rfl]
    erw [hmk1]
    simp only [bindO_ok]
    erw [hmk2]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    let S3 : St := { env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1] ++ [HeapObj.fields fs2],
                     frames := st.frames }
    have hg1' : fieldsGet (enumrSizeSt (st.heap ++ [HeapObj.fields fs1]).length S3).heap st.heap.length = some fs1 :=
      fieldsGet_append_list hg1 [HeapObj.fields fs2]
    have hsel : caseSelect c.mode (.sym "each") enumrSizePats = .ok 9 := by cases c.mode <;> rfl
    have hxs : arrGet (enumrSizeSt (st.heap ++ [HeapObj.fields fs1]).length S3).heap pa = some xs :=
      arrGet_append_list (arrGet_append_list ha _) _
    erw [enumr_cons_size_enumr (k := k + 2) (m := xs.length) (st := S3) (ecMs_nodef _ (by simp)) hg2 hr2 hm2 ha2
      (enumr_size_arr (k := k + 1) (ecMs_nodef _ (by simp)) hg1' hr1 hm1 (by decide) hu1 hsel hxs)
      (fits_small (by omega) (by omega)) (fits_small (by omega) (by omega)) hu2]
    refine ⟨S3, ?_, rfl⟩
    rw [show (xs.length : Int) + 1 - w = xs.length + (1 - w) by omega]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorChainSpec.«window_count») rfl rfl hb, ho⟩

end SpinelSem.Specs.EnumeratorChainSpec
