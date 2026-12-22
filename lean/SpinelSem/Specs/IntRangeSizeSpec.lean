import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntRangeSizeSpec
import SpinelSem.RangeSizeLemmas
import SpinelSem.Specs.EnumeratorSizeSpec

/-!
# tests/programs/int_range_size_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntRangeSizeSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntRangeSizeSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntRangeSizeSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntRangeSizeSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_range_size_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntRangeSizeSpec.program =
      { stdout := "10\n0\n5\n0\n4\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumeratorSizeSpec (fits_small)

/-- int_range_size_spec.rb のメソッド表。 -/
def irMs : Methods := [IntRangeSizeSpec.«span», IntRangeSizeSpec.«gap», IntRangeSizeSpec.«groups»]

theorem irMs_free : EnumrFree irMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem irMs_nodef (f : String) (hf : f ∈ ["Range#each_slice", "Enumerator#size"]) : NoDef irMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`span` の仕様**: `span(a, b)`（`(a..b).size`）は、`a` から `b` までの Integer の数 `max (b - a + 1) 0` を返し、出力とヒープを変えない。
前提は `|a|`・`|b|` が `2^61` より小さいこと（Spinel モードであふれないため）。 -/
theorem span_call (k : Nat) (a b : Int) (c : Ctx) (st : St) (ha : -2 ^ 61 < a ∧ a < 2 ^ 61) (hb : -2 ^ 61 < b ∧ b < 2 ^ 61) :
    ∃ st', table irMs (k + 1) "span" [.int a, .int b] c st = (.ok (.int (max (b - a + 1) 0)), st') ∧
      st'.out = st.out ∧ st'.heap = st.heap := by
  have hs : rangeSize a b false = max (b - a + 1) 0 := by rw [rangeSize_eq]; simp
  have hfit : Fits c.mode (rangeSize a b false) := fits_small (by omega) (by omega)
  have hbody : denote (table irMs k) IntRangeSizeSpec.«span».body c
      { st with env := ["a", "b"].zip [Value.int a, .int b] } =
        (.ok (.int (max (b - a + 1) 0)), { st with env := ["a", "b"].zip [Value.int a, .int b] }) := by
    rw [IntRangeSizeSpec.Code.«span_eq»]
    simp only [IntRangeSizeSpec.Code.«span», RubyM.bind_run, var_run, bindO_ok]
    simp only [show Env.lookup (["a", "b"].zip [Value.int a, .int b]) "a" = .int a from rfl,
      show Env.lookup (["a", "b"].zip [Value.int a, .int b]) "b" = .int b from rfl, rangeM_run, bindO_ok]
    rw [dispatch_range_size _ _ _ _ _ _ hfit, hs]
  exact ⟨_, table_call (m := IntRangeSizeSpec.«span») rfl rfl hbody, rfl, rfl⟩

/-- **`gap` の仕様**: `gap(a, b)`（`(a...b).size`）は、`a` から `b` の手前までの Integer の数 `max (b - a) 0` を返し、出力とヒープを変えない。 -/
theorem gap_call (k : Nat) (a b : Int) (c : Ctx) (st : St) (ha : -2 ^ 61 < a ∧ a < 2 ^ 61) (hb : -2 ^ 61 < b ∧ b < 2 ^ 61) :
    ∃ st', table irMs (k + 1) "gap" [.int a, .int b] c st = (.ok (.int (max (b - a) 0)), st') ∧
      st'.out = st.out ∧ st'.heap = st.heap := by
  have hs : rangeSize a b true = max (b - a) 0 := by rw [rangeSize_eq]; simp; omega
  have hfit : Fits c.mode (rangeSize a b true) := fits_small (by omega) (by omega)
  have hbody : denote (table irMs k) IntRangeSizeSpec.«gap».body c
      { st with env := ["a", "b"].zip [Value.int a, .int b] } =
        (.ok (.int (max (b - a) 0)), { st with env := ["a", "b"].zip [Value.int a, .int b] }) := by
    rw [IntRangeSizeSpec.Code.«gap_eq»]
    simp only [IntRangeSizeSpec.Code.«gap», RubyM.bind_run, var_run, bindO_ok]
    simp only [show Env.lookup (["a", "b"].zip [Value.int a, .int b]) "a" = .int a from rfl,
      show Env.lookup (["a", "b"].zip [Value.int a, .int b]) "b" = .int b from rfl, rangeM_run, bindO_ok]
    rw [dispatch_range_size _ _ _ _ _ _ hfit, hs]
  exact ⟨_, table_call (m := IntRangeSizeSpec.«gap») rfl rfl hbody, rfl, rfl⟩

/-- **`groups` の仕様**: `0 < w` について、`groups(n, w)`（`(1..n).each_slice(w).size`）は、1 から `n` までを `w` 個ずつに分けたときの
組の数 `(max n 0 + w - 1) / w` を返す。出力は変えない。前提は `n`・`w` が `2^61` より小さいこと。 -/
theorem groups_call (k : Nat) (n w : Int) (c : Ctx) (st : St) (hn : n < 2 ^ 61) (hw : 0 < w) (hw' : w < 2 ^ 61) :
    ∃ st', table irMs (k + 5) "groups" [.int n, .int w] c st = (.ok (.int ((max n 0 + w - 1) / w)), st') ∧
      st'.out = st.out := by
  let E1 : Env := [("n", .int n), ("k", .int w)]
  obtain ⟨fs1, hmk, hg1, hr1, hm1, hg⟩ := range_each_slice_enumr (ms := irMs) (k := k + 2) (lo := 1) (up := n) (x := false)
    (c := c) (n := w) (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) irMs_free
    (irMs_nodef _ (by simp)) hw (by omega)
  have hs : rangeSize 1 n false = max n 0 := by rw [rangeSize_eq]; simp
  have hd0 : 0 ≤ (max n 0 + (w - 1)).fdiv w := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.ediv_nonneg (by omega) (by omega)
  have hd1 : (max n 0 + (w - 1)).fdiv w ≤ max n 0 + (w - 1) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.ediv_le_self _ (by omega)
  have hbody : ∃ S2, denote (table irMs (k + 4)) IntRangeSizeSpec.«groups».body c
      { st with env := ["n", "k"].zip [Value.int n, .int w] } =
        (.ok (.int ((max n 0 + w - 1) / w)), S2) ∧ S2.out = st.out := by
    rw [IntRangeSizeSpec.Code.«groups_eq»]
    simp only [IntRangeSizeSpec.Code.«groups», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["n", "k"].zip [Value.int n, .int w]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "n" = .int n from rfl, show Env.lookup E1 "k" = .int w from rfl,
      lit_run (fits_small (m := c.mode) (v := 1) (by decide) (by decide)), rangeM_run, bindO_ok]
    erw [hmk]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    rw [enumr_slice_size_range (k := k + 2) (irMs_nodef _ (by simp)) hg1 hr1 hm1 hg hw
      (by rw [hs]; exact fits_small (by omega) (by omega)) (fits_small (by omega) (by omega))
      (by rw [hs]; exact fits_small (by omega) (by omega)) (by rw [hs]; exact fits_small (by omega) (by omega))]
    refine ⟨{ env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames }, ?_, rfl⟩
    rw [hs, Int.fdiv_eq_ediv_of_nonneg _ (by omega), show max n 0 + w - 1 = max n 0 + (w - 1) by omega]
  obtain ⟨S2, hbody, ho⟩ := hbody
  exact ⟨_, table_call (m := IntRangeSizeSpec.«groups») rfl rfl hbody, ho⟩

end SpinelSem.Specs.IntRangeSizeSpec
