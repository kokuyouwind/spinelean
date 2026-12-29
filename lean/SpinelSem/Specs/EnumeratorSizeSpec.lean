import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorSizeSpec
import SpinelSem.EnumrSizeLemmas
import SpinelSem.MapWithIndexLemmas

/-!
# tests/programs/enumerator_size_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorSizeSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorSizeSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorSizeSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorSizeSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_size_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorSizeSpec.program =
      { stdout := "4\n1\n3\n1\n0\n4\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- enumerator_size_spec.rb のメソッド表。 -/
def esMs : Methods := [EnumeratorSizeSpec.«grown_size», EnumeratorSizeSpec.«slices», EnumeratorSizeSpec.«windows»]

theorem esMs_free : EnumrFree esMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esMs_nodef (f : String) (hf : f ∈ ["Array#map", "Enumerator#size", "Array#each_slice", "Array#each_cons"]) :
    NoDef esMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`grown_size` の仕様**: 配列 `xs`（番地 `pa`）について、`grown_size(xs, x)`（`e = xs.map; xs.push(x); e.size`）は、
`push` したあとの長さ `xs.length + 1` を返す（Enumerator の `size` は呼んだ時点の受け手で数える）。出力は変えない。 -/
theorem grown_size_call (k pa : Nat) (xs : List Value) (x : Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) :
    ∃ st', table esMs (k + 5) "grown_size" [.ref "Array" pa, x] c st = (.ok (.int (xs.length + 1)), st') ∧
      st'.out = st.out := by
  let E1 : Env := [("a", Value.ref "Array" pa), ("x", x)]
  obtain ⟨fs1, hmap, hE1, hu1⟩ := arr_map_enumr_sized (ms := esMs) (k := k + 2) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) esMs_free (esMs_nodef _ (by simp))
  obtain ⟨g1, hg1, hr1, hm1, hg, -⟩ := hE1
  obtain rfl : fs1 = g1 := by simpa [fieldsGet] using hg1
  have hb : ∃ S2, denote (table esMs (k + 4)) EnumeratorSizeSpec.«grown_size».body c
      { st with env := ["a", "x"].zip [Value.ref "Array" pa, x] } = (.ok (.int (xs.length + 1)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorSizeSpec.Code.«grown_size_eq»]
    simp only [EnumeratorSizeSpec.Code.«grown_size», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["a", "x"].zip [Value.ref "Array" pa, x]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "a" = .ref "Array" pa from rfl]
    erw [hmap]
    simp [assign, Env.set, E1, Env.lookup, List.lookup, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO,
      arrGet_append_list ha, allocName, methodKey]
    have hpa : pa < st.heap.length := arrGet_lt ha
    have hpa1 : pa < (st.heap ++ [HeapObj.fields fs1]).length := by simp; omega
    have hf' : fieldsGet ((st.heap ++ [HeapObj.fields fs1]).set pa (.arr (xs ++ [x]))) st.heap.length = some fs1 := by
      rw [fieldsGet_set_ne (by omega)]; exact hg1
    let S3 : St := { env := [("e", Value.ref "Enumerator" st.heap.length), ("a", Value.ref "Array" pa), ("x", x)],
                     out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames }
    refine ⟨S3.setHeap pa (.arr (xs ++ [x])), ?_, rfl⟩
    rw [enumr_size_arr (k := k + 2) (esMs_nodef _ (by simp)) hf' hr1 hm1 (by decide) hu1 (by cases c.mode <;> rfl)
      (arrGet_set_self hpa1 _)]
    simp; rfl
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorSizeSpec.«grown_size») rfl rfl hb, ho⟩

/-- `-2^62 ≤ v ≤ 2^62` ならどのモードでも整数に収まる。 -/
theorem fits_small {m : IntMode} {v : Int} (h0 : -2 ^ 62 ≤ v) (h1 : v ≤ 2 ^ 62) : Fits m v :=
  fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)

/-- **`slices` の仕様**: 配列 `xs`（番地 `pa`）と `0 < n` について、`slices(xs, n)`（`xs.each_slice(n).size`）は、
長さを `n` で割って切り上げた数を返す。出力は変えない。前提は長さと `n` が `2^61` より小さいこと（Spinel モードであふれないため。
`n` が `2^62` 以上なら意味論の対象外）。 -/
theorem slices_call (k pa : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hn : 0 < n) (hn' : n < 2 ^ 61) (hl : xs.length < 2 ^ 61) :
    ∃ st', table esMs (k + 5) "slices" [.ref "Array" pa, .int n] c st =
      (.ok (.int ((xs.length + n - 1) / n)), st') ∧ st'.out = st.out := by
  let E1 : Env := [("a", Value.ref "Array" pa), ("n", .int n)]
  obtain ⟨fs1, hmk, hg1, hr1, hm1, hg, hu1⟩ := arr_each_slice_enumr_sized (ms := esMs) (k := k + 2) (b := pa) (c := c) (n := n)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) esMs_free (esMs_nodef _ (by simp)) hn
    (by omega)
  have hl' : ((xs.length : Nat) : Int) < 2 ^ 61 := by exact_mod_cast hl
  have hd0 : 0 ≤ ((xs.length : Int) + (n - 1)).fdiv n := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.ediv_nonneg (by omega) (by omega)
  have hd1 : ((xs.length : Int) + (n - 1)).fdiv n ≤ (xs.length : Int) + (n - 1) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.ediv_le_self _ (by omega)
  have hb : ∃ S2, denote (table esMs (k + 4)) EnumeratorSizeSpec.«slices».body c
      { st with env := ["a", "n"].zip [Value.ref "Array" pa, .int n] } =
        (.ok (.int ((xs.length + n - 1) / n)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorSizeSpec.Code.«slices_eq»]
    simp only [EnumeratorSizeSpec.Code.«slices», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["a", "n"].zip [Value.ref "Array" pa, .int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "a" = .ref "Array" pa from rfl, show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    rw [enumr_slice_size_arr (k := k + 2) (esMs_nodef _ (by simp)) hg1 hr1 hm1 hg (arrGet_append_list ha _) hn
      (fits_small (by omega) (by omega)) (fits_small (by omega) (by omega)) (fits_small (by omega) (by omega)) hu1]
    refine ⟨{ env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames }, ?_, rfl⟩
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), show (xs.length : Int) + n - 1 = xs.length + (n - 1) by omega]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorSizeSpec.«slices») rfl rfl hb, ho⟩

/-- **`windows` の仕様**: 配列 `xs`（番地 `pa`）と `0 < n` について、`windows(xs, n)`（`xs.each_cons(n).size`）は、
幅 `n` の窓の数 `max (長さ + 1 - n) 0` を返す。出力は変えない。前提は長さと `n` が `2^61` より小さいこと。 -/
theorem windows_call (k pa : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hn : 0 < n) (hn' : n < 2 ^ 61) (hl : xs.length < 2 ^ 61) :
    ∃ st', table esMs (k + 5) "windows" [.ref "Array" pa, .int n] c st =
      (.ok (.int (max (xs.length + 1 - n) 0)), st') ∧ st'.out = st.out := by
  let E1 : Env := [("a", Value.ref "Array" pa), ("n", .int n)]
  obtain ⟨fs1, hmk, hg1, hr1, hm1, hg, hu1⟩ := arr_each_cons_enumr_sized (ms := esMs) (k := k + 2) (b := pa) (c := c) (n := n)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) esMs_free (esMs_nodef _ (by simp)) hn
    (by omega)
  have hl' : ((xs.length : Nat) : Int) < 2 ^ 61 := by exact_mod_cast hl
  have hb : ∃ S2, denote (table esMs (k + 4)) EnumeratorSizeSpec.«windows».body c
      { st with env := ["a", "n"].zip [Value.ref "Array" pa, .int n] } =
        (.ok (.int (max (xs.length + 1 - n) 0)), S2) ∧ S2.out = st.out := by
    rw [EnumeratorSizeSpec.Code.«windows_eq»]
    simp only [EnumeratorSizeSpec.Code.«windows», RubyM.bind_run, var_run, bindO_ok]
    have hz : (["a", "n"].zip [Value.ref "Array" pa, .int n]) = E1 := rfl
    rw [hz]
    simp only [show Env.lookup E1 "a" = .ref "Array" pa from rfl, show Env.lookup E1 "n" = .int n from rfl]
    erw [hmk]
    simp only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    rw [enumr_cons_size_arr (k := k + 2) (esMs_nodef _ (by simp)) hg1 hr1 hm1 hg (arrGet_append_list ha _)
      (fits_small (by omega) (by omega)) (fits_small (by omega) (by omega)) hu1]
    refine ⟨{ env := E1, out := st.out, heap := st.heap ++ [HeapObj.fields fs1], frames := st.frames }, ?_, rfl⟩
    rw [show (xs.length : Int) + 1 - n = xs.length + (1 - n) by omega]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumeratorSizeSpec.«windows») rfl rfl hb, ho⟩

end SpinelSem.Specs.EnumeratorSizeSpec
