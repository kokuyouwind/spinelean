import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BinarySearch
import SpinelSem.HeapLemmas

/-!
# tests/programs/binary_search.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BinarySearch.Code.<メソッド名>`）と、
それが評価器と一致すること（`BinarySearch.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BinarySearch.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BinarySearch

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/binary_search.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BinarySearch.program =
      { stdout := "3\n0\n6\n-1\n-1\n-1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階4: ヒープ・配列・ブロックを使う Ruby のプログラムの定理

`tests/programs/binary_search.rb`（二分探索）、`tests/programs/insertion_sort.rb`（その場で並べ替える挿入ソート）、
`tests/programs/stack.rb`（配列を中に持つスタックのクラス）を Ruby のまま書き、仕様をここで証明する。
流れは段階1〜3と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について仕様を示す。
ヒープは分離論理を使わず、番地と中身をそのまま書く（docs/decisions/2026-11-30-heap-array-block.md）。
-/

/-! ## 二分探索（binary_search.rb） -/

/-- 二分探索の仕様: 結果が 0 以上なら、その位置の要素は `x` で、それより前の要素はすべて `x` より小さい（最初の位置）。
結果が -1 なら `x` は配列にない。 -/
def BsearchSpec (xs : List Int) (x : Int) (r : Int) : Prop :=
  (∃ i : Nat, r = i ∧ i < xs.length ∧ xs.getD i 0 = x ∧ ∀ j, j < i → xs.getD j 0 < x) ∨ (r = -1 ∧ x ∉ xs)

theorem getD_mem {xs : List Int} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem mem_getD {xs : List Int} {x : Int} (h : x ∈ xs) : ∃ i, i < xs.length ∧ xs.getD i 0 = x := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]⟩

theorem fdiv_two (a b : Nat) : Int.fdiv ((a : Int) + (b : Int)) 2 = (((a + b) / 2 : Nat) : Int) := by
  rw [← Int.natCast_add, Int.ofNat_fdiv]; rfl

/-- 探索の範囲 `[lo, hi)` を狭め終えた後の判定。前は x より小さく、`lo` から後ろは x 以上。 -/
theorem bsearch_final {xs : List Int} {x : Int} {lo : Nat} (hs : Sorted xs) (hlo : lo ≤ xs.length)
    (hl : ∀ j, j < lo → xs.getD j 0 < x) (hh : ∀ j, lo ≤ j → j < xs.length → x ≤ xs.getD j 0) :
    BsearchSpec xs x (if lo < xs.length ∧ xs.getD lo 0 = x then (lo : Int) else -1) := by
  by_cases h : lo < xs.length ∧ xs.getD lo 0 = x
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact .inl ⟨lo, rfl, h.1, h.2, hl⟩
  · rw [ite_eq_right h]
    refine .inr ⟨rfl, fun hm => ?_⟩
    obtain ⟨i, hi, he⟩ := mem_getD hm
    by_cases hil : i < lo
    · have := hl i hil; omega
    · have hlt : lo < xs.length := by omega
      have h1 := hh lo (Nat.le_refl _) hlt
      have hne : xs.getD lo 0 ≠ x := fun he' => h ⟨hlt, he'⟩
      -- 整列済みなので xs[lo] ≤ xs[i] = x。xs[lo] ≥ x と合わせて xs[lo] = x になり、仮定に反する
      have h2 := hs lo i (by omega) hi
      exact hne (by omega)

/-- `bsearch` の本体: 整列済みの整数の配列 `xs`（番地 `a`）について、`BsearchSpec` を満たす値を返し、出力もヒープも変えない。
Spinel モードでは `lo + hi` が int64 に収まるよう長さは 2^62 以下。while の上限は長さより大きいこと。 -/
theorem bsearch_body (xs : List Int) (x : Int) (a : Nat) (c : Ctx) (call : Callee) (st : St)
    (hs : Sorted xs) (ha : arrGet st.heap a = some (ints xs))
    (hm : c.mode = .cruby ∨ xs.length ≤ 2 ^ 62) (hfuel : xs.length < c.fuel) :
    ∃ r st', BinarySearch.Code.«bsearch» call c { st with env := [("a", .ref "Array" a), ("x", .int x)] } =
      (.ok (.int r), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) ∧ BsearchSpec xs x r := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hfit : ∀ z : Int, 0 ≤ z → z < 2 * (xs.length : Int) → Fits c.mode z := by
    intro z h0 h1
    rcases hm with h | h
    · exact .inl h
    · have : (xs.length : Int) ≤ 4611686018427387904 := by have := h; simp at this; omega
      exact fits_of_nonneg h0 (by omega)
  have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  simp only [BinarySearch.Code.«bsearch», RubyM.bind_run, bindO_ok, lit_run (hf 0 (by omega) (by omega)), assign_run,
    var_run, dispatch_array]
  simp only [Env.lookup_set_of_ne _ _ (show "a" ≠ "lo" by decide), Env.lookup_cons, Env.lookup_nil, ite_eq_left,
    dispatch_array]
  simp only [arr_size_run (h := ha), bindO_ok, assign_run, ints_length]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "a" = .ref "Array" a ∧
    s.env.lookup "x" = .int x ∧ ∃ lo hi : Nat, s.env.lookup "lo" = .int lo ∧ s.env.lookup "hi" = .int hi ∧
    lo ≤ hi ∧ hi ≤ xs.length ∧ (∀ j, j < lo → xs.getD j 0 < x) ∧ (∀ j, hi ≤ j → j < xs.length → x ≤ xs.getD j 0)
  let Q : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "a" = .ref "Array" a ∧
    s.env.lookup "x" = .int x ∧ ∃ lo : Nat, s.env.lookup "lo" = .int lo ∧
    lo ≤ xs.length ∧ (∀ j, j < lo → xs.getD j 0 < x) ∧ (∀ j, lo ≤ j → j < xs.length → x ≤ xs.getD j 0)
  let μ : St → Nat := fun s => match s.env.lookup "lo", s.env.lookup "hi" with
    | .int l, .int h => (h - l).toNat
    | _, _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], by simp [Env.lookup_set_of_ne, Env.lookup_cons],
      0, xs.length, by simp [Env.lookup_set_of_ne, Env.lookup_set_self], by simp [Env.lookup_set_self], by omega, Nat.le_refl _,
      fun j hj => absurd hj (by omega), fun j h1 h2 => absurd h2 (by omega)⟩
  case μ0 =>
    simp only [μ, Env.lookup_set_of_ne _ _ (show "lo" ≠ "hi" by decide), Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hheap, hsa, hsx, lo, hi, hlo, hhi, hle, hhn, hL, hH⟩
    refine ⟨.bool (decide ((lo : Int) < hi)), s, by simp [rubym, hlo, hhi], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : lo < hi := by exact_mod_cast hc
      have hadd : Fits c.mode ((lo : Int) + hi) := hfit _ (by omega) (by omega)
      let mid := (lo + hi) / 2
      have hmid1 : lo ≤ mid := by omega
      have hmid2 : mid < hi := by omega
      have hmidn : mid < xs.length := by omega
      have hmI : ((lo : Int) + hi) / 2 = (mid : Int) := by omega
      have hfd : Fits c.mode (Int.fdiv ((lo : Int) + hi) 2) := by
        rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), hmI]; exact hfit _ (by omega) (by omega)
      have hdiv : evalBinOp c.mode .div (.int ((lo : Int) + hi)) (.int 2) = .ok (.int mid) := by
        rw [evalBinOp_div (by decide) hfd, Int.fdiv_eq_ediv_of_nonneg _ (by decide), hmI]
      have hix : arrIndex (ints xs) (mid : Int) = .int (xs.getD mid 0) := arrIndex_ints xs hmidn
      by_cases hcmp : xs.getD mid 0 < x
      · have hadd1 : Fits c.mode ((mid : Int) + 1) := hfit _ (by omega) (by omega)
        refine ⟨.int ((mid : Int) + 1), { s with env := (s.env.set "mid" (.int mid)).set "lo" (.int ((mid : Int) + 1)) },
          ?_, ?_, ?_⟩
        · simp only [rubym, hlo, hhi, evalBinOp_add hadd, lit_run hc2, lit_run hc1, hdiv, Env.lookup_set_of_ne _ _ (show "a" ≠ "mid" by decide),
            Env.lookup_set_of_ne _ _ (show "x" ≠ "mid" by decide), Env.lookup_set_self, hsa, hsx, dispatch_array,
            arr_index_run (h := ha), hheap, hix, hcmp, decide_true, ite_true, evalBinOp_add hadd1]
        · refine ⟨hout, hheap, by simp [Env.lookup_set_of_ne, hsa], by simp [Env.lookup_set_of_ne, hsx],
            mid + 1, hi, by simp [Env.lookup_set_self], by simp [Env.lookup_set_of_ne, hhi], by omega, hhn, ?_, hH⟩
          intro j hj
          by_cases hjm : j = mid
          · rw [hjm]; exact hcmp
          · have := hs j mid (by omega) hmidn; omega
        · simp only [μ, Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "hi" ≠ "lo" by decide),
            Env.lookup_set_of_ne _ _ (show "hi" ≠ "mid" by decide), hlo, hhi]
          omega
      · refine ⟨.int mid, { s with env := (s.env.set "mid" (.int mid)).set "hi" (.int mid) }, ?_, ?_, ?_⟩
        · simp only [rubym, hlo, hhi, evalBinOp_add hadd, lit_run hc2, lit_run hc1, hdiv, Env.lookup_set_of_ne _ _ (show "a" ≠ "mid" by decide),
            Env.lookup_set_of_ne _ _ (show "x" ≠ "mid" by decide), Env.lookup_set_self, hsa, hsx, dispatch_array,
            arr_index_run (h := ha), hheap, hix, hcmp, decide_false, Bool.false_eq_true, ite_false]
        · refine ⟨hout, hheap, by simp [Env.lookup_set_of_ne, hsa], by simp [Env.lookup_set_of_ne, hsx],
            lo, mid, by simp [Env.lookup_set_of_ne, hlo], by simp [Env.lookup_set_self], by omega, by omega, hL, ?_⟩
          intro j hj hjn
          have := hs mid j hj hjn; omega
        · simp only [μ, Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "lo" ≠ "hi" by decide),
            Env.lookup_set_of_ne _ _ (show "lo" ≠ "mid" by decide), hlo, hhi]
          omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hge : hi ≤ lo := by exact_mod_cast hc
      exact ⟨hout, hheap, hsa, hsx, lo, hlo, by omega, hL, fun j h1 h2 => hH j (by omega) h2⟩
  obtain ⟨s', rfl, hout, hheap, hsa, hsx, lo, hlo, hln, hL, hH⟩ := hres
  have hfin := bsearch_final hs hln hL hH
  by_cases hl : lo < xs.length
  · have hix := arrIndex_ints xs hl
    by_cases he : xs.getD lo 0 = x
    · rw [ite_eq_left ⟨hl, he⟩] at hfin
      refine ⟨lo, s', ?_, by rw [hout, hheap], hfin⟩
      have hl' : (lo : Int) < xs.length := by omega
      simp only [rubym, hsa, hsx, hlo, dispatch_array, arr_size_run (h := ha), arr_index_run (h := ha), hheap,
        hix, ints_length, hl', he, decide_true, truthy_bool, ite_true, var_run]
    · rw [ite_eq_right (fun h => he h.2)] at hfin
      refine ⟨-1, s', ?_, by rw [hout, hheap], hfin⟩
      have hl' : (lo : Int) < xs.length := by omega
      simp only [rubym, hsa, hsx, hlo, dispatch_array, arr_size_run (h := ha), arr_index_run (h := ha), hheap,
        hix, ints_length, hl', he, decide_true, decide_false, truthy_bool, ite_true, Bool.false_eq_true, ite_false, lit_run hm1]
  · rw [ite_eq_right (fun h => hl h.1)] at hfin
    refine ⟨-1, s', ?_, by rw [hout, hheap], hfin⟩
    have hl' : ¬ ((lo : Int) < xs.length) := by omega
    simp only [rubym, hsa, hlo, dispatch_array, arr_size_run (h := ha), hheap, ints_length, hl', decide_false,
      truthy_bool, Bool.false_eq_true, ite_false, lit_run hm1]

/-- **二分探索の仕様**: `bsearch(a, x)` は、`a` が整列済みの整数の配列 `xs` なら、`BsearchSpec xs x` を満たす値
（x の最初の位置か、x がなければ -1）を返し、出力もヒープもローカル変数も変えない。
CRuby モードではどんな長さでも、Spinel モードでは長さが 2^62 以下なら。while の上限は長さより大きいこと。 -/
theorem bsearch_call (xs : List Int) (x : Int) (a : Nat) (k : Nat) (c : Ctx) (st : St)
    (hs : Sorted xs) (ha : arrGet st.heap a = some (ints xs))
    (hm : c.mode = .cruby ∨ xs.length ≤ 2 ^ 62) (hfuel : xs.length < c.fuel) :
    ∃ r, table [BinarySearch.«bsearch»] (k + 1) "bsearch" [.ref "Array" a, .int x] c st = (.ok (.int r), st) ∧
      BsearchSpec xs x r := by
  obtain ⟨r, st', h, hio, hr⟩ := bsearch_body xs x a c (table [BinarySearch.«bsearch»] k) st hs ha hm hfuel
  refine ⟨r, table_call_pure st' (m := BinarySearch.«bsearch») rfl rfl ?_ (congrArg Prod.fst hio)
    (congrArg Prod.snd hio), hr⟩
  rw [BinarySearch.Code.«bsearch_eq»]
  exact h

end SpinelSem.Specs.BinarySearch
