import SpinelSem.HeapLemmas
import SpinelSem.FromRuby.BinarySearch
import SpinelSem.FromRuby.InsertionSort
import SpinelSem.FromRuby.Stack

/-!
# BalasRuby 段階4: ヒープ・配列・ブロックを使う Ruby のプログラムの定理

`tests/programs/binary_search.rb`（二分探索）、`tests/programs/insertion_sort.rb`（その場で並べ替える挿入ソート）、
`tests/programs/stack.rb`（配列を中に持つスタックのクラス）を Ruby のまま書き、仕様をここで証明する。
流れは段階1〜3と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について仕様を示す。
ヒープは分離論理を使わず、番地と中身をそのまま書く（docs/decisions/2026-11-30-heap-array-block.md）。
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem.Heap

open SpinelSem.FromRuby

/-- 整数のリストが整列済み（小さい順。等しいものを許す）。 -/
def Sorted (xs : List Int) : Prop := ∀ i j, i ≤ j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0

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
  · rw [if_neg h]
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
  simp only [Env.lookup_set_of_ne _ _ (show "a" ≠ "lo" by decide), Env.lookup_cons, Env.lookup_nil, if_pos,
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
    · rw [if_pos ⟨hl, he⟩] at hfin
      refine ⟨lo, s', ?_, by rw [hout, hheap], hfin⟩
      have hl' : (lo : Int) < xs.length := by omega
      simp only [rubym, hsa, hsx, hlo, dispatch_array, arr_size_run (h := ha), arr_index_run (h := ha), hheap,
        hix, ints_length, hl', he, decide_true, truthy_bool, ite_true, var_run]
    · rw [if_neg (fun h => he h.2)] at hfin
      refine ⟨-1, s', ?_, by rw [hout, hheap], hfin⟩
      have hl' : (lo : Int) < xs.length := by omega
      simp only [rubym, hsa, hsx, hlo, dispatch_array, arr_size_run (h := ha), arr_index_run (h := ha), hheap,
        hix, ints_length, hl', he, decide_true, decide_false, truthy_bool, ite_true, Bool.false_eq_true, ite_false, lit_run hm1]
  · rw [if_neg (fun h => hl h.1)] at hfin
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

/-- **binary_search.rb 全体の出力**（両モード）。 -/
theorem binary_search_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BinarySearch.program =
      { stdout := "3\n0\n6\n-1\n-1\n-1\n", error := none } := by
  cases m
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)

/-! ## 挿入ソート（insertion_sort.rb） -/

/-- 整列済みのリストに `v` を挿入する（等しい要素の後ろに入れる。安定）。 -/
def ins (v : Int) : List Int → List Int
  | [] => [v]
  | y :: ys => if v < y then v :: y :: ys else y :: ins v ys

/-- 挿入ソートの仕様（関数）: 先頭から順に `ins` で入れていく。 -/
def isort (xs : List Int) : List Int := xs.foldl (fun acc v => ins v acc) []

/-- 小さい順に並んでいる（隣り合わない組も含めて）。 -/
abbrev SortedL (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

theorem ins_perm (v : Int) : ∀ ys : List Int, (ins v ys).Perm (v :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm v ys).cons y).trans (List.Perm.swap v y ys)

theorem mem_ins {v x : Int} {ys : List Int} (h : x ∈ ins v ys) : x = v ∨ x ∈ ys := by
  have := (ins_perm v ys).mem_iff.mp h
  simpa using this

theorem ins_sorted (v : Int) : ∀ ys : List Int, SortedL ys → SortedL (ins v ys)
  | [] => fun _ => List.pairwise_singleton _ _
  | y :: ys => fun h => by
    simp only [SortedL, List.pairwise_cons] at h
    unfold ins
    split
    · rename_i hv
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := h.1 z hz; omega
    · rename_i hv
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ins_sorted v ys h.2⟩
      rcases mem_ins hz with rfl | hz
      · omega
      · exact h.1 z hz

theorem isort_aux_perm : ∀ (xs acc : List Int), (xs.foldl (fun acc v => ins v acc) acc).Perm (acc ++ xs)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    refine (isort_aux_perm xs (ins x acc)).trans ?_
    have h1 : (ins x acc ++ xs).Perm ((x :: acc) ++ xs) := (ins_perm x acc).append_right xs
    refine h1.trans ?_
    simpa using (List.perm_middle (a := x) (l₁ := acc) (l₂ := xs)).symm

theorem isort_aux_sorted : ∀ (xs acc : List Int), SortedL acc → SortedL (xs.foldl (fun acc v => ins v acc) acc)
  | [], _, h => h
  | x :: xs, acc, h => isort_aux_sorted xs (ins x acc) (ins_sorted x acc h)

/-- **挿入ソートの仕様の性質**: `isort xs` は整列済みで、`xs` の並べ替え。 -/
theorem isort_sorted (xs : List Int) : SortedL (isort xs) := isort_aux_sorted xs [] List.Pairwise.nil
theorem isort_perm (xs : List Int) : (isort xs).Perm xs := by simpa [isort] using isort_aux_perm xs []

theorem isort_snoc (xs : List Int) (v : Int) : isort (xs ++ [v]) = ins v (isort xs) := by
  simp [isort, List.foldl_append]

/-- 末尾が `v` より大きい整列済みのリストへの挿入は、末尾を除いたものに挿入して末尾をつけたもの（`insert` で入れ替える場合）。 -/
theorem ins_snoc_gt {v l : Int} (hv : v < l) : ∀ ys : List Int, SortedL (ys ++ [l]) → ins v (ys ++ [l]) = ins v ys ++ [l]
  | [], _ => by simp [ins, hv]
  | y :: ys, h => by
    simp only [SortedL, List.cons_append, List.pairwise_cons] at h
    have hyl : y ≤ l := h.1 l (by simp)
    simp only [List.cons_append, ins]
    split
    · rfl
    · rw [ins_snoc_gt hv ys h.2]; rfl

/-- すべての要素が `v` 以下なら、`v` は末尾に入る（`insert` で入れ替えない場合）。 -/
theorem ins_of_le {v : Int} : ∀ ys : List Int, (∀ y ∈ ys, y ≤ v) → ins v ys = ys ++ [v]
  | [], _ => rfl
  | y :: ys, h => by
    have hy := h y (by simp)
    simp only [ins, List.cons_append]
    rw [if_neg (by omega), ins_of_le ys (fun z hz => h z (by simp [hz]))]

theorem getD_mid (ys : List Int) (x : Int) (zs : List Int) : (ys ++ x :: zs).getD ys.length 0 = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_mid1 (ys : List Int) (x y : Int) (zs : List Int) : (ys ++ x :: y :: zs).getD (ys.length + 1) 0 = y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem set_mid (ys : List Int) (x y : Int) (zs : List Int) : (ys ++ x :: zs).set ys.length y = ys ++ y :: zs := by
  simp [List.set_append_right]

theorem set_mid1 (ys : List Int) (x y w : Int) (zs : List Int) :
    (ys ++ x :: y :: zs).set (ys.length + 1) w = ys ++ x :: w :: zs := by
  simp [List.set_append_right]

theorem heap_set_same {h : Heap} {a : Nat} {ys : List Value} (hg : arrGet h a = some ys) : h.set a (.arr ys) = h := by
  unfold arrGet at hg
  split at hg
  · rename_i heq
    cases hg
    have ha : a < h.length := by
      rcases Nat.lt_or_ge a h.length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at heq; cases heq
    rw [List.getElem?_eq_getElem ha] at heq
    rw [← Option.some.inj heq]
    exact List.set_getElem_self ha
  · cases hg

/-- insertion_sort.rb のメソッド表（後に定義したものが先頭）。 -/
def isMs : Methods := [InsertionSort.«insertion_sort», InsertionSort.«insert»]

/-- `insert(a, j)`: 配列が `ys ++ v :: rest`（`ys` は整列済み、長さ `j`）なら、`v` を `ys` の中の位置まで入れ替えで下ろし、
配列を `ins v ys ++ rest` にする。返す値は nil で、ローカル変数と出力は変えない。 -/
theorem insert_call (a : Nat) (c : Ctx) (n : Nat) :
    ∀ (ys : List Int), ys.length = n → SortedL ys → (c.mode = .cruby ∨ ys.length ≤ 9223372036854775807) →
    ∀ (v : Int) (rest : List Int) (k : Nat) (st : St), ys.length + 1 ≤ k →
      arrGet st.heap a = some (ints (ys ++ v :: rest)) →
      ∃ st', table isMs k "insert" [.ref "Array" a, .int ys.length] c st = (.ok .nil, st') ∧
        st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (ins v ys ++ rest))) := by
  induction n with
  | zero =>
    intro ys hn _ _ v rest k st hk ha
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨st, ?_, rfl, rfl, by simpa [ins] using (heap_set_same ha).symm⟩
    refine table_call_pure { st with env := [("a", .ref "Array" a), ("j", .int 0)] } (m := InsertionSort.«insert»)
      rfl rfl ?_ rfl
    rw [InsertionSort.Code.«insert_eq»]
    simp [InsertionSort.Code.«insert», InsertionSort.«insert», rubym, Env.lookup_cons]
  | succ n ih =>
    intro ys hn hys hm v rest k st hk ha
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys, l, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hn hys hm hk ha ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.length_append, List.length_singleton] at hn hm hk ⊢
    have hfit : ∀ z : Int, 0 ≤ z → z ≤ ys.length + 1 → Fits c.mode z := fun z h0 h1 =>
      fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
    have hlist : ys ++ [l] ++ v :: rest = ys ++ l :: v :: rest := by simp
    rw [hlist] at ha
    have hys' : SortedL ys := List.Pairwise.sublist (List.sublist_append_left ys [l]) hys
    have hyl : ∀ y ∈ ys, y ≤ l := fun y hy => (List.pairwise_append.mp hys).2.2 y hy l (by simp)
    have hlen : ys.length < (ys ++ l :: v :: rest).length := by simp
    have hlen1 : ys.length + 1 < (ys ++ l :: v :: rest).length := by simp
    have hsub : evalBinOp c.mode .sub (.int ((ys.length : Int) + 1)) (.int 1) = .ok (.int ys.length) := by
      rw [evalBinOp_sub (hfit _ (by omega) (by omega))]; congr 2; omega
    have hgl : arrIndex (ints (ys ++ l :: v :: rest)) (ys.length : Int) = .int l := by
      rw [arrIndex_ints _ hlen, getD_mid]
    have hgv : arrIndex (ints (ys ++ l :: v :: rest)) ((ys.length : Int) + 1) = .int v := by
      rw [show (ys.length : Int) + 1 = ((ys.length + 1 : Nat) : Int) by omega, arrIndex_ints _ hlen1, getD_mid1]
    by_cases hlv : v < l
    · have hs1 : arrSet (ints (ys ++ l :: v :: rest)) ((ys.length : Int) + 1) (.int l) = .ok (ints (ys ++ l :: l :: rest)) := by
        rw [show (ys.length : Int) + 1 = ((ys.length + 1 : Nat) : Int) by omega, arrSet_ints _ hlen1, set_mid1]
      have hlen' : ys.length < (ys ++ l :: l :: rest).length := by simp
      have hs2 : arrSet (ints (ys ++ l :: l :: rest)) (ys.length : Int) (.int v) = .ok (ints (ys ++ v :: l :: rest)) := by
        rw [arrSet_ints _ hlen', set_mid]
      let env2 : Env := Env.set [("a", Value.ref "Array" a), ("j", Value.int ((ys.length : Int) + 1))] "t" (Value.int v)
      let st2 : St := { env := env2, out := st.out, heap := st.heap.set a (.arr (ints (ys ++ v :: l :: rest))), frames := st.frames }
      have ha2 : arrGet st2.heap a = some (ints (ys ++ v :: l :: rest)) := arrGet_set_self (arrGet_lt ha) _
      obtain ⟨st3, h3, he3, ho3, hh3⟩ := ih ys (by omega) hys' (by rcases hm with h | h; exact .inl h; exact .inr (by omega))
        v (l :: rest) k st2 (by omega) ha2
      refine ⟨{ st3 with env := st.env, frames := st.frames }, ?_, rfl, ho3, ?_⟩
      · refine table_call (m := InsertionSort.«insert») rfl rfl ?_
        rw [InsertionSort.Code.«insert_eq»]
        have ha1 : arrGet (st.heap.set a (.arr (ints (ys ++ l :: l :: rest)))) a = some (ints (ys ++ l :: l :: rest)) :=
          arrGet_set_self (arrGet_lt ha) _
        simp [InsertionSort.Code.«insert», InsertionSort.«insert», rubym, Env.lookup_cons, hsub, dispatch_array,
          arr_index_run (h := ha), hgl, hgv, hlv, arr_set_run (h := ha) (hs := hs1)]
        rw [arr_set_run (h := ha1) (hs := hs2) (by simp)]
        have hS : (({ env := env2, out := st.out, heap := st.heap, frames := st.frames } : St).setHeap a (.arr (ints (ys ++ l :: l :: rest)))).setHeap
            a (.arr (ints (ys ++ v :: l :: rest))) = st2 := by
          simp [St.setHeap, st2]
        have hja : st2.env.lookup "a" = .ref "Array" a := by simp [st2, env2, Env.lookup_set_of_ne, Env.lookup_cons]
        have hjj : st2.env.lookup "j" = .int ((ys.length : Int) + 1) := by
          simp [st2, env2, Env.lookup_set_of_ne, Env.lookup_cons]
        rw [show Env.set [("a", Value.ref "Array" a), ("j", Value.int ((ys.length : Int) + 1))] "t" (Value.int v) = env2
          from rfl, hS]
        simp only [bindO_ok, hja, hjj, liftE, hsub, h3]
      · simp only [hh3, st2, List.set_set]
        congr 3
        rw [ins_snoc_gt hlv ys hys]
        simp
    · have hins : ins v (ys ++ [l]) ++ rest = ys ++ l :: v :: rest := by
        rw [ins_of_le (ys ++ [l]) (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · have := hyl y hy; omega
          · simp at hy; omega)]
        simp
      refine ⟨st, ?_, rfl, rfl, by rw [hins, heap_set_same ha]⟩
      refine table_call_pure { st with env := [("a", .ref "Array" a), ("j", .int ((ys.length : Int) + 1))] }
        (m := InsertionSort.«insert») rfl rfl ?_ rfl
      rw [InsertionSort.Code.«insert_eq»]
      simp [InsertionSort.Code.«insert», InsertionSort.«insert», rubym, Env.lookup_cons, hsub, dispatch_array,
        arr_index_run (h := ha), hgl, hgv, hlv]

theorem isort_length (xs : List Int) : (isort xs).length = xs.length := (isort_perm xs).length_eq

/-- `insertion_sort(a)`: 整数の配列 `xs`（番地 `a`）を、その場で `isort xs` に並べ替え、同じ配列を返す。
ローカル変数と出力は変えない。while の上限は長さより大きく、メソッドの呼び出しの深さは長さより大きいこと。 -/
theorem insertion_sort_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hm : c.mode = .cruby ∨ xs.length ≤ 9223372036854775807)
    (hfuel : xs.length < c.fuel) (hk : xs.length ≤ k) :
    ∃ st', table isMs (k + 1) "insertion_sort" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (isort xs))) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hal := arrGet_lt ha
  let st0 : St := { st with env := [("a", .ref "Array" a)] }
  suffices hb : ∃ st2, InsertionSort.Code.«insertion_sort» (table isMs k) c st0 = (.ok (.ref "Array" a), st2) ∧
      st2.out = st.out ∧ st2.heap = st.heap.set a (.arr (ints (isort xs))) by
    obtain ⟨st2, h2, ho, hh⟩ := hb
    refine ⟨{ st2 with env := st.env, frames := st.frames }, table_call (m := InsertionSort.«insertion_sort») rfl rfl ?_, rfl, ho, hh⟩
    rw [InsertionSort.Code.«insertion_sort_eq»]
    exact h2
  simp only [InsertionSort.Code.«insertion_sort», RubyM.bind_run, bindO_ok, lit_run hc1, assign_run]
  generalize hW : whileM _ _ c _ = W
  let L : Nat → List Int := fun i => isort (xs.take i) ++ xs.drop i
  let P : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    ∃ i : Nat, s.env.lookup "i" = .int i ∧ 1 ≤ i ∧ (i ≤ xs.length ∨ i = 1) ∧
      s.heap = st.heap.set a (.arr (ints (L i)))
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
      s.heap = st.heap.set a (.arr (ints (isort xs)))
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int i => (xs.length + 1 - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [st0, Env.lookup_set_of_ne, Env.lookup_cons], 1, by simp [Env.lookup_set_self], Nat.le_refl _,
      .inr rfl, ?_⟩
    rcases xs with _ | ⟨x, xs⟩
    · simp [st0, L, isort, ins, heap_set_same ha]
    · simp [st0, L, isort, ins, heap_set_same ha]
  case μ0 =>
    simp only [μ, Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hsa, i, hsi, hi1, hin, hheap⟩
    have hLl : (L i).length = xs.length := by simp [L, isort_length]; omega
    have hga : arrGet s.heap a = some (ints (L i)) := by rw [hheap]; exact arrGet_set_self hal _
    refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
    · simp only [rubym, hsa, hsi, dispatch_array, arr_size_run (h := hga) rfl, ints_length, hLl]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < xs.length := by exact_mod_cast hc
      have hdrop : xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have htake : xs.take (i + 1) = xs.take i ++ [xs.getD i 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hLi : L i = isort (xs.take i) ++ xs.getD i 0 :: xs.drop (i + 1) := by simp only [L, hdrop]
      have hyl : (isort (xs.take i)).length = i := by simp [isort_length]; omega
      have hga' : arrGet s.heap a = some (ints (isort (xs.take i) ++ xs.getD i 0 :: xs.drop (i + 1))) := hLi ▸ hga
      obtain ⟨s3, h3, he3, ho3, hh3⟩ := insert_call a c i (isort (xs.take i)) hyl (isort_sorted _)
        (by rcases hm with h | h; exact .inl h; exact .inr (by omega)) (xs.getD i 0) (xs.drop (i + 1)) k s
        (by omega) hga'
      rw [hyl] at h3
      have hadd : Fits c.mode ((i : Int) + 1) := hfit _ (by omega) (by omega)
      refine ⟨.int ((i : Int) + 1), { s3 with env := s3.env.set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [rubym, hsa, hsi, h3, he3, evalBinOp_add hadd, lit_run hc1]
      · refine ⟨by simp [ho3, hout], by simp [Env.lookup_set_of_ne, he3, hsa], i + 1, by simp [Env.lookup_set_self],
          by omega, .inl (by omega), ?_⟩
        simp only [hh3, hheap, List.set_set, L, htake, isort_snoc]
      · simp only [μ, Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hge : xs.length ≤ i := by exact_mod_cast hc
      refine ⟨hout, hsa, ?_⟩
      rw [hheap]
      simp [L, List.take_of_length_le hge, List.drop_of_length_le hge]
  obtain ⟨s', rfl, hout, hsa, hheap⟩ := hres
  exact ⟨s', by simp only [rubym, hsa], hout, hheap⟩

/-- **挿入ソートの仕様**: `insertion_sort(a)` は、整数の配列 `xs`（番地 `a`）を、その場で
整列済み（`SortedL`）かつ元の要素の並べ替え（`List.Perm`）の配列 `ys` にし、同じ配列を返す。
ローカル変数と出力は変えず、ほかの番地も変えない。 -/
theorem insertion_sort_spec (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hm : c.mode = .cruby ∨ xs.length ≤ 9223372036854775807)
    (hfuel : xs.length < c.fuel) (hk : xs.length ≤ k) :
    ∃ ys st', table isMs (k + 1) "insertion_sort" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints ys)) ∧
      SortedL ys ∧ ys.Perm xs := by
  obtain ⟨st', h, he, ho, hh⟩ := insertion_sort_call xs a k c st ha hm hfuel hk
  exact ⟨isort xs, st', h, he, ho, hh, isort_sorted xs, isort_perm xs⟩

/-- **insertion_sort.rb 全体の出力**（両モード）。 -/
theorem insertion_sort_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InsertionSort.program =
      { stdout := "1\n2\n5\n5\n6\n9\n-10\n0\n20\n30\n", error := none } := by
  cases m
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)

/-! ## スタック（stack.rb） -/

/-- stack.rb のメソッド表（クラス `Stack` のメソッド。`@size` を initialize の外で書き換えるので、ヒープに置くクラス）。 -/
def stMs : Methods := Stack.«Stack».toMethods

/-- スタックの表し方: 番地 `r` のオブジェクトの `@items` が番地 `b` の整数の配列 `xs`、`@size` がその長さ。 -/
def StackAt (h : Heap) (r b : Nat) (xs : List Int) : Prop :=
  ∃ fs, fieldsGet h r = some fs ∧ Env.lookup fs "@items" = .ref "Array" b ∧ Env.lookup fs "@size" = .int xs.length ∧
    arrGet h b = some (ints xs)

/-- `push(x)` は、スタックを `xs ++ [x]` にして自分自身を返す。ほかの番地は変えない。 -/
theorem stack_push (r b k : Nat) (xs : List Int) (x : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table stMs (k + 1) (methodKey "Stack" "push") [.ref "Stack" r, .int x] c st = (.ok (.ref "Stack" r), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap r b (xs ++ [x]) ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ r → q ≠ b → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hbr := fieldsGet_arrGet_ne hf ha
  have hadd : Fits c.mode ((xs.length : Int) + 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  let H : Heap := (st.heap.set b (.arr (ints xs ++ [.int x]))).set r (.fields (Env.set fs "@size" (.int ((xs.length : Int) + 1))))
  refine ⟨{ st with heap := H },
    table_call (m := { name := methodKey "Stack" "push", params := [selfKey, "x"], body := Stack.Stack.«push».body })
      (st2 := { env := [(selfKey, .ref "Stack" r), ("x", .int x)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H], ?_⟩
  · rw [Stack.Code.Stack.«push_eq»]
    have hf2 : fieldsGet (st.heap.set b (.arr (ints xs ++ [.int x]))) r = some fs := by rw [fieldsGet_set_ne hbr]; exact hf
    have hr : curRef [("self", .ref "Stack" r), ("x", .int x)] = some r := rfl
    simp [Stack.Code.Stack.«push», rubym, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons, selfKey, hf, hf2, hi, hsz,
      dispatch_array, arr_push_run (h := ha), selfVal, evalSelf, liftE, St.setHeap, H, evalBinOp_add hadd, lit_run hc1]
  · have hbl := arrGet_lt ha
    have hrl := fieldsGet_lt hf
    refine ⟨Env.set fs "@size" (.int ((xs.length : Int) + 1)), fieldsGet_set_self (by simpa using hrl) _,
      by rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hi, by simp [Env.lookup_set_self], ?_⟩
    show arrGet H b = _
    simp only [H]
    rw [arrGet_set_ne (Ne.symm hbr), arrGet_set_self hbl]
    simp [ints]
  · intro q hqr hqb
    simp [H, List.getElem?_set, Ne.symm hqr, Ne.symm hqb]
/-- 空のスタックの `pop` は nil を返し、何も変えない。 -/
theorem stack_pop_nil (r b k : Nat) (c : Ctx) (st : St) (hS : StackAt st.heap r b []) :
    table stMs (k + 1) (methodKey "Stack" "pop") [.ref "Stack" r] c st = (.ok .nil, st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "pop", params := [selfKey], body := Stack.Stack.«pop».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«pop_eq»]
  simp [Stack.Code.Stack.«pop», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz, lit_run hc0, evalBinOp_eq]

/-- 空でないスタック `ys ++ [v]` の `pop` は `v` を返し、スタックを `ys` にする。ほかの番地は変えない。 -/
theorem stack_pop (r b k : Nat) (ys : List Int) (v : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b (ys ++ [v]))
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table stMs (k + 1) (methodKey "Stack" "pop") [.ref "Stack" r] c st = (.ok (.int v), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap r b ys ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ r → q ≠ b → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hbr := fieldsGet_arrGet_ne hf ha
  have hbl := arrGet_lt ha
  have hrl := fieldsGet_lt hf
  have hsub : Fits c.mode (((ys ++ [v]).length : Int) - 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by simp <;> omega, by simp <;> omega⟩)
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  let fs' := Env.set fs "@size" (.int (ys.length : Int))
  let H : Heap := (st.heap.set r (.fields fs')).set b (.arr (ints ys))
  have ha2 : arrGet (st.heap.set r (.fields fs')) b = some (ints ys ++ [.int v]) := by
    rw [arrGet_set_ne hbr.symm, ha]; simp [ints]
  refine ⟨{ st with heap := H },
    table_call (m := { name := methodKey "Stack" "pop", params := [selfKey], body := Stack.Stack.«pop».body })
      (st2 := { env := [(selfKey, .ref "Stack" r)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H], ?_⟩
  · rw [Stack.Code.Stack.«pop_eq»]
    have hne : ¬ (((ys ++ [v]).length : Int) = 0) := by simp <;> omega
    simp only [Stack.Code.Stack.«pop», rubym, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons, selfKey, hf, hsz,
      lit_run hc0, lit_run hc1, evalBinOp_eq, hne, decide_false, truthy_bool, Bool.false_eq_true, ite_false,
      evalBinOp_sub hsub, St.setHeap, ite_true, ite_true]
    simp [fieldsGet_set_self hrl, fs', Env.lookup_set_of_ne _ _ (show "@items" ≠ "@size" by decide), hi, dispatch_array,
      St.setHeap, H]
    exact arr_pop_run_snoc rfl ha2
  · refine ⟨fs', ?_, by simp [fs', Env.lookup_set_of_ne _ _ (show "@items" ≠ "@size" by decide), hi],
      by simp [fs', Env.lookup_set_self], ?_⟩
    · show fieldsGet H r = _
      simp only [H]; rw [fieldsGet_set_ne hbr, fieldsGet_set_self hrl]
    · show arrGet H b = _
      simp only [H]; exact arrGet_set_self (by simpa using hbl) _
  · intro q hqr hqb
    simp [H, List.getElem?_set, Ne.symm hqr, Ne.symm hqb]

/-- 空のスタックの `peek` は nil。 -/
theorem stack_peek_nil (r b k : Nat) (c : Ctx) (st : St) (hS : StackAt st.heap r b []) :
    table stMs (k + 1) (methodKey "Stack" "peek") [.ref "Stack" r] c st = (.ok .nil, st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "peek", params := [selfKey], body := Stack.Stack.«peek».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«peek_eq»]
  simp [Stack.Code.Stack.«peek», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz, lit_run hc0, evalBinOp_eq]

/-- 空でないスタック `ys ++ [v]` の `peek` は `v` を返し、何も変えない。 -/
theorem stack_peek (r b k : Nat) (ys : List Int) (v : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b (ys ++ [v]))
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    table stMs (k + 1) (methodKey "Stack" "peek") [.ref "Stack" r] c st = (.ok (.int v), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hsub : Fits c.mode (((ys ++ [v]).length : Int) - 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by simp <;> omega, by simp <;> omega⟩)
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  have hne : ¬ (((ys ++ [v]).length : Int) = 0) := by simp <;> omega
  have hidx : arrIndex (ints (ys ++ [v])) (ys.length : Int) = .int v := by
    rw [arrIndex_ints _ (by simp)]
    simp
  refine table_call_pure (m := { name := methodKey "Stack" "peek", params := [selfKey], body := Stack.Stack.«peek».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«peek_eq»]
  simp only [Stack.Code.Stack.«peek», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz,
    lit_run hc0, lit_run hc1, evalBinOp_eq, hne, decide_false, truthy_bool, Bool.false_eq_true, ite_false,
    evalBinOp_sub hsub, ite_true, ite_true]
  simp [hi, dispatch_array]
  rw [← hidx]; exact arr_index_run (st := { env := [("self", .ref "Stack" r)], out := st.out, heap := st.heap, frames := st.frames }) rfl ha _

/-- `empty?` は、スタックが空かどうか。何も変えない。 -/
theorem stack_empty (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs) :
    table stMs (k + 1) (methodKey "Stack" "empty?") [.ref "Stack" r] c st = (.ok (.bool xs.isEmpty), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "empty?", params := [selfKey], body := Stack.Stack.«empty?».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«empty?_eq»]
  cases xs <;> simp [Stack.Code.Stack.«empty?», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz,
    lit_run hc0, evalBinOp_eq] <;> omega

/-- `size`（`attr_reader`）は、スタックの長さ。何も変えない。 -/
theorem stack_size (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs) :
    table stMs (k + 1) (methodKey "Stack" "size") [.ref "Stack" r] c st = (.ok (.int xs.length), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "size", params := [selfKey], body := .ivar "@size" })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  simp [denote, ivar, ivarO, hr, selfKey, hf, hsz]

theorem sum_take_succ' (xs : List Int) {i : Nat} (hi : i < xs.length) : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append, List.sum_singleton]

/-- `sum` は、スタックの要素の和（`each` のブロックで足す）。何も変えない。
途中の和が Integer の範囲に収まり、繰り返しの上限が長さより大きいこと。 -/
theorem stack_sum (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs)
    (hm : ∀ i, Fits c.mode (xs.take i).sum) (hfuel : xs.length < c.fuel) :
    table stMs (k + 1) (methodKey "Stack" "sum") [.ref "Stack" r] c st = (.ok (.int xs.sum), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("t", .int 0), ("self", .ref "Stack" r)] = some r := rfl
  let S : Nat → St := fun i => { env := [("t", .int (xs.take i).sum), ("self", .ref "Stack" r)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table stMs k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      have hadd : Fits c.mode ((xs.take i).sum + xs[i]) := by have := hm (i + 1); rwa [sum_take_succ' xs hi] at this
      refine ⟨.int ((xs.take i).sum + xs[i]), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, evalBinOp_add hadd,
        sum_take_succ' xs hi]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := { name := methodKey "Stack" "sum", params := [selfKey], body := Stack.Stack.«sum».body })
    (S xs.length) rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«sum_eq»]
  have h0 : ({ st with env := [(selfKey, .ref "Stack" r)] } : St).env.set "t" (.int 0) = (S 0).env := by
    simp [S, Env.set, selfKey]
  simp only [Stack.Code.Stack.«sum», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ env := Env.set ([selfKey].zip [Value.ref "Stack" r]) "t" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St)
      = S 0 := by simp [S, Env.set, selfKey]
  have hI : ivar "@items" c (S 0) = (.ok (.ref "Array" b), S 0) := by
    rw [← hi]; exact ivarO_ref (st := S 0) (r := r) rfl hf "@items"
  rw [hs0, hI, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- `Stack.new`: 新しい番地 `n`（ヒープの末尾）に空のスタックを作る。中の配列は番地 `n + 1`。それまでの番地は変えない。 -/
theorem stack_new (k : Nat) (c : Ctx) (st : St) :
    ∃ st', table stMs (k + 1) (ctorName "Stack") [.obj "Stack" []] c st = (.ok (.ref "Stack" st.heap.length), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap st.heap.length (st.heap.length + 1) [] ∧
      st'.heap.length = st.heap.length + 2 ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let n := st.heap.length
  let fs : List (String × Value) := [("@size", .int 0), ("@items", .ref "Array" (n + 1))]
  let H : Heap := st.heap ++ [.fields fs, .arr []]
  have hr : curRef [("%ctor", .ref "Stack" n)] = some n := rfl
  refine ⟨{ st with heap := H },
    table_call (m := (ClassMember.defn Stack.Stack.«initialize»).toMethod "Stack" |>.allocFirst "Stack")
      (st2 := { env := [("%ctor", .ref "Stack" n)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H, n], ?_⟩
  · simp [MethodDef.allocFirst, ClassMember.toMethod, ctorName, methodKey, denote, denoteArgs, Stack.Stack.«initialize», rubym, ctorKey, dispatch, dispatchO, allocName, allocO, arrLit,
      ivarSet, ivarSetO, hr, Env.set, Env.lookup_cons, fieldsGet, St.setHeap, H, fs, n]
  · refine ⟨fs, by simp [fieldsGet, H, n], by simp [fs, n, Env.lookup_cons], by simp [fs, Env.lookup_cons], ?_⟩
    simp [arrGet, H, n, ints, List.getElem?_append_right]
  · intro q hq
    simp [H, List.getElem?_append_left hq]

/-- **stack.rb 全体の出力**（両モード）。 -/
theorem stack_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Stack.program =
      { stdout := "3\n6\n3\n2\n10\n10\n2\n1\ntrue\ntrue\n", error := none } := by
  cases m
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)
  · exact runProgram_of_fuel (F := 200) (by rfl) (by simp)

end SpinelSem.Heap
