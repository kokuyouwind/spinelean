import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InsertionSort
import SpinelSem.HeapLemmas

/-!
# tests/programs/insertion_sort.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InsertionSort.Code.<メソッド名>`）と、
それが評価器と一致すること（`InsertionSort.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InsertionSort.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InsertionSort

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/insertion_sort.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InsertionSort.program =
      { stdout := "1\n2\n5\n5\n6\n9\n-10\n0\n20\n30\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### ヒープ・配列・ブロックを使う Ruby のプログラムの定理

`tests/programs/binary_search.rb`（二分探索）、`tests/programs/insertion_sort.rb`（その場で並べ替える挿入ソート）、
`tests/programs/stack.rb`（配列を中に持つスタックのクラス）を Ruby のまま書き、仕様をここで証明する。
流れは前と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について仕様を示す。
ヒープは分離論理を使わず、番地と中身をそのまま書く（docs/decisions/2026-11-30-heap-array-block.md）。
-/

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
    simp -implicitDefEqProofs only [SortedL, List.pairwise_cons] at h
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
    simp -implicitDefEqProofs only [List.foldl_cons]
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
    simp -implicitDefEqProofs only [SortedL, List.cons_append, List.pairwise_cons] at h
    have hyl : y ≤ l := h.1 l (by simp)
    simp -implicitDefEqProofs only [List.cons_append, ins]
    split
    · rfl
    · rw [ins_snoc_gt hv ys h.2]; rfl

/-- すべての要素が `v` 以下なら、`v` は末尾に入る（`insert` で入れ替えない場合）。 -/
theorem ins_of_le {v : Int} : ∀ ys : List Int, (∀ y ∈ ys, y ≤ v) → ins v ys = ys ++ [v]
  | [], _ => rfl
  | y :: ys, h => by
    have hy := h y (by simp)
    simp -implicitDefEqProofs only [ins, List.cons_append]
    rw [ite_eq_right (by omega), ins_of_le ys (fun z hz => h z (by simp [hz]))]

theorem getD_mid (ys : List Int) (x : Int) (zs : List Int) : (ys ++ x :: zs).getD ys.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_mid1 (ys : List Int) (x y : Int) (zs : List Int) : (ys ++ x :: y :: zs).getD (ys.length + 1) 0 = y := by
  simp [List.getD_eq_getElem?_getD]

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
    simp -implicitDefEqProofs only [List.length_append, List.length_singleton] at hn hm hk ⊢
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
        simp -implicitDefEqProofs only [bindO_ok, hja, hjj, liftE, strDeref_int, hsub, h3]
      · simp -implicitDefEqProofs only [hh3, st2, List.set_set]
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
  simp -implicitDefEqProofs only [InsertionSort.Code.«insertion_sort», RubyM.bind_run, bindO_ok, lit_run hc1, assign_run]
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
    · simp [st0, L, isort, heap_set_same ha]
    · simp [st0, L, isort, ins, heap_set_same ha]
  case μ0 =>
    simp -implicitDefEqProofs only [μ, Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hsa, i, hsi, hi1, hin, hheap⟩
    have hLl : (L i).length = xs.length := by simp [L, isort_length]; omega
    have hga : arrGet s.heap a = some (ints (L i)) := by rw [hheap]; exact arrGet_set_self hal _
    refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
    · simp -implicitDefEqProofs only [rubym, hsa, hsi, dispatch_array, arr_size_run (h := hga) rfl, ints_length, hLl]
    · intro hc
      simp -implicitDefEqProofs only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < xs.length := by exact_mod_cast hc
      have hdrop : xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have htake : xs.take (i + 1) = xs.take i ++ [xs.getD i 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hLi : L i = isort (xs.take i) ++ xs.getD i 0 :: xs.drop (i + 1) := by simp -implicitDefEqProofs only [L, hdrop]
      have hyl : (isort (xs.take i)).length = i := by simp [isort_length]; omega
      have hga' : arrGet s.heap a = some (ints (isort (xs.take i) ++ xs.getD i 0 :: xs.drop (i + 1))) := hLi ▸ hga
      obtain ⟨s3, h3, he3, ho3, hh3⟩ := insert_call a c i (isort (xs.take i)) hyl (isort_sorted _)
        (by rcases hm with h | h; exact .inl h; exact .inr (by omega)) (xs.getD i 0) (xs.drop (i + 1)) k s
        (by omega) hga'
      rw [hyl] at h3
      have hadd : Fits c.mode ((i : Int) + 1) := hfit _ (by omega) (by omega)
      refine ⟨.int ((i : Int) + 1), { s3 with env := s3.env.set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp -implicitDefEqProofs only [rubym, hsa, hsi, h3, he3, evalBinOp_add hadd, lit_run hc1]
      · refine ⟨by simp [ho3, hout], by simp [Env.lookup_set_of_ne, he3, hsa], i + 1, by simp [Env.lookup_set_self],
          by omega, .inl (by omega), ?_⟩
        simp -implicitDefEqProofs only [hh3, hheap, List.set_set, L, htake, isort_snoc]
      · simp -implicitDefEqProofs only [μ, Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp -implicitDefEqProofs only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hge : xs.length ≤ i := by exact_mod_cast hc
      refine ⟨hout, hsa, ?_⟩
      rw [hheap]
      simp [L, List.take_of_length_le hge, List.drop_of_length_le hge]
  obtain ⟨s', rfl, hout, hsa, hheap⟩ := hres
  exact ⟨s', by simp -implicitDefEqProofs only [rubym, hsa], hout, hheap⟩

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

end SpinelSem.Specs.InsertionSort
