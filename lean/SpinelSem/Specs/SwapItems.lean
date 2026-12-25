import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SwapItems
import SpinelSem.HeapLemmas

/-!
# tests/programs/swap_items.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SwapItems.Code.<メソッド名>`）と、
それが評価器と一致すること（`SwapItems.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SwapItems.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SwapItems

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/swap_items.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SwapItems.program =
      { stdout := "[4, 2, 3, 1]\n[4, 2, 3, 1]\n[4, 2, 3, 1]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 添字への多重代入で、配列の要素を入れ替える

`xs[i], xs[j] = xs[j], xs[i]` は、読む前の書き換え（`harness/source_rewrite_forms.rb`、docs/decisions/2026-12-24-helper-methods.md）で、
右辺の配列を変数に入れてから `xs[i] = t[0]`、`xs[j] = t[1]` の順に代入する文の並びになる。`xs` が長さの範囲にある i・j を渡された
配列なら（要素の値は何でもよい）、`swap(xs, i, j)` は同じ配列を返し、中身は i 番目と j 番目を入れ替えたものになる。
-/

/-- トップレベルの文の時点のメソッド表。 -/
abbrev methods : Methods := [SwapItems.«swap»]

/-- i 番目と j 番目を入れ替えた配列。 -/
def swapSpec (ys : List Value) (i j : Nat) : List Value := (ys.set i (ys.getD j .nil)).set j (ys.getD i .nil)

theorem swapSpec_length (ys : List Value) (i j : Nat) : (swapSpec ys i j).length = ys.length := by simp [swapSpec]

/-- 入れ替えた配列の i 番目は、元の j 番目。 -/
theorem swapSpec_left {ys : List Value} {i j : Nat} (hi : i < ys.length) : (swapSpec ys i j)[i]? = some (ys.getD j .nil) := by
  by_cases h : j = i
  · subst h; simp [swapSpec, hi]
  · rw [swapSpec, List.getElem?_set_ne h]; simp [hi]

/-- 入れ替えた配列の j 番目は、元の i 番目。 -/
theorem swapSpec_right {ys : List Value} {i j : Nat} (hj : j < ys.length) : (swapSpec ys i j)[j]? = some (ys.getD i .nil) := by
  simp [swapSpec, hj]

/-- ほかの要素は変わらない。 -/
theorem swapSpec_other {ys : List Value} {i j k : Nat} (hi : k ≠ i) (hj : k ≠ j) : (swapSpec ys i j)[k]? = ys[k]? := by
  simp [swapSpec, List.getElem?_set_ne (Ne.symm hj), List.getElem?_set_ne (Ne.symm hi)]

private theorem normIndex_nat (n i : Nat) : normIndex n (i : Int) = i := by simp [normIndex]; omega

private theorem arrIndex_nat (ys : List Value) (i : Nat) : arrIndex ys (i : Int) = ys.getD i .nil := by
  simp only [arrIndex, normIndex_nat]
  by_cases h : i < ys.length
  · simp [h]
  · simp [h]

private theorem arrSet_nat {ys : List Value} {i : Nat} (hi : i < ys.length) (v : Value) : arrSet ys (i : Int) v = .ok (ys.set i v) := by
  simp only [arrSet, normIndex_nat]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- **`swap(xs, i, j)` は `xs` を返し、`xs` の中身を i 番目と j 番目を入れ替えたものにする。** ほかの配列・オブジェクトと出力は変わらない。 -/
theorem swap_call (a i j : Nat) (ys : List Value) (k : Nat) (c : Ctx) (st : St)
    (h : arrGet st.heap a = some ys) (hi : i < ys.length) (hj : j < ys.length) :
    ∃ st', table methods (k + 1) "swap" [.ref "Array" a, .int i, .int j] c st = (.ok (.ref "Array" a), st') ∧
      arrGet st'.heap a = some (swapSpec ys i j) ∧ (∀ b, b < st.heap.length → b ≠ a → st'.heap[b]? = st.heap[b]?) ∧
      st'.env = st.env ∧ st'.out = st.out := by
  have ha := arrGet_lt h
  have hne : st.heap.length ≠ a := by omega
  let t : List Value := [ys.getD j .nil, ys.getD i .nil]
  let h1 : Heap := st.heap ++ [.arr t]
  let h2 : Heap := h1.set a (.arr (ys.set i (ys.getD j .nil)))
  let h3 : Heap := h2.set a (.arr (swapSpec ys i j))
  have g1 : arrGet h1 a = some ys := by rw [arrGet_append ha]; exact h
  have g2 : arrGet h2 a = some (ys.set i (ys.getD j .nil)) := arrGet_set_self (by simp [h1]; omega) _
  have t1 : arrGet h1 st.heap.length = some t := arrGet_append_self _ _
  have t2 : arrGet h2 st.heap.length = some t := by rw [arrGet_set_ne hne.symm]; exact t1
  -- ヒープが heap のときの、配列 b の n 番目の読みと、`xs` の n 番目への代入
  have get : ∀ {heap : Heap} {b : Nat} {zs : List Value} (n : Nat), arrGet heap b = some zs → n < zs.length →
      ∀ st' : St, st'.heap = heap →
      dispatch (table methods k) (.ref "Array" b) "[]" [.int n] c st' = (.ok (zs.getD n .nil), st') :=
    fun n hz hn st' hs => by rw [dispatch_array, arr_index_run hs hz, arrIndexE_of_lt hn, arrIndex_nat]
  have put : ∀ {heap : Heap} {zs : List Value} {n : Nat} (v : Value), arrGet heap a = some zs → n < zs.length → ∀ st' : St, st'.heap = heap →
      dispatch (table methods k) (.ref "Array" a) "[]=" [.int n, v] c st' = (.ok v, { st' with heap := heap.set a (.arr (zs.set n v)) }) :=
    fun v hz hn st' hs => by subst hs; rw [dispatch_array, arr_set_run rfl hz (arrSet_nat hn v)]; rfl
  let env : Env := [("__sr_1", .ref "Array" st.heap.length), ("xs", .ref "Array" a), ("i", .int i), ("j", .int j)]
  refine ⟨_, table_call (m := SwapItems.«swap») (st2 := { st with env := env, heap := h3 }) rfl rfl ?_, ?_, ?_, rfl, rfl⟩
  · show denote (table methods k) SwapItems.«swap».body c { st with env := [("xs", .ref "Array" a), ("i", .int i), ("j", .int j)] } = _
    rw [SwapItems.Code.«swap_eq»]
    have p1 := put (ys.getD j .nil) g1 hi
    have p2 := put (ys.getD i .nil) g2 (by simpa using hj)
    have r0 := get 0 t1 (by simp [t])
    have r1 := get 1 t2 (by simp [t])
    simp [t, h1, h2, -List.append_assoc] at r0 r1 p1 p2
    simp [rubym, SwapItems.Code.«swap», arrLit, allocO, get j h hj, get i h hi, Env.set, r0, r1, p1, p2, h1, h2, h3, t, env, swapSpec]
  · exact arrGet_set_self (by simp [h2, h1]; omega) _
  · intro b hb hba
    simp [h3, h2, h1, List.getElem?_set_ne (Ne.symm hba), List.getElem?_append_left hb]

end SpinelSem.Specs.SwapItems
