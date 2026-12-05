import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayFirstLast
import SpinelSem.ArrayFirstLastLemmas
import SpinelSem.WithIndexLemmas

/-!
# tests/programs/array_first_last.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayFirstLast.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayFirstLast.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayFirstLast.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayFirstLast

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_first_last.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayFirstLast.program =
      { stdout := "[[1, 2], [3, 4, 5]]\n[[], [1, 2, 3, 4, 5]]\n[[1, 2, 3, 4, 5], []]\n[[], []]\n[[1, 2], [4, 5]]\n[[1, 2, 3, 4, 5], [1, 2, 3, 4, 5]]\n[[], []]\n[1, 2, 3, 4, 5]\nnegative array size\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階101: `Array#first(n)`・`last(n)`

docs/decisions/2026-12-05-array-first-last.md。補題は `lean/SpinelSem/ArrayFirstLastLemmas.lean`。

- `split_at_call`: `split_at(xs, n)`（`0 <= n <= xs.size`）は、先頭の `n` 個と残りの新しい配列の組。`split_at_concat` で、2つを
  つなぐと元の列になることを示す
- `ends_call`: `ends(xs, k)` は、先頭の `k` 個と末尾の `k` 個の新しい配列の組
-/

/-- **`split_at(xs, n)` の仕様**（`0 <= n <= xs.size`）: `[xs.first(n), xs.last(xs.size - n)]` は、先頭の `n` 個の新しい配列
（番地はいまのヒープの長さ `L`）、残り（末尾の `size - n` 個）の新しい配列（番地 `L + 1`）と、その2つを並べた新しい配列
（番地 `L + 2`）。元の配列は変えない。配列の長さは long に収まること。 -/
theorem split_at_call (ms : Methods) (hf : ms.find? "split_at" = some ArrayFirstLast.«split_at») (pa : Nat)
    (xs : List Value) (n k : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some xs) (hn : n ≤ xs.length)
    (hlong : xs.length ≤ 9223372036854775807) :
    table ms (k + 2) "split_at" [.ref "Array" pa, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), { st with heap := st.heap ++
        [.arr (xs.take n), .arr (lastN xs (xs.length - n)),
          .arr [.ref "Array" st.heap.length, .ref "Array" (st.heap.length + 1)]] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := ArrayFirstLast.«split_at») (vs := [.ref "Array" pa, .int n])
    (st2 := { st with env := [("xs", .ref "Array" pa), ("n", .int n)], heap := st.heap ++
        [.arr (xs.take n), .arr (lastN xs (xs.length - n)),
          .arr [.ref "Array" st.heap.length, .ref "Array" (st.heap.length + 1)]] })
    (v := .ref "Array" (st.heap.length + 2)) hf rfl (by
      rw [ArrayFirstLast.Code.«split_at_eq»]
      have hp : ArrayFirstLast.«split_at».params = ["xs", "n"] := rfl
      have hlx : Env.lookup [("xs", Value.ref "Array" pa), ("n", Value.int n)] "xs" = .ref "Array" pa := by
        simp [Env.lookup_cons]
      have hln : Env.lookup [("xs", Value.ref "Array" pa), ("n", Value.int n)] "n" = .int n := by simp [Env.lookup_cons]
      have ha1 := arrGet_append_list ha [.arr (xs.take n)]
      have hfit : Fits c.mode ((xs.length : Int) - n) := fits_of_or (.inr ⟨by omega, by omega⟩)
      have hsub : ((xs.length : Int) - n) = ((xs.length - n : Nat) : Int) := by omega
      simp only [ArrayFirstLast.Code.«split_at», hp, RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left, hlx, hln]
      rw [dispatch_first_n (st := ⟨[("xs", .ref "Array" pa), ("n", .int n)], st.out, st.heap, st.frames⟩) ha (by omega), bindO_ok]
      simp only [hlx]
      rw [dispatch_array, arr_size_run (st := ⟨_, st.out, _, st.frames⟩) rfl ha1, bindO_ok]
      simp only [binop, binopO, evalBinOp_sub hfit, hln, hsub, liftE, bindO_ok]
      rw [dispatch_last_n (st := ⟨_, st.out, _, st.frames⟩) ha1 (by omega), bindO_ok]
      simp [arrLit, allocO, List.append_assoc])
  rw [h]

/-- `split_at` の2つの配列をつなぐと元の列。 -/
theorem split_at_concat (xs : List Value) {n : Nat} (hn : n ≤ xs.length) :
    xs.take n ++ lastN xs (xs.length - n) = xs := take_append_lastN xs hn

/-- **`ends(xs, k)` の仕様**: `[xs.first(k), xs.last(k)]` は、先頭の `k` 個の新しい配列（番地はいまのヒープの長さ `L`）、末尾の
`k` 個の新しい配列（番地 `L + 1`）と、その2つを並べた新しい配列（番地 `L + 2`）。`k` が長さより大きければどちらも全部。
元の配列は変えない。`k` は long に収まること。 -/
theorem ends_call (ms : Methods) (hf : ms.find? "ends" = some ArrayFirstLast.«ends») (pa : Nat)
    (xs : List Value) (n k : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some xs)
    (hlong : n ≤ 9223372036854775807) :
    table ms (k + 2) "ends" [.ref "Array" pa, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), { st with heap := st.heap ++
        [.arr (xs.take n), .arr (lastN xs n), .arr [.ref "Array" st.heap.length, .ref "Array" (st.heap.length + 1)]] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := ArrayFirstLast.«ends») (vs := [.ref "Array" pa, .int n])
    (st2 := { st with env := [("xs", .ref "Array" pa), ("k", .int n)], heap := st.heap ++
        [.arr (xs.take n), .arr (lastN xs n), .arr [.ref "Array" st.heap.length, .ref "Array" (st.heap.length + 1)]] })
    (v := .ref "Array" (st.heap.length + 2)) hf rfl (by
      rw [ArrayFirstLast.Code.«ends_eq»]
      have hp : ArrayFirstLast.«ends».params = ["xs", "k"] := rfl
      have hlx : Env.lookup [("xs", Value.ref "Array" pa), ("k", Value.int n)] "xs" = .ref "Array" pa := by
        simp [Env.lookup_cons]
      have hln : Env.lookup [("xs", Value.ref "Array" pa), ("k", Value.int n)] "k" = .int n := by simp [Env.lookup_cons]
      have ha1 := arrGet_append_list ha [.arr (xs.take n)]
      simp only [ArrayFirstLast.Code.«ends», hp, RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left, hlx, hln]
      rw [dispatch_first_n (st := ⟨[("xs", .ref "Array" pa), ("k", .int n)], st.out, st.heap, st.frames⟩) ha hlong, bindO_ok]
      simp only [hlx, hln]
      rw [dispatch_last_n (st := ⟨_, st.out, _, st.frames⟩) ha1 hlong, bindO_ok]
      simp [arrLit, allocO, List.append_assoc])
  rw [h]

end SpinelSem.Specs.ArrayFirstLast
