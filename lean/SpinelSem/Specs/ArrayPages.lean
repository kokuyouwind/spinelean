import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayPages
import SpinelSem.ArrayMoreLemmas
import SpinelSem.StringLemmas

/-!
# tests/programs/array_pages.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayPages.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayPages.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayPages.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayPages

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_pages.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayPages.program =
      { stdout := "[3, 1, 4]\n[2, 6]\nnil\n[1, 2, 3, 5]\n\"---\"\n[3, 4, 5, 2, 6]\n[[1, 3, 5], [2, 4, 6]]\n[1, 3, 1, 4, 2, 3, 2, 4]\n6\n[3, 4, nil]\n[1, 4, 1]\n[3, 5, 9, 2, 6]\n3\nnil\n[2, 5, 6, 9]\nnil\n3\n2\n[9, 2, 6]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **page の仕様**: 番地 `a` の配列 `xs` について、`page(xs, pg, k)` は `pg * k` 番目から `k` 個（末尾までに足りなければ
末尾まで）の新しい配列をヒープの末尾に置いて返す（`pg * k` が長さ以下で long に収まり、モードの範囲に収まるとき）。 -/
theorem page_call (ms : Methods) (hf : ms.find? "page" = some ArrayPages.«page») (a : Nat) (xs : List Value)
    (pg k : Nat) (n : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap a = some xs)
    (hle : pg * k ≤ xs.length) (hl : pg * k ≤ 9223372036854775807) (hk : k ≤ 9223372036854775807)
    (hfit : Fits c.mode ((pg : Int) * k)) :
    table ms (n + 1) "page" [.ref "Array" a, .int pg, .int k] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((xs.drop (pg * k)).take k)] }) := by
  have hs := arraySendO_slice2 (mode := c.mode) (st := { st with env := [("items", .ref "Array" a), ("pg", .int pg), ("k", .int k)] })
    ha (i := pg * k) (n := k) hle hl hk
  have hb : denote (table ms n) ArrayPages.«page».body c { st with env := ArrayPages.«page».params.zip [.ref "Array" a, .int pg, .int k] } =
      (.ok (.ref "Array" st.heap.length), { st with env := [("items", .ref "Array" a), ("pg", .int pg), ("k", .int k)], heap := st.heap ++ [.arr ((xs.drop (pg * k)).take k)] }) := by
    rw [ArrayPages.Code.«page_eq»]
    simp only [ArrayPages.Code.«page», ArrayPages.«page», List.zip, List.zipWith, RubyM.bind_run, var_run,
      Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, binop_int, evalBinOp_mul hfit, liftE_ok]
    simp only [show ("pg" == "items") = false by decide, show ("k" == "items") = false by decide,
      show ("k" == "pg") = false by decide, Bool.false_eq_true, ite_false, ite_true]
    simp only [binop_int, evalBinOp_mul hfit, liftE_ok, bindO_ok, List.lookup, beq_self_eq_true, ite_true,
      show ("k" == "items") = false by decide, show ("k" == "pg") = false by decide, Bool.false_eq_true, ite_false]
    rw [dispatch_array, show ((pg : Int) * k) = ((pg * k : Nat) : Int) by push_cast; rfl, hs]
    simp [allocO]
  rw [table_call hf rfl hb]

/-- **merge_lists の仕様**: 番地 `a`・`b` の配列 `xs`・`ys`（要素が Integer・String・Symbol・nil・true・false・NaN でない Float）
について、`merge_lists(xs, ys)` は `eqlUniq (xs ++ ys)` の新しい配列を返す。その要素はどちらかの配列にあるものだけで、
`eql?` で重ならない（`eqlUniq_append_mem`・`eqlUniq_nodup`）。 -/
theorem merge_lists_call (ms : Methods) (hf : ms.find? "merge_lists" = some ArrayPages.«merge_lists») (a b : Nat)
    (xs ys : List Value) (n : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap a = some xs) (hb' : arrGet st.heap b = some ys)
    (hok : eqlSetOk [xs, ys] = true) :
    table ms (n + 1) "merge_lists" [.ref "Array" a, .ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (eqlUniq (xs ++ ys))] }) := by
  have hs := arraySendO_or (mode := c.mode) (st := { st with env := [("a", .ref "Array" a), ("b", .ref "Array" b)] }) ha hb' hok
  have hb : denote (table ms n) ArrayPages.«merge_lists».body c
      { st with env := ArrayPages.«merge_lists».params.zip [.ref "Array" a, .ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), { st with env := [("a", .ref "Array" a), ("b", .ref "Array" b)], heap := st.heap ++ [.arr (eqlUniq (xs ++ ys))] }) := by
    rw [ArrayPages.Code.«merge_lists_eq»]
    simp only [ArrayPages.Code.«merge_lists», ArrayPages.«merge_lists», List.zip, List.zipWith, RubyM.bind_run, var_run,
      Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, show ("b" == "a") = false by decide, Bool.false_eq_true,
      ite_false, ite_true]
    rw [dispatch_array, hs]
    simp [allocO]
  rw [table_call hf rfl hb]

/-- **ruler の仕様**: `ruler(n)` は `"-"` を `n` 個並べた新しい配列を返す（`n` は 2^30 以下）。リテラルの `["-"]` も
ヒープに置くので、ヒープは2つ伸びる。 -/
theorem ruler_call (ms : Methods) (hf : ms.find? "ruler" = some ArrayPages.«ruler») (m : Nat) (hm : m ≤ 2 ^ 30)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "ruler" [.int m] c st =
      (.ok (.ref "Array" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.str "-"], .arr (List.replicate m (Value.str "-"))] }) := by
  have hb : denote (table ms n) ArrayPages.«ruler».body c { st with env := ArrayPages.«ruler».params.zip [.int m] } =
      (.ok (.ref "Array" (st.heap.length + 1)), { st with env := [("n", .int m)], heap := st.heap ++ [.arr [.str "-"], .arr (List.replicate m (Value.str "-"))] }) := by
    rw [ArrayPages.Code.«ruler_eq»]
    have hl : arrGet (st.heap ++ [.arr [.str "-"]]) st.heap.length = some [.str "-"] := by simp [arrGet]
    have ht := binopO_arr_times (mode := c.mode) (st := { st with env := [("n", .int m)], heap := st.heap ++ [.arr [.str "-"]] })
      (a := st.heap.length) hl (n := m) (by simpa using hm)
    simp only [ArrayPages.Code.«ruler», ArrayPages.«ruler», List.zip, List.zipWith, RubyM.bind_run, var_run,
      Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, strLit_run (show isAscii "-" = true by decide), arrLit, allocO,
      ite_true]
    rw [show binop .mul (.ref "Array" st.heap.length) (.int m) c _ = _ from ht]
    simp [allocO, List.flatten_replicate_singleton]
  rw [table_call hf rfl hb]

end SpinelSem.Specs.ArrayPages
