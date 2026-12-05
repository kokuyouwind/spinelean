import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FrangeLast
import SpinelSem.FloatRangeLastLemmas

/-!
# tests/programs/frange_last.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FrangeLast.Code.<メソッド名>`）と、
それが評価器と一致すること（`FrangeLast.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FrangeLast.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FrangeLast

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/frange_last.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FrangeLast.program =
      { stdout := "[2]\n[1, 2]\n[1, 2]\n[2, 3, 4]\n[]\n[1, 2]\n[]\n[-1, 0, 1]\nerror: negative array size\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階102: `1..f` の `last(n)`

`tail(f, n)` は `(1..f).last(n)`。終わりが Float なので `to_a` の `last(n)` になる（`FloatRangeLastLemmas.lean`）。`1..f` の値の数
`N` は、`each` が `1 + i` を渡すのが `i < N` のとき（`frangeIn`。`1 + i <= f` を正確に比べる）として与える。
-/

/-- **`tail(f, n)` の仕様**（`f` は NaN でない Float、`0 <= n` は long に収まる）: `1..f` の値が `1, 2, ..., N` のとき、`N - n + 1`
（`n` が `N` より大きければ 1）から `N` までの Integer の新しい配列を返す。ヒープは `to_a` の配列 `[1, ..., N]` と結果の配列の
2つぶん伸び、ほかは変えない。`Range#last`・`Range#to_a` を定義し直していないこと（`NoDef`）と、`N` が繰り返しの上限より
小さいこと。 -/
theorem tail_call (ms : Methods) (hf : ms.find? "tail" = some FrangeLast.«tail») (hms : NoDef ms "Range#last")
    (hms' : NoDef ms "Range#to_a") (f : Float.Model) (n N k : Nat) (c : Ctx) (st : St)
    (hnan : (cmpIntFloat 1 f).isSome = true)
    (hlt : ∀ i, i < N → frangeIn 1 (.float f) false i = true) (hge : frangeIn 1 (.float f) false N = false)
    (hfuel : N < c.fuel) (hn : n ≤ 9223372036854775807) :
    table ms (k + 3) "tail" [.float f, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr (intsFrom 1 N), .arr (intsFrom (1 + (N - n : Nat)) (min n N))] }) := by
  have h := table_call (k := k + 2) (c := c) (st := st) (m := FrangeLast.«tail») (vs := [.float f, .int n])
    (st2 := { st with env := [("f", .float f), ("n", .int n)], heap := st.heap ++ [.arr (intsFrom 1 N), .arr (lastN (intsFrom 1 N) n)] })
    (v := .ref "Array" (st.heap.length + 1)) hf rfl (by
      rw [FrangeLast.Code.«tail_eq»]
      have hp : FrangeLast.«tail».params = ["f", "n"] := rfl
      have hc0 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
      simp only [FrangeLast.Code.«tail», hp, RubyM.bind_run, lit_run hc0, var_run, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left]
      have hlf : Env.lookup [("f", Value.float f), ("n", Value.int n)] "f" = .float f := by simp [Env.lookup_cons]
      have hln : Env.lookup [("f", Value.float f), ("n", Value.int n)] "n" = .int n := by simp [Env.lookup_cons]
      rw [hlf, rangeM_if false 1 f hnan, bindO_ok, hln]
      simp only [dispatch, dispatchO, show frangeFallback (.float f) "last" = true from rfl, ite_true]
      exact frange_last_call hms hms' hlt hge hfuel hn)
  rw [h, lastN_intsFrom]

end SpinelSem.Specs.FrangeLast
