import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ShowTable
import SpinelSem.ShowLemmas

/-!
# tests/programs/show_table.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShowTable.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShowTable.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShowTable.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShowTable

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/show_table.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShowTable.program =
      { stdout := "[[1, 2, 3], [2, 4, 6], [3, 6, 9]]\n1\n2\n3\n2\n4\n6\n3\n6\n9\n3\n[1, -2, 30]\n1: [1, 2, 3]\n2: [2, 4, 6]\n3: [3, 6, 9]\n{\"rows\" => 3, \"last\" => [3, 6, 9], \"empty\" => [], \"nested\" => {1 => [nil, \"a\"]}}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階21: 配列と入れ子のコレクションを表示する Ruby のプログラムの定理

`tests/programs/show_table.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-show-collections.md）。

- `show_ints_call`: `show(xs)`（`xs.to_s`）は整数の配列の表示 `[1, 2, 3]` を返し、状態を変えない
- `show_rows_call`: 整数の配列を並べた配列（行の配列）なら、入れ子の表示 `[[1, 2], [3]]` を返し、状態を変えない
- `dump_ints_call`・`dump_rows_call`: `dump(xs)`（`puts xs` のあと `xs.size`）は、入れ子を平らにした1要素1行を出し、要素の数を返す
- `program_output`: ファイル全体の出力（両モード。掛け算の表の `to_s`・`puts`・式展開と、配列と Hash を値に持つ Hash の `puts`）
-/

/-! ## show(xs) -/

/-- **`show(xs)` の仕様（整数の配列）**: 番地 `b` の整数の配列 `xs` について、`[x1, x2, ...]` の文字列を返し、状態を変えない。 -/
theorem show_ints_call (ms : Methods) (hms : ms.find? "show" = some ShowTable.«show») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) :
    table ms (k + 1) "show" [.ref "Array" b] c st = (.ok (.str (intsShow xs)), st) := by
  refine table_call_pure (m := ShowTable.«show») { st with env := [("xs", .ref "Array" b)] } hms rfl ?_ rfl rfl
  rw [ShowTable.Code.«show_eq»]
  have hp : ShowTable.«show».params = ["xs"] := rfl
  simp only [ShowTable.Code.«show», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left, bindO_ok,
    Env.lookup_cons, ite_true, dispatch_array]
  exact arr_to_s_run ha (inspectTop_ints ha)

/-- **`show(xs)` の仕様（行の配列）**: 番地 `b` の配列が、整数の配列 `r.2`（番地 `r.1`。`b` とは違う）への参照を並べたものなら、
入れ子の表示 `[[...], [...]]` を返し、状態を変えない。 -/
theorem show_rows_call (ms : Methods) (hms : ms.find? "show" = some ShowTable.«show») (b k : Nat)
    (rs : List (Nat × List Int)) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet st.heap r.1 = some (ints r.2) ∧ r.1 ≠ b) :
    table ms (k + 1) "show" [.ref "Array" b] c st = (.ok (.str (rowsShow rs)), st) := by
  refine table_call_pure (m := ShowTable.«show») { st with env := [("xs", .ref "Array" b)] } hms rfl ?_ rfl rfl
  rw [ShowTable.Code.«show_eq»]
  have hp : ShowTable.«show».params = ["xs"] := rfl
  simp only [ShowTable.Code.«show», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left, bindO_ok,
    Env.lookup_cons, ite_true, dispatch_array]
  exact arr_to_s_run ha (inspectTop_rows ha hr)

/-! ## dump(xs) -/

/-- `dump(xs)` の本体の共通の形: `puts xs` で行 `ls` を出し、`xs.size` を返す。 -/
theorem dump_body (ms : Methods) (hms : ms.find? "dump" = some ShowTable.«dump») (b k : Nat) (ys : List Value)
    (ls : List String) (c : Ctx) (st : St) (ha : arrGet st.heap b = some ys)
    (hl : putsLinesTop? st.heap (.ref "Array" b) = some ls) :
    table ms (k + 1) "dump" [.ref "Array" b] c st = (.ok (.int ys.length), { st with out := (ls.map (· ++ "\n")).reverse ++ st.out }) := by
  have hp : ShowTable.«dump».params = ["xs"] := rfl
  have h := table_call (ms := ms) (k := k) (c := c) (st := st) (vs := [.ref "Array" b]) (m := ShowTable.«dump»)
    (st2 := { st with env := [("xs", .ref "Array" b)], out := (ls.map (· ++ "\n")).reverse ++ st.out }) (v := .int ys.length) hms rfl (by
      rw [ShowTable.Code.«dump_eq»]
      simp only [ShowTable.Code.«dump», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left, bindO_ok,
        Env.lookup_cons, ite_true, dispatch_array, puts]
      rw [puts_arr_run (st := { st with env := [("xs", .ref "Array" b)] }) hl, bindO_ok]
      simp only [var_run, Env.lookup_cons, ite_true, bindO_ok, dispatch_array]
      exact arr_size_run rfl ha)
  rw [h]

/-- **`dump(xs)` の仕様（整数の配列）**: 要素を1つ1行で出し、要素の数を返す。 -/
theorem dump_ints_call (ms : Methods) (hms : ms.find? "dump" = some ShowTable.«dump») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) :
    table ms (k + 1) "dump" [.ref "Array" b] c st =
      (.ok (.int xs.length), { st with out := (xs.map (toString · ++ "\n")).reverse ++ st.out }) := by
  simpa [Function.comp_def] using dump_body ms hms b k (ints xs) _ c st ha (putsLinesTop_ints ha)

/-- **`dump(xs)` の仕様（行の配列）**: 入れ子を平らにして、整数を1つ1行で出し（`rowsLines`）、行の数を返す。 -/
theorem dump_rows_call (ms : Methods) (hms : ms.find? "dump" = some ShowTable.«dump») (b k : Nat)
    (rs : List (Nat × List Int)) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet st.heap r.1 = some (ints r.2) ∧ r.1 ≠ b) :
    table ms (k + 1) "dump" [.ref "Array" b] c st =
      (.ok (.int rs.length), { st with out := ((rowsLines rs).map (· ++ "\n")).reverse ++ st.out }) := by
  simpa [rowRefs] using dump_body ms hms b k (rowRefs rs) _ c st ha (putsLinesTop_rows ha hr)

/-- 行の配列を `puts` で出した行は、行をつないだ整数の並びの1つ1行（`rowsLines` の言い換え）。 -/
theorem rowsLines_eq (rs : List (Nat × List Int)) : rowsLines rs = (rs.map (·.2)).flatten.map toString := by
  simp [rowsLines, List.map_flatten, Function.comp_def]

end SpinelSem.Specs.ShowTable
