import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PatternArea
import SpinelSem.PatternMatchLemmas

/-!
# tests/programs/pattern_area.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PatternArea.Code.<メソッド名>`）と、
それが評価器と一致すること（`PatternArea.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PatternArea.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PatternArea

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/pattern_area.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PatternArea.program =
      { stdout := "12\n12\n0\n0\n1\n2\n3\n4\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `case/in` の配列のパターン

docs/decisions/2026-12-18-pattern-matching.md。`area(shape)` は

```ruby
case shape
in [:circle, r] then 3 * r * r
in [:rect, w, h] then w * h
else 0
end
```

で、`harness/ast.rb` はこれを `deconstruct`（case ごとに1回）・`length`・`[]`・`===` の呼び出しに読み替える。
補題は `lean/SpinelSem/PatternMatchLemmas.lean`。

- `area_circle`: `[:circle, r]` の配列なら `3 * r * r`
- `area_rect`: `[:rect, w, h]` の配列なら `w * h`（最初の `in` は長さで外れ、2つ目の `in` は deconstruct の結果を使い回す）
- `area_int`: Integer なら（`deconstruct` を持たないので）どの `in` にも合わず `else` の 0

どれも状態（出力・ヒープ・ローカル変数）を変えない。値は long に収まること（Spinel モード）。
-/

/-- **`[:circle, r]` の面積**: `3 * r * r`。 -/
theorem area_circle (ms : Methods) (k : Nat) (hf : ms.find? "area" = some PatternArea.«area») (pa : Nat) (r : Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap pa = some [.sym "circle", .int r]) (h3 : Fits c.mode (3 * r))
    (h33 : Fits c.mode (3 * r * r)) :
    table ms (k + 2) "area" [.ref "Array" pa] c st = (.ok (.int (3 * r * r)), st) := by
  refine table_call_pure_of hf rfl ⟨?s, ?e, ?o, ?hh⟩
  case e =>
    rw [PatternArea.Code.«area_eq»]
    have hp : PatternArea.«area».params = ["shape"] := rfl
    have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl1 : ∀ s, lit 1 c s = (.ok (.int 1), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl2 : ∀ s, lit 2 c s = (.ok (.int 2), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl3 : ∀ s, lit 3 c s = (.ok (.int 3), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    simp only [PatternArea.Code.«area», hp, List.zip_cons_cons, List.zip_nil_left, RubyM.bind_run, var_run,
      assign_run, bindO_ok, andM_run, isAM_run]
    simp [Env.set, Env.lookup_cons, ha, RubyM.bind_run, var_run, assign_run, bindO_ok, orM_run, isAM_run,
      isAVH_arr_array, dispatch_array, arr_deconstruct_run, arr_length_run, arr_index_run, Value.truthy,
      hl0, hl1, hl2, hl3, symLit_run, dispatch_sym_eqq, arrIndex, binop, binopO, evalBinOp_eq, evalBinOp_mul h3,
      evalBinOp_mul h33, liftE, normIndex, andM_run, map_run]
    rfl
  all_goals rfl

/-- **`[:rect, w, h]` の面積**: `w * h`。 -/
theorem area_rect (ms : Methods) (k : Nat) (hf : ms.find? "area" = some PatternArea.«area») (pa : Nat) (w h : Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap pa = some [.sym "rect", .int w, .int h]) (hwh : Fits c.mode (w * h)) :
    table ms (k + 2) "area" [.ref "Array" pa] c st = (.ok (.int (w * h)), st) := by
  refine table_call_pure_of hf rfl ⟨?s, ?e, ?o, ?hh⟩
  case e =>
    rw [PatternArea.Code.«area_eq»]
    have hp : PatternArea.«area».params = ["shape"] := rfl
    have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl1 : ∀ s, lit 1 c s = (.ok (.int 1), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl2 : ∀ s, lit 2 c s = (.ok (.int 2), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    have hl3 : ∀ s, lit 3 c s = (.ok (.int 3), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    simp only [PatternArea.Code.«area», hp, List.zip_cons_cons, List.zip_nil_left, RubyM.bind_run, var_run,
      assign_run, bindO_ok, andM_run, isAM_run]
    simp [Env.set, Env.lookup_cons, ha, RubyM.bind_run, var_run, assign_run, bindO_ok, andM_run, orM_run, isAM_run,
      isAVH_arr_array, dispatch_array, arr_deconstruct_run, arr_length_run, arr_index_run, Value.truthy,
      hl0, hl1, hl2, hl3, symLit_run, dispatch_sym_eqq, arrIndex, binop, binopO, evalBinOp_eq, evalBinOp_mul hwh,
      liftE, normIndex, map_run]
    rfl
  all_goals rfl

/-- **Integer は図形でない**: どの `in` にも合わず 0。 -/
theorem area_int (ms : Methods) (k : Nat) (hf : ms.find? "area" = some PatternArea.«area») (n : Int) (c : Ctx)
    (st : St) :
    table ms (k + 2) "area" [.int n] c st = (.ok (.int 0), st) := by
  refine table_call_pure_of hf rfl ⟨?s, ?e, ?o, ?hh⟩
  case e =>
    rw [PatternArea.Code.«area_eq»]
    have hp : PatternArea.«area».params = ["shape"] := rfl
    have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => lit_run (fits_of_nonneg (by decide) (by decide))
    simp only [PatternArea.Code.«area», hp, List.zip_cons_cons, List.zip_nil_left, RubyM.bind_run, var_run,
      assign_run, bindO_ok, andM_run, isAM_run]
    simp [Env.set, Env.lookup_cons, RubyM.bind_run, var_run, assign_run, bindO_ok, andM_run, orM_run, isAM_run,
      isAVH_int_array, isAVH_int_matchData, Value.truthy, hl0, map_run]
    rfl
  all_goals rfl

end SpinelSem.Specs.PatternArea
