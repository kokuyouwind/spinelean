import SpinelSem.PatternMatchLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WrapValues

/-!
# tests/programs/wrap_values.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WrapValues.Code.<メソッド名>`）と、
それが評価器と一致すること（`WrapValues.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WrapValues.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WrapValues

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/wrap_values.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WrapValues.program =
      { stdout := "value\nvalue\nlist\n[]\n[5]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 組み込みのクラスに足したクラスのメソッドと、定義の間に動く呼び出し

`Array.wrap`（`def self.wrap`）は、読む前の書き換え（`harness/source_rewrite_core_singleton.rb`、
docs/decisions/2026-12-24-core-class-stages.md）で、トップレベルのメソッド `__sr_Array_c_wrap` になる。nil は空の配列に、配列はそれ自身に、
整数はそれ1つの配列にすること、結果をもう一度 wrap しても同じ配列が返ることを示す。

`x.label` は、`class Array; def label` の前に書いた呼び出しなら `__sr_on_label_v1_0(x)`、後に書いた呼び出しなら `__sr_on_label(x)` になる
（`harness/source_rewrite_core.rb`）。配列の label が、定義の前は Object のもの、後は Array のものになることを示す。
-/

/-- `class Array; def label` の前のメソッド表（後に定義したものが先頭）。 -/
abbrev methodsBefore : Methods := [WrapValues.«__sr_on_label_v1_0», WrapValues.«__sr_Object_label», WrapValues.«__sr_Array_c_wrap»]

/-- 定義が全部すんだ後のメソッド表。 -/
abbrev methods : Methods := WrapValues.«__sr_on_label» :: WrapValues.«__sr_Array_label» :: methodsBefore

/-- **`Array.wrap(nil)` は新しい空の配列**。 -/
theorem wrap_nil (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_Array_c_wrap" [.nil] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr []] }) := by
  refine table_call (st2 := { st with env := [("x", .nil)], heap := st.heap ++ [.arr []] }) (m := WrapValues.«__sr_Array_c_wrap») rfl rfl ?_
  rw [WrapValues.Code.«__sr_Array_c_wrap_eq»]
  rfl

/-- **整数 n の `Array.wrap(n)` は、新しい配列 `[n]`**。 -/
theorem wrap_int (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_Array_c_wrap" [.int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [.int n]] }) := by
  refine table_call (st2 := { st with env := [("x", .int n)], heap := st.heap ++ [.arr [.int n]] }) (m := WrapValues.«__sr_Array_c_wrap») rfl rfl ?_
  rw [WrapValues.Code.«__sr_Array_c_wrap_eq»]
  rfl

/-- **配列 xs の `Array.wrap(xs)` は xs 自身**（写しでなく同じ配列。状態は変えない）。 -/
theorem wrap_array (a : Nat) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_Array_c_wrap" [.ref "Array" a] c st = (.ok (.ref "Array" a), st) := by
  refine table_call_pure { st with env := [("x", .ref "Array" a)] } (m := WrapValues.«__sr_Array_c_wrap») rfl rfl ?_ rfl
  rw [WrapValues.Code.«__sr_Array_c_wrap_eq»]
  rfl

/-- **`Array.wrap(Array.wrap(x))` は `Array.wrap(x)` と同じ配列**（x は nil・整数・配列）。 -/
theorem wrap_wrap (x r : Value) (k : Nat) (c : Ctx) (st st' : St) (hx : x = .nil ∨ (∃ n, x = .int n) ∨ ∃ a, x = .ref "Array" a)
    (h : table methods (k + 1) "__sr_Array_c_wrap" [x] c st = (.ok r, st')) :
    table methods (k + 1) "__sr_Array_c_wrap" [r] c st' = (.ok r, st') := by
  have hr : ∃ a, r = .ref "Array" a := by
    rcases hx with rfl | ⟨n, rfl⟩ | ⟨a, rfl⟩
    · rw [wrap_nil] at h; cases h; exact ⟨_, rfl⟩
    · rw [wrap_int] at h; cases h; exact ⟨_, rfl⟩
    · rw [wrap_array] at h; cases h; exact ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ := hr
  exact wrap_array a k c st'

/-- Object の label は、どの値にも "value" を返す（定義の前と後のどちらの表でも）。 -/
theorem object_label {ms : Methods} (hm : ms.find? "__sr_Object_label" = some WrapValues.«__sr_Object_label») (v : Value) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "__sr_Object_label" [v] c st = (.ok (.str "value"), st) :=
  table_call_pure { st with env := [("__sr_self", v)] } (m := WrapValues.«__sr_Object_label») hm rfl rfl rfl

/-- **`class Array; def label` の前に書いた `v.label` は、配列でも "value"**。 -/
theorem label_before (v : Value) (k : Nat) (c : Ctx) (st : St) :
    table methodsBefore (k + 2) "__sr_on_label_v1_0" [v] c st = (.ok (.str "value"), st) := by
  refine table_call_pure { st with env := [("r", v)] } (m := WrapValues.«__sr_on_label_v1_0») rfl rfl ?_ rfl
  rw [WrapValues.Code.«__sr_on_label_v1_0_eq»]
  exact object_label (ms := methodsBefore) rfl v k c { st with env := [("r", v)] }

/-- **後に書いた `v.label` は、配列なら "list"、整数なら "value"**。 -/
theorem label_after (v : Value) (k : Nat) (c : Ctx) (st : St) (hv : (∃ n, v = .int n) ∨ ∃ a, v = .ref "Array" a) :
    table methods (k + 2) "__sr_on_label" [v] c st = (.ok (.str (if isAVH st.heap v "Array" then "list" else "value")), st) := by
  refine table_call_pure { st with env := [("r", v)] } (m := WrapValues.«__sr_on_label») rfl rfl ?_ rfl
  rw [WrapValues.Code.«__sr_on_label_eq»]
  rcases hv with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rw [isAVH_int_array]
    exact object_label (ms := methods) rfl (.int n) k c { st with env := [("r", .int n)] }
  · rw [isAVH_arr_array]
    exact table_call_pure (ms := methods) (f := "__sr_Array_label") (k := k) (vs := [.ref "Array" a]) (c := c) (st := { st with env := [("r", .ref "Array" a)] })
      { st with env := [("__sr_self", .ref "Array" a)] } (m := WrapValues.«__sr_Array_label») rfl rfl rfl rfl

end SpinelSem.Specs.WrapValues
