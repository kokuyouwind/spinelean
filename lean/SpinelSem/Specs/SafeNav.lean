import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SafeNav
import SpinelSem.ExcLemmas

/-!
# tests/programs/safe_nav.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SafeNav.Code.<メソッド名>`）と、
それが評価器と一致すること（`SafeNav.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SafeNav.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SafeNav

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/safe_nav.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SafeNav.program =
      { stdout := "2\nnil\nnil\n3\nnil\n[nil, 0]\n[[0, 1], 1]\n\"false\"\nnil\n[6, 2, 4]\nnil\nnil\nevaluated\n[3, 1, 2, nil]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-! ### len_or_nil（`s&.length`） -/

/-- `&.` の判定 `is_a?(NilClass)` は、ヒープによらず nil だけを真にする。 -/
theorem isAVH_nil_nilClass (h : Heap) : isAVH h .nil "NilClass" = true := rfl
theorem isAVH_str_nilClass (h : Heap) (t : String) : isAVH h (.str t) "NilClass" = false := rfl

/-- **`len_or_nil(nil)` の仕様**: レシーバが nil なので `length` を呼ばずに nil を返し、状態を変えない。 -/
theorem len_or_nil_nil_call (ms : Methods) (hf : ms.find? "len_or_nil" = some SafeNav.«len_or_nil») (k : Nat)
    (c : Ctx) (st : St) :
    table ms (k + 1) "len_or_nil" [.nil] c st = (.ok .nil, st) := by
  refine table_call_pure (m := SafeNav.«len_or_nil») { st with env := [("%sn0", .nil), ("s", .nil)] } hf rfl ?_ rfl
  rw [SafeNav.Code.«len_or_nil_eq»]
  simp [SafeNav.Code.«len_or_nil», SafeNav.«len_or_nil», var_run, assign_run, isAM_run, isAVH_nil_nilClass, rubym, Env.set, Env.lookup_cons]

/-- **`len_or_nil(t)` の仕様**（`t` は String）: nil でないので `t.length` を呼び、文字の数を返す。状態を変えない。 -/
theorem len_or_nil_str_call (ms : Methods) (hf : ms.find? "len_or_nil" = some SafeNav.«len_or_nil») (t : String) (k : Nat)
    (c : Ctx) (st : St) :
    table ms (k + 1) "len_or_nil" [.str t] c st = (.ok (.int t.length), st) := by
  refine table_call_pure (m := SafeNav.«len_or_nil») { st with env := [("%sn0", .str t), ("s", .str t)] } hf rfl ?_ rfl
  rw [SafeNav.Code.«len_or_nil_eq»]
  simp [SafeNav.Code.«len_or_nil», SafeNav.«len_or_nil», var_run, assign_run, isAM_run, isAVH_str_nilClass, rubym, Env.set,
    Env.lookup_cons, dispatch_str, evalSend]

end SpinelSem.Specs.SafeNav
