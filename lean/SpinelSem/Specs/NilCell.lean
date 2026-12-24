import SpinelSem.SpecSupport
import SpinelSem.FromRuby.NilCell

/-!
# tests/programs/nil_cell.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`NilCell.Code.<メソッド名>`）と、
それが評価器と一致すること（`NilCell.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/NilCell.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.NilCell

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/nil_cell.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel NilCell.program =
      { stdout := "[ab][-]\n[12][]\n-\na,-,3\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 組み込みの `to_s` を定義し直したときの式展開

`class NilClass; def to_s` は、読む前の書き換え（`harness/source_rewrite_implicit.rb`、docs/decisions/2026-12-24-implicit-callers.md）で
トップレベルのメソッド `__sr_NilClass_to_s` になり、式展開の `#{x}` は `#{__sr_core_text(x)}` になる。`cell(x)` が、nil なら新しい定義の
"-" を、整数と文字列なら組み込みの表示をかぎかっこで囲むこと、`row(x, y)` が2つを並べることを、すべての値について示す。
-/

/-- 定義が全部すんだ後のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods :=
  [NilCell.«row», NilCell.«cell», NilCell.«__sr_core_show», NilCell.«__sr_core_text», NilCell.«__sr_core_str», NilCell.«__sr_on_to_s»,
   NilCell.«__sr_NilClass_to_s»]

/-- 表のマスに入れる値（nil・整数・文字列）と、その表示。 -/
inductive Shows : Value → String → Prop
  | nil : Shows .nil "-"
  | int (n : Int) : Shows (.int n) (toString n)
  | str (s : String) : Shows (.str s) s

/-- 足した `to_s` と組み込みの `to_s` の呼び分け。nil は "-"、整数は十進の表示。 -/
theorem on_to_s {v : Value} {s : String} (h : Shows v s) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "__sr_on_to_s" [v] c st = (.ok (.str s), st) := by
  refine table_call_pure { st with env := [("r", v)] } (m := NilCell.«__sr_on_to_s») rfl rfl ?_ rfl
  rw [NilCell.Code.«__sr_on_to_s_eq»]
  cases h with
  | nil =>
    exact table_call_pure (ms := methods) (f := "__sr_NilClass_to_s") (k := k) (vs := [.nil]) (c := c) (st := { st with env := [("r", .nil)] })
      { st with env := [("__sr_self", .nil)] } (m := NilCell.«__sr_NilClass_to_s») rfl rfl rfl rfl
  | int n => rfl
  | str s => rfl

/-- 式展開に入る文字列。 -/
theorem core_text {v : Value} {s : String} (h : Shows v s) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 3) "__sr_core_text" [v] c st = (.ok (.str s), st) := by
  refine table_call_pure { st with env := [("r", v)] } (m := NilCell.«__sr_core_text») rfl rfl ?_ rfl
  rw [NilCell.Code.«__sr_core_text_eq»]
  change NilCell.Code.«__sr_core_text» _ c { st with env := [("r", v)] } = _
  have str (st : St) : table methods (k + 2) "__sr_core_str" [.str s] c st = (.ok (.str s), st) :=
    table_call_pure { st with env := [("t", .str s)] } (m := NilCell.«__sr_core_str») rfl rfl rfl rfl
  have to_s := on_to_s h k c { st with env := [("r", v)] }
  cases h with
  | str s => rfl
  | nil =>
    have hn (st : St) : isAM "String" .nil c st = (.ok (.bool false), st) := rfl
    simp [NilCell.Code.«__sr_core_text», rubym, hn, to_s, str]
  | int n =>
    have hn (st : St) : isAM "String" (.int n) c st = (.ok (.bool false), st) := rfl
    simp only [show toString n = n.repr from rfl] at to_s str ⊢
    simp [NilCell.Code.«__sr_core_text», rubym, hn, to_s, str]

/-- **`cell(x)` は、x の表示をかぎかっこで囲んだ文字列**（nil は定義し直した "-"）。状態は変えない。 -/
theorem cell_spec {v : Value} {s : String} (h : Shows v s) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 4) "cell" [v] c st = (.ok (.str ("[" ++ s ++ "]")), st) := by
  refine table_call_pure { st with env := [("x", v)] } (m := NilCell.«cell») rfl rfl ?_ rfl
  rw [NilCell.Code.«cell_eq»]
  change NilCell.Code.«cell» _ c { st with env := [("x", v)] } = _
  simp [NilCell.Code.«cell», rubym, core_text h, String.append_assoc]

/-- **`row(x, y)` は、2つのマスを並べた文字列**。 -/
theorem row_spec {v w : Value} {s t : String} (hv : Shows v s) (hw : Shows w t) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 5) "row" [v, w] c st = (.ok (.str ("[" ++ s ++ "]" ++ ("[" ++ t ++ "]"))), st) := by
  refine table_call_pure { st with env := [("x", v), ("y", w)] } (m := NilCell.«row») rfl rfl ?_ rfl
  rw [NilCell.Code.«row_eq»]
  change NilCell.Code.«row» _ c { st with env := [("x", v), ("y", w)] } = _
  simp [NilCell.Code.«row», rubym, cell_spec hv, cell_spec hw]

end SpinelSem.Specs.NilCell
