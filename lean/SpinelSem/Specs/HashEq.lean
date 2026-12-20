import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEq
import SpinelSem.HashEqLemmas

/-!
# tests/programs/hash_eq.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEq.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEq.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_eq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEq.program =
      { stdout := "true\nfalse\nfalse\nfalse\ntrue\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue\nfalse\n1\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### Hash どうしの `==`

`same_map?(a, b)` は `a == b`。別の番地の Hash どうしで値がどれも `PlainV`（Integer・true/false・nil・String・Symbol・Integer の Range）
なら、組の数が等しく、左辺のどの組も右辺で同じキーに同じ値が対応しているかどうか（`HashSame`。並び順と既定値は問わない。`binop_hash_eq`）。
-/

/-- hash_eq.rb のメソッド表。 -/
def heMs : Methods := [HashEq.«same_map?»]

/-- **`same_map?` の仕様**: 別の番地にある Hash（組の列 `es`・`fs`、値はどれも `PlainV`）について、`same_map?(a, b)` は
`HashSame es fs` かどうかを返し、状態を変えない。どちらかの Hash には NaN のキーがないことも前提にする
（両方にあると同じオブジェクトかどうかで結果が変わる）。左辺のキーに Array・Set・Hash がないことも前提にする
（中身で比べるキー。docs/decisions/2026-12-20-array-keys.md）。前提は、ヒープが Hash を Hash として扱えること（`HashOk`: `Hash` という名前の
Struct や Comparable の include がない）。 -/
theorem same_map_call (k pa pb : Nat) (es fs : List (Value × Value)) (d1 d2 : Value) (i1 i2 : Nat) (c : Ctx) (st : St)
    (hok : HashOk st.heap) (ha : hashGet st.heap pa = some (es, d1, i1)) (hb : hashGet st.heap pb = some (fs, d2, i2))
    (hab : pa ≠ pb) (hes : ∀ p ∈ es, PlainV p.2) (hfs : ∀ p ∈ fs, PlainV p.2)
    (hnan : hasNaNKey es = false ∨ hasNaNKey fs = false) (hks : ∀ p ∈ es, refKey p.1 = false) :
    table heMs (k + 1) "same_map?" [.ref "Hash" pa, .ref "Hash" pb] c st = (.ok (.bool (decide (HashSame es fs))), st) := by
  have hb' : denote (table heMs k) HashEq.«same_map?».body c
      { st with env := ["a", "b"].zip [Value.ref "Hash" pa, .ref "Hash" pb] } =
      (.ok (.bool (decide (HashSame es fs))), { st with env := [("a", .ref "Hash" pa), ("b", .ref "Hash" pb)] }) := by
    rw [HashEq.Code.«same_map?_eq»]
    simp only [HashEq.Code.«same_map?», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip_cons_cons, List.zip_nil_right, Env.lookup, List.lookup]
    simp
    rw [binop_hash_eq (st := { st with env := [("a", .ref "Hash" pa), ("b", .ref "Hash" pb)] }) hok ha hb hab hes hfs hnan hks]
  rw [table_call (m := HashEq.«same_map?») rfl rfl hb']

end SpinelSem.Specs.HashEq
