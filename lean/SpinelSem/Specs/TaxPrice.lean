import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TaxPrice
import SpinelSem.DataLemmas
import SpinelSem.StructLemmas
import SpinelSem.KernelRfl

/-!
# tests/programs/tax_price.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TaxPrice.Code.<メソッド名>`）と、
それが評価器と一致すること（`TaxPrice.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TaxPrice.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TaxPrice

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tax_price.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TaxPrice.program =
      { stdout := "#<struct Price yen=500, tax=50>\n550\n1357\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Struct のクラスメソッド

`Struct.new` のブロックに書いた `def self.with_tax` は、読む前の書き換え（`harness/source_rewrite_record_class.rb`、
docs/decisions/2026-12-24-record-class-methods.md）で、モジュール `Price__sr_class` の関数になる。中の `new` は `Price.new`。

- `with_tax_call`: `Price.with_tax(n)` は、`yen` が n、`tax` が n / 10（切り下げ）の Price を1つ作って返す
- `total_call`: `price.total` は、2つのメンバーの和を返す
- `pay_call`: `pay(n)` は n + n / 10 を返す。前からあるオブジェクトも出力も変えない

前提: Spinel モードでは、税と合計が int64 に収まる。
-/

/-- 3つの定義の後のメソッド表。 -/
abbrev methods : Methods := TaxPrice.«pay» :: (TaxPrice.«Price__sr_class».methodsIn [] ++ TaxPrice.«Price».methodsIn [])

/-- `yen` 円と `tax` 円の Price のメンバー。 -/
abbrev price (yen tax : Int) : List (String × Value) := recordFields ["yen", "tax"] [.int yen, .int tax]

/-- **`Price.with_tax(n)` の仕様**: ヒープの末尾に、`yen` が n、`tax` が n / 10 の Price を置いて返す。 -/
theorem with_tax_call (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n.fdiv 10)) :
    table methods (k + 2) "Price__sr_class.with_tax" [.int n] c st =
      (.ok (.ref "Price" st.heap.length), { st with heap := st.heap ++ [.fields (price n (n.fdiv 10))] }) := by
  rw [table_call (m := { TaxPrice.Price__sr_class.«self.with_tax» with name := "Price__sr_class.with_tax" })
    (st2 := { st with env := [("yen", .int n)], heap := st.heap ++ [.fields (price n (n.fdiv 10))] }) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods (k + 1)) TaxPrice.Price__sr_class.«self.with_tax».body c { st with env := [("yen", .int n)] } = _
  rw [TaxPrice.Code.Price__sr_class.«self.with_tax_eq»]
  have hn := record_new_call (ms := methods) (k := k) (c := c) (cls := "Price") (xs := ["yen", "tax"]) (vs := [.int n, .int (n.fdiv 10)])
    (st := { st with env := [("yen", .int n)] })
    (m := { name := ctorName "Price", params := [ctorKey, "yen", "tax"], defaults := [.nil, .nil], body := recordCtorBody ["yen", "tax"], arityMsg := some "struct size differs" })
    (by kernel_rfl) rfl rfl rfl (by decide)
  simp [TaxPrice.Code.Price__sr_class.«self.with_tax», rubym, Env.lookup_cons, evalBinOp_div (by decide : (10 : Int) ≠ 0) h, hn]

/-- **`price.total` の仕様**: 2つのメンバーの和を返す。 -/
theorem total_call (a : Nat) (yen tax : Int) (k : Nat) (c : Ctx) (st : St) (ha : fieldsGet st.heap a = some (price yen tax))
    (h : Fits c.mode (yen + tax)) :
    table methods (k + 2) (methodKey "Price" "total") [.ref "Price" a] c st = (.ok (.int (yen + tax)), st) := by
  refine table_call_pure { st with env := [(selfKey, .ref "Price" a)] } (m := ClassMember.toMethod "Price" (.defn TaxPrice.Price.«total»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) TaxPrice.Price.«total».body c { st with env := [(selfKey, .ref "Price" a)] } = _
  rw [TaxPrice.Code.Price.«total_eq»]
  have hy := struct_reader_call (ms := methods) (k := k) (c := c) (cls := "Price") (x := "yen") (st := { st with env := [(selfKey, .ref "Price" a)] }) (by kernel_rfl) ha
  have ht := struct_reader_call (ms := methods) (k := k) (c := c) (cls := "Price") (x := "tax") (st := { st with env := [(selfKey, .ref "Price" a)] }) (by kernel_rfl) ha
  have hy' : Env.lookup (price yen tax) "@yen" = .int yen := rfl
  have ht' : Env.lookup (price yen tax) "@tax" = .int tax := rfl
  have hself : selfVal c { st with env := [(selfKey, .ref "Price" a)] } = (.ok (.ref "Price" a), { st with env := [(selfKey, .ref "Price" a)] }) := by
    simp [selfVal, evalSelf, liftE, selfKey]
  simp only [TaxPrice.Code.Price.«total», RubyM.bind_run, hself, bindO_ok,
    dispatch_ref (cls := "Price") (f := "yen") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Price") (f := "tax") _ _ (by simp) (by simp) (by simp), hy, ht]
  rw [show "@" ++ "yen" = "@yen" from rfl, show "@" ++ "tax" = "@tax" from rfl, hy', ht']
  simp [rubym, evalBinOp_add h]

/-- **`pay(n)` の仕様**: 値段と、その 1 割の税（1円未満は切り下げ）の合計を返す。Price を1つ作るほかは、何も変えない。 -/
theorem pay_call (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n.fdiv 10)) (hs : Fits c.mode (n + n.fdiv 10)) :
    table methods (k + 3) "pay" [.int n] c st =
      (.ok (.int (n + n.fdiv 10)), { st with heap := st.heap ++ [.fields (price n (n.fdiv 10))] }) := by
  rw [table_call (m := TaxPrice.«pay») (st2 := { st with env := [("yen", .int n)], heap := st.heap ++ [.fields (price n (n.fdiv 10))] }) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods (k + 2)) TaxPrice.«pay».body c { st with env := [("yen", .int n)] } = _
  rw [TaxPrice.Code.«pay_eq»]
  have hw := with_tax_call n k c { st with env := [("yen", .int n)] } h
  have ht := total_call st.heap.length n (n.fdiv 10) k c { st with env := [("yen", .int n)], heap := st.heap ++ [.fields (price n (n.fdiv 10))] }
    (by simp [fieldsGet]) hs
  simp only [TaxPrice.Code.«pay», RubyM.bind_run, var_run, Env.lookup_cons, bindO_ok]
  simp [rubym, hw, dispatch_ref (cls := "Price") (f := "total") _ _ (by simp) (by simp) (by simp), ht]

end SpinelSem.Specs.TaxPrice
