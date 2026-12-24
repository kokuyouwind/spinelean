import SpinelSem.KernelRfl
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PricedGoods

/-!
# tests/programs/priced_goods.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PricedGoods.Code.<メソッド名>`）と、
それが評価器と一致すること（`PricedGoods.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PricedGoods.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PricedGoods

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/priced_goods.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PricedGoods.program =
      { stdout := "55\n1265\n1200\n675\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### モジュールのメソッドの中の super

`super` は、読む前の書き換え（`harness/source_rewrite_super.rb`、docs/decisions/2026-12-24-super-inheritance.md）で、次のメソッドの中身
`__sr_super_<クラス>_price` の直接の呼び出しになる。次のメソッドは `SaleGoods` の ancestors（SaleGoods、Taxed、Discounted、Goods）の順に決まる。

- `goods_price`: `Goods` の値段は `n * 100`
- `sale_price`: `SaleGoods` の値段は、割引の後に税をかけた `(n * 100 - 50) * 110 / 100`（端数は切り捨て）
- `sale_price_order`: 税をかけてから割り引く順の値段とは、いつも違う

前提: Spinel モードでは、計算の途中の値が int64 に収まる。
-/

/-- クラスとモジュールを定義した後のメソッド表。 -/
abbrev modules : Methods := PricedGoods.«Taxed».methodsIn (PricedGoods.«Discounted».methodsIn []) ++ PricedGoods.«Discounted».methodsIn []
/-- `class Goods` の後のメソッド表。 -/
abbrev goodsMethods : Methods := PricedGoods.«Goods».methodsIn modules ++ modules
/-- `class SaleGoods < Goods` の後のメソッド表。 -/
abbrev methods : Methods := PricedGoods.«SaleGoods».methodsIn goodsMethods ++ goodsMethods

/-- `C` のオブジェクトを self、`n` を引数にして動かすメソッドの本体の状態。 -/
abbrev inBody (C : String) (n : Int) (st : St) : St := { st with env := [(selfKey, .obj C []), ("n", .int n)] }

/-- `Goods#price` の中身。`Goods` でも `SaleGoods` でも `n * 100`。 -/
theorem goods_body {f : String} (C : String) (hf : methods.find? f = some
      { name := f, params := [selfKey, "n"], body := PricedGoods.Goods.«__sr_super_Goods_price».body })
    (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 100)) :
    table methods (k + 1) f [.obj C [], .int n] c st = (.ok (.int (n * 100)), st) := by
  refine table_call_pure (inBody C n st) hf rfl ?_ rfl rfl rfl
  show denote (table methods k) PricedGoods.Goods.«__sr_super_Goods_price».body c (inBody C n st) = _
  rw [PricedGoods.Code.Goods.«__sr_super_Goods_price_eq»]
  simp [PricedGoods.Code.Goods.«__sr_super_Goods_price», rubym, Env.lookup, List.lookup, selfKey, evalBinOp_mul h]

/-- **`Goods.new.price(n)` は `n * 100`**（状態は変えない）。 -/
theorem goods_price (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 100)) :
    table methods (k + 2) (methodKey "Goods" "price") [.obj "Goods" [], .int n] c st = (.ok (.int (n * 100)), st) := by
  refine table_call_pure (inBody "Goods" n st) (m := ClassMember.toMethod "Goods" (.defn PricedGoods.Goods.«price»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) PricedGoods.Goods.«price».body c (inBody "Goods" n st) = _
  rw [PricedGoods.Code.Goods.«price_eq»]
  exact goods_body "Goods" (by kernel_rfl) n k c (inBody "Goods" n st) h

/-- `Discounted#price` の super は `Goods#price` で、`SaleGoods` では `n * 100 - 50`。 -/
theorem discounted_body (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 100)) (h' : Fits c.mode (n * 100 - 50)) :
    table methods (k + 2) (methodKey "SaleGoods" "__sr_super_Discounted_price") [.obj "SaleGoods" [], .int n] c st =
      (.ok (.int (n * 100 - 50)), st) := by
  refine table_call_pure (inBody "SaleGoods" n st)
    (m := ClassMember.toMethod "SaleGoods" (.defn PricedGoods.Discounted.«__sr_super_Discounted_price»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) PricedGoods.Discounted.«__sr_super_Discounted_price».body c (inBody "SaleGoods" n st) = _
  rw [PricedGoods.Code.Discounted.«__sr_super_Discounted_price_eq»]
  have hs : dispatch (table methods (k + 1)) (.obj "SaleGoods" []) "__sr_super_Goods_price" [.int n] c (inBody "SaleGoods" n st) =
      (.ok (.int (n * 100)), inBody "SaleGoods" n st) := goods_body "SaleGoods" (by kernel_rfl) n k c _ h
  simp only [PricedGoods.Code.Discounted.«__sr_super_Discounted_price», RubyM.bind_run, var_run, bindO_ok,
    show selfVal c (inBody "SaleGoods" n st) = (.ok (.obj "SaleGoods" []), inBody "SaleGoods" n st) from rfl,
    show Env.lookup (inBody "SaleGoods" n st).env "n" = .int n from rfl, hs]
  simp [rubym, evalBinOp_sub h']

/-- **`SaleGoods.new.price(n)` は、割引の後に税をかけた `(n * 100 - 50) * 110 / 100`**（状態は変えない）。 -/
theorem sale_price (n : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n * 100)) (h' : Fits c.mode (n * 100 - 50))
    (ht : Fits c.mode ((n * 100 - 50) * 110)) (hd : Fits c.mode (((n * 100 - 50) * 110).fdiv 100)) :
    table methods (k + 3) (methodKey "SaleGoods" "price") [.obj "SaleGoods" [], .int n] c st =
      (.ok (.int (((n * 100 - 50) * 110).fdiv 100)), st) := by
  refine table_call_pure (inBody "SaleGoods" n st) (m := ClassMember.toMethod "SaleGoods" (.defn PricedGoods.Taxed.«price»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 2)) PricedGoods.Taxed.«price».body c (inBody "SaleGoods" n st) = _
  rw [PricedGoods.Code.Taxed.«price_eq»]
  have hs : dispatch (table methods (k + 2)) (.obj "SaleGoods" []) "__sr_super_Discounted_price" [.int n] c (inBody "SaleGoods" n st) =
      (.ok (.int (n * 100 - 50)), inBody "SaleGoods" n st) := discounted_body n k c _ h h'
  simp only [PricedGoods.Code.Taxed.«price», RubyM.bind_run, var_run, bindO_ok,
    show selfVal c (inBody "SaleGoods" n st) = (.ok (.obj "SaleGoods" []), inBody "SaleGoods" n st) from rfl,
    show Env.lookup (inBody "SaleGoods" n st).env "n" = .int n from rfl, hs]
  simp [rubym, evalBinOp_mul ht, evalBinOp_div (by decide) hd]

/-- **順番で値段が変わる**: 割引の後に税をかけた値段は、税の後に割り引いた値段 `n * 100 * 110 / 100 - 50` より、いつも 5 安い。 -/
theorem sale_price_order (n : Int) : ((n * 100 - 50) * 110).fdiv 100 = (n * 100 * 110).fdiv 100 - 50 - 5 := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  omega

end SpinelSem.Specs.PricedGoods
