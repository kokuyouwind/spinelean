import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HookDiscount
import SpinelSem.KernelRfl

/-!
# tests/programs/hook_discount.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HookDiscount.Code.<メソッド名>`）と、
それが評価器と一致すること（`HookDiscount.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HookDiscount.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HookDiscount

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hook_discount.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HookDiscount.program =
      { stdout := "\"Item: 30 off\"\n70\n0\n15\n10\n[11, 20]\n40\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### included の本体と、文字列の class_eval が作るメソッド

`included` の本体の文は、読む前の書き換え（`harness/source_rewrite_hook_bodies.rb`、docs/decisions/2026-12-25-packed-procs.md）で、
`include Discountable` と書いた `Item` の本体に置かれる。`class_eval "def times#{count} = …"` は、くり返しの分だけの def になる。

- `discounted_call`: フックが足した `discounted` は、値段から 30 を引いた数を返す。30 以下なら 0
- `discounted_price_call`: 作ったばかりの `Item` でも同じ
- `pack_price_call`: 文字列から作った `times3` は、値段の 3 倍を返す
- `discounted_range`: 割引の後の値段は 0 以上で、0 以上の値段なら元の値段を超えない

前提: Spinel モードでは、計算の値が int64 に収まる。`discounted` の仕様は、定数 `OFF` が 30 のヒープから呼ぶときのもの。
-/

/-- 値段が `n` の品物。 -/
abbrev item (n : Int) : Value := .obj "Item" [("@price", .int n)]

/-- すべての定義の後のメソッド表。 -/
abbrev methods : Methods :=
  HookDiscount.«pack_price» :: HookDiscount.«discounted_price» :: HookDiscount.«Item%3».methodsIn []

/-- 30 引いた値段。0 より小さくはしない。 -/
def discount (n : Int) : Int := if n > 30 then n - 30 else 0

/-- `item.price` は、値段を返す。 -/
theorem price_call (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Item" "price") [item n] c st = (.ok (.int n), st) :=
  table_call_pure { st with env := [(selfKey, item n)] } (m := ClassMember.toMethod "Item" (.reader "price")) (by kernel_rfl) rfl rfl rfl

/-- **discounted の仕様**: フックが足したメソッドは、値段から 30 を引いた数（30 以下の値段なら 0）を返し、何も変えない。 -/
theorem discounted_call (n : Int) (k : Nat) (c : Ctx) (st : St) (ho : constGet st.heap "Discountable::OFF" = some (.int 30)) (hf : Fits c.mode (n - 30)) :
    table methods (k + 2) (methodKey "Item" "discounted") [item n] c st = (.ok (.int (discount n)), st) := by
  let S : St := { st with env := [(selfKey, item n)] }
  refine table_call_pure S (m := ClassMember.toMethod "Item" (.defn HookDiscount.Item.«discounted»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) HookDiscount.Item.«discounted».body c S = _
  rw [HookDiscount.Code.Item.«discounted_eq»]
  have hp := price_call n k c S
  have hc : constGet S.heap "Discountable::OFF" = some (.int 30) := ho
  by_cases h : 30 < n
  · simp [HookDiscount.Code.Item.«discounted», rubym, S, selfVal, evalSelf, dispatch_obj, constM, constO] at hp hc ⊢
    simp [hp, hc, rubym, dispatch_obj, evalBinOp_sub hf, evalBinOp_gt, liftE, discount, h]
  · simp [HookDiscount.Code.Item.«discounted», rubym, S, selfVal, evalSelf, dispatch_obj, constM, constO] at hp hc ⊢
    simp [hp, hc, rubym, evalBinOp_gt, liftE, discount, h]

/-- `Item.new(n)` -/
theorem new_item (n : Int) (k : Nat) (c : Ctx) (st : St) : newObj (table methods (k + 1)) "Item" [.int n] c st = (.ok (item n), st) := by
  refine newObj_of_body' (ms := methods) (cls := "Item") (m := HookDiscount.Item.«initialize») (by kernel_rfl) rfl rfl ?_
  rw [HookDiscount.Code.Item.«initialize_eq»]
  simp [HookDiscount.Code.Item.«initialize», HookDiscount.Item.«initialize», rubym, ctorKey, ivarSet, ivarSetO, curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **discounted_price の仕様**: 作ったばかりの品物でも、30 引いた値段になる。 -/
theorem discounted_price_call (n : Int) (k : Nat) (c : Ctx) (st : St) (ho : constGet st.heap "Discountable::OFF" = some (.int 30)) (hf : Fits c.mode (n - 30)) :
    table methods (k + 3) "discounted_price" [.int n] c st = (.ok (.int (discount n)), st) := by
  let S : St := { st with env := [("price", .int n)] }
  refine table_call_pure S (m := HookDiscount.«discounted_price») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 2)) HookDiscount.«discounted_price».body c S = _
  rw [HookDiscount.Code.«discounted_price_eq»]
  have hd := discounted_call n k c S ho hf
  simp [HookDiscount.Code.«discounted_price», rubym, S, new_item, dispatch_obj, Env.lookup_cons] at hd ⊢
  exact hd

/-- **pack_price の仕様**: 文字列の `class_eval` が作った `times3` は、値段の 3 倍を返す。 -/
theorem pack_price_call (n : Int) (k : Nat) (c : Ctx) (st : St) (hf : Fits c.mode (n * 3)) :
    table methods (k + 3) "pack_price" [item n] c st = (.ok (.int (n * 3)), st) := by
  let S : St := { st with env := [("item", item n)] }
  let T : St := { st with env := [(selfKey, item n)] }
  have ht : table methods (k + 2) (methodKey "Item" "times3") [item n] c S = (.ok (.int (n * 3)), S) := by
    refine table_call_pure T (m := ClassMember.toMethod "Item" (.defn HookDiscount.Item.«times3»)) (by kernel_rfl) rfl ?_ rfl
    show denote (table methods (k + 1)) HookDiscount.Item.«times3».body c T = _
    rw [HookDiscount.Code.Item.«times3_eq»]
    have hp := price_call n k c T
    simp [HookDiscount.Code.Item.«times3», rubym, T, selfVal, evalSelf, dispatch_obj] at hp ⊢
    simp [hp, rubym, evalBinOp_mul hf]
  refine table_call_pure S (m := HookDiscount.«pack_price») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 2)) HookDiscount.«pack_price».body c S = _
  rw [HookDiscount.Code.«pack_price_eq»]
  simp [HookDiscount.Code.«pack_price», rubym, S, dispatch_obj, Env.lookup_cons] at ht ⊢
  exact ht

/-- **割引の後の値段の範囲**: 0 以上で、0 以上の値段なら元の値段を超えない。 -/
theorem discounted_range (n : Int) : 0 ≤ discount n ∧ (0 ≤ n → discount n ≤ n) := by
  unfold discount; split <;> omega

end SpinelSem.Specs.HookDiscount
