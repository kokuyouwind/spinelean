import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SalePrice
import SpinelSem.ClassValueLemmas
import SpinelSem.ErrinfoLemmas

/-!
# tests/programs/sale_price.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SalePrice.Code.<メソッド名>`）と、
それが評価器と一致すること（`SalePrice.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SalePrice.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SalePrice

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/sale_price.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SalePrice.program =
      { stdout := "300\n300\n150\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 効いている `def price` の番号が `i`。条件の中の def は、番号をグローバル変数（番地 `a` の、要素1つの配列）に書く文として読む。 -/
structure Active (h : Heap) (a : Nat) (i : Int) : Prop where
  cell : constGet h "$__sr_1" = some (.ref "Array" a)
  number : arrGet h a = some [.int i]

/-- 番号を書き換えると、その番号の def が効く。 -/
theorem Active.set {h : Heap} {a : Nat} {i : Int} (hn : Active h a i) (j : Int) : Active (h.set a (.arr [.int j])) a j where
  cell := (constGet_set_arr hn.number _).trans hn.cell
  number := by
    refine arrGet_set_self (Nat.lt_of_not_le fun hl => ?_) _
    have := hn.number
    simp [arrGet, List.getElem?_eq_none hl] at this

/-- 効いている def での1個の値段。 -/
def unit (i : Int) : Int := if i = 1 then 100 else 50

/-- 番号が 1 かを `equal?` で調べる。 -/
theorem equal_run (call : Callee) (i : Int) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%same", .int i, .int 1] c st = (.ok (.bool (i == 1)), st) :=
  dispatchO_same _ _ _ (by by_cases h : i = 1 <;> simp [sameObj?, h])

/-- 関数の表に `price` と `start_sale` がある。 -/
structure Defs (ms : Methods) : Prop where
  price : ms.find? "price" = some SalePrice.«price»
  start_sale : ms.find? "start_sale" = some SalePrice.«start_sale»

/-- **price の仕様**: `price(n)` は、最初の def が効いていれば n * 100、セールの def が効いていれば n * 50 を返し、何も変えない。
前提: Spinel モードでは、値段が int64 に収まること。 -/
theorem price_call {ms : Methods} (hd : Defs ms) (k a : Nat) (i n : Int) (c : Ctx) (st : St) (hn : Active st.heap a i)
    (hm : Fits c.mode (n * unit i)) :
    table ms (k + 1) "price" [.int n] c st = (.ok (.int (n * unit i)), st) := by
  let S : St := { st with env := [("n", .int n)] }
  rw [table_call (st2 := S) hd.price rfl ?_ rfl]
  rw [SalePrice.Code.«price_eq»]
  have hc := hn.cell; have hi := hn.number
  have h0 : arrIndex [Value.int i] 0 = .int i := by simp [arrIndex, normIndex]
  have hz : SalePrice.«price».params.zip [Value.int n] = [("n", .int n)] := rfl
  by_cases h : i = 1
  · subst h
    have hs := evalBinOp_mul hm
    simp [unit] at hs ⊢
    simp [SalePrice.Code.«price», S, rubym, constM, constO, hc, hi, h0, hz, equal_run, Env.lookup_cons, dispatch_array, arraySendO, hs]
  · have hs := evalBinOp_mul hm
    simp [unit, h] at hs ⊢
    simp [SalePrice.Code.«price», S, rubym, constM, constO, hc, hi, h0, hz, equal_run, Env.lookup_cons, dispatch_array, arraySendO, hs, h]

/-- **start_sale の仕様（始めるとき）**: `start_sale(true)` は条件の中の def を動かす。`:price` を返し、セールの def が効くようになる。
変わるのは def の番号だけ。 -/
theorem start_sale_open {ms : Methods} (hd : Defs ms) (k a : Nat) (i : Int) (c : Ctx) (st : St) (hn : Active st.heap a i) :
    table ms (k + 1) "start_sale" [.bool true] c st = (.ok (.sym "price"), st.setHeap a (.arr [.int 2])) := by
  let S : St := { st with env := [("open", .bool true)] }
  rw [table_call (st2 := S.setHeap a (.arr [.int 2])) hd.start_sale rfl ?_]
  · rfl
  rw [SalePrice.Code.«start_sale_eq»]
  have hc := hn.cell; have hi := hn.number
  have hz : SalePrice.«start_sale».params.zip [Value.bool true] = [("open", .bool true)] := rfl
  simp [SalePrice.Code.«start_sale», S, hz, rubym, constM, constO, hc, hi, Env.lookup_cons, dispatch_array, arraySendO, arrSet, normIndex, symLit, St.setHeap]

/-- **start_sale の仕様（始めないとき）**: `start_sale(false)` は nil を返し、何も変えない。 -/
theorem start_sale_closed {ms : Methods} (hd : Defs ms) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "start_sale" [.bool false] c st = (.ok .nil, st) := by
  let S : St := { st with env := [("open", .bool false)] }
  rw [table_call (st2 := S) hd.start_sale rfl ?_ rfl]
  rw [SalePrice.Code.«start_sale_eq»]
  have hz : SalePrice.«start_sale».params.zip [Value.bool false] = [("open", .bool false)] := rfl
  simp [SalePrice.Code.«start_sale», S, hz, rubym, Env.lookup_cons]

/-- **セールの後は半額**: 最初の値段が `price(n)` = n * 100 のとき、`start_sale(true)` の後の `price(n)` は、その半分。 -/
theorem half_price {ms : Methods} (hd : Defs ms) (k a : Nat) (n : Int) (c : Ctx) (st : St) (hn : Active st.heap a 1)
    (h1 : Fits c.mode (n * 100)) (h2 : Fits c.mode (n * 50)) :
    ∃ v before after st', table ms (k + 1) "price" [.int n] c st = (.ok (.int before), st) ∧
      table ms (k + 1) "start_sale" [.bool true] c st = (.ok v, st') ∧
      table ms (k + 1) "price" [.int n] c st' = (.ok (.int after), st') ∧ before = 2 * after := by
  refine ⟨_, _, _, _, price_call hd k a 1 n c st hn (by simpa [unit] using h1), start_sale_open hd k a 1 c st hn,
    price_call hd k a 2 n c _ (hn.set 2) (by simpa [unit] using h2), ?_⟩
  simp [unit]
  omega


end SpinelSem.Specs.SalePrice
