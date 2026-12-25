import SpinelSem.SpecSupport
import SpinelSem.BlockReturnLemmas
import SpinelSem.FromRuby.ShippingQuote
import SpinelSem.ProcLemmas

/-!
# tests/programs/shipping_quote.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShippingQuote.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShippingQuote.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShippingQuote.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShippingQuote

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shipping_quote.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShippingQuote.program =
      { stdout := "100\n400\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `super` に書いたブロックの中から、受け取った `&fee` を呼ぶメソッド

`GiftShipping#quote` は、受け取ったブロック `fee` をとらえた Proc を作り、`super` で `Shipping#quote` に渡す。
`fee` は `Shipping#quote` の引数の名前でもあるので、とらえる変数を取り違えると、Proc が自分自身を呼ぶ形になる。

- `base_quote`: `Shipping#quote(price, &fee)` は `fee.call(price)` の値を返す
- `gift_quote`: **`GiftShipping#quote(price, &fee)` は、`fee.call(price)` の値に 300 を足して返す**。`fee` は、`price` を渡すと値を1つ返し、
  状態を変えないどんなブロックでもよい
- `total_gift`: `total(GiftShipping.new, price)` は `price / 10 + 300`（`/` は Ruby の切り捨ての割り算）

docs/decisions/2026-12-25-block-arguments.md
-/

/-- shipping_quote.rb のメソッド表。 -/
abbrev methods : Methods :=
  ShippingQuote.«total» :: (ShippingQuote.«GiftShipping».methodsIn [] ++ ShippingQuote.«Shipping».methodsIn [])

theorem call_find : methods.find? procCallName = none := rfl
theorem call_bt : blockTarget? methods procCallName = none := rfl
theorem call_pt : procArgTarget? methods procCallName = none := rfl

/-- 値 `fee` に `x` を渡すと `y` を返し、状態を変えない。`H` で始まるヒープなら、いつでもそうなる。 -/
def Quotes (k : Nat) (c : Ctx) (H : Heap) (fee : Value) (x y : Int) : Prop :=
  ∀ s : St, H <+: s.heap → table methods k procCallName [fee, .int x] c s = (.ok (.int y), s)

/-- **`Shipping#quote(price, &fee)`** は、`fee.call(price)` の値を返し、状態を変えない。 -/
theorem base_quote (k : Nat) (c : Ctx) (st : St) (self : Value) (p : Nat) (x y : Int)
    (hfee : Quotes k c st.heap (.ref "Proc" p) x y) :
    table methods (k + 1) (procArgName "Shipping#quote") [.ref "Proc" p, self, .int x] c st = (.ok (.int y), st) := by
  have hb : denote (table methods k) ShippingQuote.Shipping.«quote».body c
      { st with env := ("fee", .ref "Proc" p) :: [selfKey, "price"].zip [self, .int x] } =
      (.ok (.int y), { st with env := ("fee", .ref "Proc" p) :: [selfKey, "price"].zip [self, .int x] }) := by
    rw [ShippingQuote.Code.Shipping.«quote_eq»]
    simp only [ShippingQuote.Code.Shipping.«quote», RubyM.bind_run, var_run, bindO_ok,
      show Env.lookup (("fee", Value.ref "Proc" p) :: [selfKey, "price"].zip [self, .int x]) "fee" = .ref "Proc" p from rfl,
      show Env.lookup (("fee", Value.ref "Proc" p) :: [selfKey, "price"].zip [self, .int x]) "price" = .int x from rfl, dispatch_proc]
    exact hfee _ (List.prefix_refl _)
  rw [table_procArg_call (g := "Shipping#quote") rfl rfl rfl rfl rfl rfl rfl hb]

/-- `super` に書いたブロックの本体 `fee.call(x) + 300`（`fee` はとらえた変数）。 -/
def feeBody : Expr := .binop .add (.send (.cvar "fee") "call" [(.var "x")]) (.int 300)

/-- `GiftShipping#quote` がヒープに足すもの（番地 `h` から）: `fee` のセルと、`super` に書いたブロックの Proc（`self` も覚える）。 -/
def giftHeap (h : Nat) (self fee : Value) : Heap :=
  [.cell fee, .proc false ["x"] feeBody [(selfKey, self), ("fee", .ref "%cell" h)]]

/-- **`GiftShipping#quote(price, &fee)`** は、`fee.call(price)` の値に 300 を足して返す。ヒープの末尾に、`fee` のセルと、
`super` に書いたブロックの Proc を置き、出力とローカル変数は変えない。 -/
theorem gift_quote (k : Nat) (c : Ctx) (st : St) (self : Value) (p : Nat) (x y : Int)
    (hfee : Quotes k c st.heap (.ref "Proc" p) x y) (hfit : Fits c.mode (y + 300)) :
    table methods (k + 3) (procArgName "GiftShipping#quote") [.ref "Proc" p, self, .int x] c st =
      (.ok (.int (y + 300)), { st with heap := st.heap ++ giftHeap st.heap.length self (.ref "Proc" p) }) := by
  have hc : Fits c.mode 300 := fits_of_le (by decide) (by decide)
  let fee : Value := .ref "Proc" p
  let h := st.heap.length
  let H : Heap := st.heap ++ giftHeap h self fee
  have hcell : H[h]? = some (.cell fee) := by simp [H, h, giftHeap]
  have hproc : H[h + 1]? = some (.proc false ["x"] feeBody [(selfKey, self), ("fee", .ref "%cell" h)]) := by simp [H, h, giftHeap]
  -- `super` に書いたブロックの呼び出し
  have hq : Quotes (k + 1) c H (.ref "Proc" (h + 1)) x (y + 300) := by
    intro s hs
    have hget : ∀ (i : Nat) (o : HeapObj), H[i]? = some o → s.heap[i]? = some o := by
      intro i o ho
      obtain ⟨t, ht⟩ := hs
      rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1, ho]
    have hst : st.heap <+: s.heap := (List.prefix_append _ _).trans hs
    have hb : denote (table methods k) feeBody c
        { s with env := bindParams [(selfKey, self), ("fee", .ref "%cell" h)] ["x"] (yieldArgs ["x"] [.int x] s.heap) } =
        (.ok (.int (y + 300)), { s with env := [("x", .int x), (selfKey, self), ("fee", .ref "%cell" h)] }) := by
      have hcr : cellRead s.heap (.ref "%cell" h) = fee := cellRead_cell (hget _ _ hcell)
      have hcall := hfee { s with env := [("x", .int x), (selfKey, self), ("fee", .ref "%cell" h)] } hst
      simp only [selfKey] at hcall
      simp [feeBody, denote, denoteArgs, rubym, cvar_run, bindParams, yieldArgs, Env.set, Env.lookup_cons, hcr, fee, selfKey, dispatch_proc, hcall,
        lit_run hc, evalBinOp_add hfit]
    rw [table_proc_call call_find call_bt call_pt (hget _ _ hproc) hb]
  let env0 : Env := ("fee", fee) :: [selfKey, "price"].zip [self, .int x]
  have hb : denote (table methods (k + 2)) ShippingQuote.GiftShipping.«quote».body c { st with env := env0 } =
      (.ok (.int (y + 300)), { st with env := env0.set "fee" (.ref "%cell" h), heap := H }) := by
    rw [ShippingQuote.Code.GiftShipping.«quote_eq»]
    simp only [ShippingQuote.Code.GiftShipping.«quote», RubyM.bind_run, var_run, bindO_ok, show selfVal c { st with env := env0 } = (.ok self, { st with env := env0 }) from rfl]
    have hmk : procM false ["x"] ["fee"] feeBody c { st with env := env0 } =
        (.ok (.ref "Proc" (h + 1)), { st with env := env0.set "fee" (.ref "%cell" h), heap := H }) := by
      simp [procM, procLitO, ensureCells, ensureCell, procEnv, allocO, Env.lookup, Env.set, List.lookup, selfKey, ctorKey, env0, fee, H, h,
        giftHeap]
    have hbase := base_quote (k + 1) c { st with env := env0.set "fee" (.ref "%cell" h), heap := H } self (h + 1) x (y + 300) hq
    rw [show (procM false ["x"] ["fee"] (.binop .add (.send (.cvar "fee") "call" [(.var "x")]) (.int 300))) =
      procM false ["x"] ["fee"] feeBody from rfl, hmk, bindO_ok, callProcM_run,
      show env0.lookup "price" = .int x from rfl]
    rw [hbase, homeO_ok]
  rw [table_procArg_call (g := "GiftShipping#quote") rfl rfl rfl rfl rfl rfl rfl hb]

/-- `total` のブロックの本体 `x / 10`。 -/
def tenthBody : Expr := .binop .div (.var "x") (.int 10)

/-- `x / 10` のブロックは、`x` の10分の1（切り捨て）を返す。 -/
theorem tenth_quotes (k : Nat) (c : Ctx) (H : Heap) (p : Nat) (x : Int) (hp : H[p]? = some (.proc false ["x"] tenthBody []))
    (hx : Fits c.mode x) : Quotes (k + 1) c H (.ref "Proc" p) x (x.fdiv 10) := by
  intro s hs
  have hc : Fits c.mode 10 := fits_of_le (by decide) (by decide)
  have hd : Fits c.mode (x.fdiv 10) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    rcases hx with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · right; simp only [int64Min, int64Max] at h1 h2 ⊢; omega
  have hps : s.heap[p]? = some (.proc false ["x"] tenthBody []) := by
    obtain ⟨t, ht⟩ := hs
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1, hp]
  have hb : denote (table methods k) tenthBody c { s with env := bindParams [] ["x"] (yieldArgs ["x"] [.int x] s.heap) } =
      (.ok (.int (x.fdiv 10)), { s with env := [("x", .int x)] }) := by
    simp [tenthBody, denote, rubym, bindParams, yieldArgs, Env.set, Env.lookup_cons, lit_run hc, evalBinOp_div (a := x) (b := 10) (by decide) hd]
  rw [table_proc_call call_find call_bt call_pt hps hb]

/-- **`total(GiftShipping.new, price)`** は `price / 10 + 300`。出力とローカル変数は変えない。 -/
theorem total_gift (k : Nat) (c : Ctx) (st : St) (x : Int) (hx : Fits c.mode x) (hfit : Fits c.mode (x.fdiv 10 + 300)) :
    ∃ H, table methods (k + 5) "total" [.obj "GiftShipping" [], .int x] c st =
      (.ok (.int (x.fdiv 10 + 300)), { st with heap := st.heap ++ H }) := by
  let H1 : Heap := st.heap ++ [.proc false ["x"] tenthBody []]
  let self : Value := .obj "GiftShipping" []
  let env0 : Env := [("shipping", self), ("price", .int x)]
  let G : Heap := giftHeap H1.length self (.ref "Proc" st.heap.length)
  have hq : table methods (k + 4) (procArgName "GiftShipping#quote") [.ref "Proc" st.heap.length, self, .int x] c
      { st with env := env0, heap := H1 } = (.ok (.int (x.fdiv 10 + 300)), { st with env := env0, heap := H1 ++ G }) :=
    gift_quote (k + 1) c { st with env := env0, heap := H1 } self st.heap.length x (x.fdiv 10)
      (tenth_quotes k c H1 st.heap.length x (by simp [H1]) hx) hfit
  refine ⟨[.proc false ["x"] tenthBody []] ++ G, ?_⟩
  have hb : denote (table methods (k + 4)) ShippingQuote.«total».body c { st with env := ShippingQuote.«total».params.zip [self, .int x] } =
      (.ok (.int (x.fdiv 10 + 300)), { st with env := env0, heap := H1 ++ G }) := by
    rw [ShippingQuote.Code.«total_eq»]
    have hmk : procM false ["x"] [] tenthBody c { st with env := env0 } =
        (.ok (.ref "Proc" st.heap.length), { st with env := env0, heap := H1 }) := by
      simp [procM, procLitO, ensureCells, procEnv, allocO, List.lookup, selfKey, ctorKey, homeKey, H1, env0]
    simp only [ShippingQuote.Code.«total», RubyM.bind_run, var_run, bindO_ok]
    rw [show (procM false ["x"] [] (.binop .div (.var "x") (.int 10))) = procM false ["x"] [] tenthBody from rfl,
      show ({ st with env := ShippingQuote.«total».params.zip [self, .int x] } : St) = { st with env := env0 } from rfl, hmk, bindO_ok]
    show homeO true _ _ (table methods (k + 4) (procArgName "GiftShipping#quote") [.ref "Proc" st.heap.length, self, .int x] c
      { st with env := env0, heap := H1 }) = _
    rw [hq, homeO_ok]
  rw [table_call rfl rfl hb]
  simp [H1]

end SpinelSem.Specs.ShippingQuote
