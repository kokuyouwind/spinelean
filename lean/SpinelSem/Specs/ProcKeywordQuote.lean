import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ProcKeywordQuote
import SpinelSem.ProcLemmas
import SpinelSem.HashLemmas

/-!
# tests/programs/proc_keyword_quote.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ProcKeywordQuote.Code.<メソッド名>`）と、
それが評価器と一致すること（`ProcKeywordQuote.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ProcKeywordQuote.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ProcKeywordQuote

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/proc_keyword_quote.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ProcKeywordQuote.program =
      { stdout := "350\n1701\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### キーワード引数を持つ lambda

`cut = ->(base, rate: 10) { … }` は、読む前の書き換え（`harness/source_rewrite_procs.rb`、docs/decisions/2026-12-24-proc-keywords.md）で、
キーワードを1つの Hash で受け取る lambda になる。`cut.call(price)` は空の Hash を、`cut.call(price, rate: percent)` は組が1つの Hash を渡す。

- `cut_call`: Hash に `rate` があればその率、なければ 10% の割引の額を返し、状態を変えない
- `quote_run`: `quote(price, percent)` は、値段から10%の額と percent% の額（どちらも切り捨て）を引いた値を返す
-/

/-- 書き換えた後の lambda の本体。 -/
def cutBody : Expr :=
  .seq (.assign "rate" (.ite (.send (.var "__sr_1") "key?" [.sym "rate"]) (.send (.var "__sr_1") "[]" [.sym "rate"]) (.int 10)))
    (.binop .div (.binop .mul (.var "base") (.var "rate")) (.int 100))

/-- `rate:` に渡したもの（渡さなければ `none`）を入れた Hash の組。 -/
def rateEntries : Option Int → List (Value × Value)
  | none => []
  | some r => [(.sym "rate", .int r)]

/-- 割引の額。`rate:` を渡さなければ 10%。100 で割った端数は切り捨てる（負の数でも小さいほうへ）。 -/
def cutSpec (base : Int) (rate : Option Int) : Int := (base * rate.getD 10).fdiv 100

abbrev quoteMs : Methods := [ProcKeywordQuote.«quote»]

/-- **`cut.call(base)` と `cut.call(base, rate: r)`**: 番地 `p` が lambda、番地 `a` がキーワードの Hash なら、割引の額を返し、状態を変えない。
途中の値が Integer の範囲に収まること。 -/
theorem cut_call (k : Nat) (c : Ctx) (st : St) {p a : Nat} {env : Env} (base : Int) (rate : Option Int)
    (hp : st.heap[p]? = some (.proc true ["base", "__sr_1"] cutBody env)) (ha : hashGet st.heap a = some (rateEntries rate, .nil, 0))
    (hmul : Fits c.mode (base * rate.getD 10)) (hdiv : Fits c.mode (cutSpec base rate)) :
    table quoteMs (k + 1) procCallName [.ref "Proc" p, .int base, .ref "Hash" a] c st = (.ok (.int (cutSpec base rate)), st) := by
  have h10 : Fits c.mode 10 := fits_of_le (by decide) (by decide)
  have h100 : Fits c.mode 100 := fits_of_le (by decide) (by decide)
  have hkey : ∀ s : St, s.heap = st.heap → dispatch (table quoteMs k) (.ref "Hash" a) "key?" [.sym "rate"] c s = (.ok (.bool rate.isSome), s) := by
    intro s hs
    rw [dispatch_hash, hash_key (hs ▸ ha) (by simp)]
    cases rate <;> simp [rateEntries, List.lookup]
  have hget : ∀ s : St, s.heap = st.heap → dispatch (table quoteMs k) (.ref "Hash" a) "[]" [.sym "rate"] c s = (.ok (rate.elim .nil .int), s) := by
    intro s hs
    rw [dispatch_hash, hash_get (hs ▸ ha) (by simp)]
    cases rate <;> simp [rateEntries, List.lookup]
  have hb : denote (table quoteMs k) cutBody c { st with env := bindParams env ["base", "__sr_1"] [.int base, .ref "Hash" a] } =
      (.ok (.int (cutSpec base rate)),
        { st with env := (bindParams env ["base", "__sr_1"] [.int base, .ref "Hash" a]).set "rate" (.int (rate.getD 10)) }) := by
    have hdiv' : Fits c.mode ((base * rate.getD 10).fdiv 100) := hdiv
    cases rate <;> simp only [Option.getD_none, Option.getD_some, Option.isSome, Option.elim] at hmul hdiv' hkey hget ⊢ <;>
      simp [cutBody, denote, denoteArgs, symLit, binop_int, strDeref_int, rubym, bindParams, Env.lookup_set_self, Env.lookup_set_of_ne, hkey, hget, h10, h100, evalBinOp_mul hmul, evalBinOp_div _ hdiv', cutSpec]
  rw [table_lambda_call rfl rfl rfl hp rfl hb]

/-- **`quote(price, percent)` は、値段から10%の額と percent% の額を引いた値を返す**。`price` と `percent` は任意で、途中の値が
Integer の範囲に収まること（CRuby モードではいつも成り立つ）。ヒープの末尾に lambda と Hash を足すほかは、状態を変えない。 -/
theorem quote_run (k : Nat) (c : Ctx) (st : St) (price percent : Int)
    (h1 : Fits c.mode (price * 10)) (h2 : Fits c.mode (cutSpec price none)) (h3 : Fits c.mode (price - cutSpec price none))
    (h4 : Fits c.mode (price * percent)) (h5 : Fits c.mode (cutSpec price (some percent)))
    (h6 : Fits c.mode (price - cutSpec price none - cutSpec price (some percent))) :
    ∃ h, table quoteMs (k + 2) "quote" [.int price, .int percent] c st =
      (.ok (.int (price - cutSpec price none - cutSpec price (some percent))), { st with heap := st.heap ++ h }) := by
  let L := st.heap.length
  let H1 : Heap := st.heap ++ [.proc true ["base", "__sr_1"] cutBody []]
  let H2 : Heap := H1 ++ [.hash (rateEntries none) .nil 0]
  let H3 : Heap := H2 ++ [.hash (rateEntries (some percent)) .nil 0]
  let E : Env := [("cut", .ref "Proc" L), ("price", .int price), ("percent", .int percent)]
  have c1 := cut_call k c { st with env := E, heap := H2 } (p := L) (a := L + 1) (env := []) price none (by simp [H2, H1, L]) (by simp [hashGet, H2, H1, L]) h1 h2
  have c2 := cut_call k c { st with env := E, heap := H3 } (p := L) (a := L + 2) (env := []) price (some percent) (by simp [H3, H2, H1, L]) (by simp [hashGet, H3, H2, H1, L]) h4 h5
  refine ⟨[.proc true ["base", "__sr_1"] cutBody [], .hash (rateEntries none) .nil 0, .hash (rateEntries (some percent)) .nil 0], ?_⟩
  have hb : denote (table quoteMs (k + 1)) ProcKeywordQuote.«quote».body c { st with env := ["price", "percent"].zip [.int price, .int percent] } =
      (.ok (.int (price - cutSpec price none - cutSpec price (some percent))), { st with env := E, heap := H3 }) := by
    rw [ProcKeywordQuote.Code.«quote_eq»]
    simp [H1, H2, H3, E, L, rateEntries, cutBody] at c1 c2 ⊢
    simp [ProcKeywordQuote.Code.«quote», rubym, procM, procLitO, ensureCells, procEnv, selfKey, ctorKey, allocO, hashLit, hashLitO, hashLitKeysOk, hashPairs, hashInsert, hashKeyLike, hashKeyOk, isNaNKey, symLit, binop_int,
      Env.set, List.lookup, Env.lookup_cons, dispatch_proc, c1, c2, evalBinOp_sub h3, evalBinOp_sub h6]
  rw [table_call rfl rfl hb]
  simp [H3, H2, H1]

/-- 引数の1つの例: 500 円の 10% 引きと 20% 引きで 350 円。 -/
theorem quote_example : (500 : Int) - cutSpec 500 none - cutSpec 500 (some 20) = 350 := by decide

end SpinelSem.Specs.ProcKeywordQuote
