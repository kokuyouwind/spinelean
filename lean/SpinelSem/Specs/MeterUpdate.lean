import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MeterUpdate
import SpinelSem.HeapLemmas
import SpinelSem.HashMoreLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/meter_update.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MeterUpdate.Code.<メソッド名>`）と、
それが評価器と一致すること（`MeterUpdate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MeterUpdate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MeterUpdate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/meter_update.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MeterUpdate.program =
      { stdout := "15\n8\n{step: 9, name: 2}\n{step: 9, name: 2}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 同じ `target.update(step: n)` を、自作のクラスにも Hash にも送る

キーワード引数を受け取らないメソッドに渡した `step: n` は、読む前の書き換え（`harness/source_rewrite_builtin_keywords.rb`、
docs/decisions/2026-12-24-own-method-keywords.md）で、最後の引数の Hash `{step: n}` になる。どちらのクラスの値が来るかを決めなくても、
両方で CRuby と同じに動く。

- `advance_meter`: `Meter` なら、`@total` が n だけ増える
- `advance_hash`・`step_lookup`: Hash なら、`:step` だけが n になる
-/

/-- このファイルのメソッド表。 -/
abbrev ms : Methods := MeterUpdate.«Meter».toMethods ++ [MeterUpdate.«advance»]

/-- 渡すキーワード `step: n` は、新しい Hash `{step: n}` になる。 -/
theorem keyword_run (n : Int) (c : Ctx) (st : St) :
    hashLit [.nil, .sym "step", .int n] c st = (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0] }) := by
  simp [hashLit, hashLitO, hashPairs, hashLitKeysOk, allocO, hashInsert, hashKeyLike, hashKeyOk, isNaNKey]

/-- `Meter#update(change)` は、`@total` に `change[:step]` を足し、足した後の値を返す。 -/
theorem update_run (k r : Nat) (fs : List (String × Value)) (t n : Int) (c : Ctx) (st : St) (b : Nat)
    (hf : fieldsGet st.heap r = some fs) (ht : Env.lookup fs "@total" = .int t)
    (hb : hashGet st.heap b = some ([(.sym "step", .int n)], .nil, 0)) (hn : Fits c.mode (t + n)) :
    table ms (k + 1) (methodKey "Meter" "update") [.ref "Meter" r, .ref "Hash" b] c st =
      (.ok (.int (t + n)), st.setHeap r (.fields (Env.ivarUpd fs "@total" (.int (t + n))))) := by
  have hr : curRef [("self", .ref "Meter" r), ("change", .ref "Hash" b)] = some r := rfl
  refine table_call (m := { name := methodKey "Meter" "update", params := [selfKey, "change"], body := MeterUpdate.Meter.«update».body })
      (st2 := { env := [(selfKey, .ref "Meter" r), ("change", .ref "Hash" b)], out := st.out, heap := st.heap.set r (.fields (Env.ivarUpd fs "@total" (.int (t + n)))), frames := st.frames }) rfl rfl ?_
  rw [MeterUpdate.Code.Meter.«update_eq»]
  simp [MeterUpdate.Code.Meter.«update», rubym, ivar, ivarSet, ivarO, ivarSetO, hr, selfKey, hf, ht, dispatch_hash, hashSendO, hashSendCore, hb, symLit, Env.lookup_cons, evalBinOp_add hn, hashLookup, keyNorm, St.setHeap]

/-- **`advance(target, n)`、target が `Meter` のとき**: `@total` を n だけ増やし、増やした後の値を返す。ほかのインスタンス変数と
ほかのオブジェクト、出力、ローカル変数は変わらない（ヒープの末尾に、渡したキーワードの Hash が1つ増える）。 -/
theorem advance_meter (k r : Nat) (fs : List (String × Value)) (t n : Int) (c : Ctx) (st : St)
    (hf : fieldsGet st.heap r = some fs) (ht : Env.lookup fs "@total" = .int t) (hn : Fits c.mode (t + n)) :
    table ms (k + 2) "advance" [.ref "Meter" r, .int n] c st =
      (.ok (.int (t + n)), { st with heap := (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]).set r (.fields (Env.ivarUpd fs "@total" (.int (t + n)))) }) := by
  have hrl := fieldsGet_lt hf
  refine table_call (k := k + 1) (m := MeterUpdate.«advance»)
    (st2 := { env := [("target", .ref "Meter" r), ("n", .int n)], out := st.out, heap := (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]).set r (.fields (Env.ivarUpd fs "@total" (.int (t + n)))), frames := st.frames }) rfl rfl ?_
  rw [MeterUpdate.Code.«advance_eq»]
  simp only [MeterUpdate.Code.«advance», MeterUpdate.«advance», RubyM.bind_run, var_run, symLit_run, bindO_ok, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, String.reduceEq, ite_false, keyword_run]
  rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
  rw [update_run (hf := by simpa [fieldsGet_append hrl] using hf) (ht := ht) (hb := by simp [hashGet]) (hn := hn)]
  rfl

/-- Hash への `update` は組み込みのメソッド。 -/
theorem dispatch_hash_update (call : Callee) (a : Nat) (vs : List Value) [hk : PlainKeyArg vs] (c : Ctx) (st : St) :
    dispatch call (.ref "Hash" a) "update" vs c st = hashSendO a "update" vs st := by
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, hk.ok, -ownKeyArg]

/-- `advance` の後の Hash を引くと、`:step` は n、ほかのキーは元のまま。 -/
theorem step_lookup (es : List (Value × Value)) (n : Int) (j : Value) :
    hashLookup (hashInsert es (.sym "step") (.int n)) j = if keyNorm j = .sym "step" then some (.int n) else hashLookup es j := by
  rw [hashLookup_hashInsert]; rfl

/-- キーにできる値（数・文字列・Symbol など）は、中身や `hash` で比べるキーではない。 -/
theorem formKey_of_ok (h : Heap) {v : Value} (hv : hashKeyOk v = true) : formKey h v = false := by
  unfold hashKeyOk at hv
  split at hv <;> first | rfl | simp_all

theorem isNaNKey_of_ok {v : Value} (hv : hashKeyOk v = true) : isNaNKey v = false := by
  cases v <;> try rfl
  rename_i f
  simp only [hashKeyOk, floatKeyOk] at hv
  simp only [isNaNKey]
  split at hv <;> simp_all

/-- **`advance(target, n)`、target が Hash のとき**: `target` の `:step` を n にして（なければ末尾に足して）、`target` そのものを返す。
ほかのオブジェクト、出力、ローカル変数は変わらない。each の途中でなく、キーが数・文字列・Symbol など（NaN を除く）の Hash について。 -/
theorem advance_hash (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (es, d, 0)) (hr : ∀ p ∈ es, hashKeyOk p.1 = true) :
    table ms (k + 2) "advance" [.ref "Hash" a, .int n] c st =
      (.ok (.ref "Hash" a), { st with heap := (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]).set a (.hash (hashInsert es (.sym "step") (.int n)) d 0) }) := by
  have hn : hasNaNKey es = false := List.any_eq_false.2 fun p hp => by simp [isNaNKey_of_ok (hr p hp)]
  have hal : a < st.heap.length := by
    rcases Nat.lt_or_ge a st.heap.length with h | h
    · exact h
    · simp [hashGet, List.getElem?_eq_none h] at ha
  have ha2 : hashGet (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]) a = some (es, d, 0) := by
    simpa [hashGet, List.getElem?_append_left hal] using ha
  have hb : hashGet (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]) st.heap.length = some ([(.sym "step", .int n)], .nil, 0) := by simp [hashGet]
  refine table_call (k := k + 1) (m := MeterUpdate.«advance»)
    (st2 := { env := [("target", .ref "Hash" a), ("n", .int n)], out := st.out, heap := (st.heap ++ [HeapObj.hash [(Value.sym "step", .int n)] .nil 0]).set a (.hash (hashInsert es (.sym "step") (.int n)) d 0), frames := st.frames }) rfl rfl ?_
  rw [MeterUpdate.Code.«advance_eq»]
  have hs : ∀ h : Heap, ((es ++ [(Value.sym "step", Value.int n)]).any fun p => formKey h p.1) = false := by
    intro h
    simp only [List.any_append, Bool.or_eq_false_iff]
    exact ⟨List.any_eq_false.2 fun p hp => by simp [formKey_of_ok h (hr p hp)], rfl⟩
  have hl : hasNaNKey [(Value.sym "step", Value.int n)] = false := rfl
  simp only [MeterUpdate.Code.«advance», MeterUpdate.«advance», RubyM.bind_run, var_run, symLit_run, bindO_ok, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, String.reduceEq, ite_false, keyword_run]
  rw [dispatch_hash_update]
  simp [hashSendO, hashSendCore, hashSendMore, strDeref, hl, ha2, hb, hashArgs, dropSelfArgs, hashMergeR, hs, hashMergeAll, hn, St.setHeap]

end SpinelSem.Specs.MeterUpdate
