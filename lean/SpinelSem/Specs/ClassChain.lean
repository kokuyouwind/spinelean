import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ClassChain
import SpinelSem.ClassValueLemmas

/-!
# tests/programs/class_chain.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ClassChain.Code.<メソッド名>`）と、
それが評価器と一致すること（`ClassChain.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ClassChain.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ClassChain

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/class_chain.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ClassChain.program =
      { stdout := "true\n10\nfalse\nInteger\nString\nNilClass\nArray\nCounter\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **add の仕様**: 番地 `r` の Counter の `@n` を `k` 増やして、自分自身を返す（Spinel モードでは和が int64 に収まること）。 -/
theorem add_call (ms : Methods) (hf : ms.find? (methodKey "Counter" "add") = some
      { name := methodKey "Counter" "add", params := [selfKey, "k"], body := ClassChain.Counter.«add».body })
    (r i : Nat) (fs : List (String × Value)) (n k : Int) (c : Ctx) (st : St) (hr : fieldsGet st.heap r = some fs)
    (hn : Env.lookup fs "@n" = .int n) (hm : Fits c.mode (n + k)) :
    table ms (i + 1) (methodKey "Counter" "add") [.ref "Counter" r, .int k] c st =
      (.ok (.ref "Counter" r), st.setHeap r (.fields (Env.put fs "@n" (.int (n + k))))) := by
  let S : St := { st with env := [(selfKey, .ref "Counter" r), ("k", .int k)] }
  rw [table_call (st2 := S.setHeap r (.fields (Env.put fs "@n" (.int (n + k))))) hf rfl ?_]
  · rfl
  rw [ClassChain.Code.Counter.«add_eq»]
  have hc : curRef [("self", .ref "Counter" r), ("k", .int k)] = some r := rfl
  simp [ClassChain.Code.Counter.«add», rubym, ivar, ivarSet, ivarO, ivarSetO, hc, Env.lookup_cons, selfKey, hr, hn, selfVal,
    evalSelf, liftE, St.setHeap, S, evalBinOp_add hm]

/-- **chained? の仕様**: `c.add(k).equal?(c)` は、`c` の `@n` を `k` 増やして、必ず真。`add` が自分のコピーではなく
自分自身を返すことを、Ruby のプログラムの側から言ったもの。 -/
theorem chained_call (ms : Methods) (hf : ms.find? "chained?" = some ClassChain.«chained?»)
    (ha : ms.find? (methodKey "Counter" "add") = some
      { name := methodKey "Counter" "add", params := [selfKey, "k"], body := ClassChain.Counter.«add».body })
    (r i : Nat) (fs : List (String × Value)) (n k : Int) (c : Ctx) (st : St) (hr : fieldsGet st.heap r = some fs)
    (hn : Env.lookup fs "@n" = .int n) (hm : Fits c.mode (n + k)) :
    table ms (i + 2) "chained?" [.ref "Counter" r, .int k] c st =
      (.ok (.bool true), st.setHeap r (.fields (Env.put fs "@n" (.int (n + k))))) := by
  let S : St := { st with env := [("c", .ref "Counter" r), ("k", .int k)] }
  rw [table_call (st2 := S.setHeap r (.fields (Env.put fs "@n" (.int (n + k))))) hf rfl ?_]
  · rfl
  rw [ClassChain.Code.«chained?_eq»]
  have h := add_call ms ha r i fs n k c S hr hn hm
  have hd : dispatch (table ms (i + 1)) (.ref "Counter" r) "add" [.int k] c S = _ :=
    (dispatch_ref _ r (by simp) (by simp) (by simp) _).trans h
  have hs (s : St) : dispatch (table ms (i + 1)) .nil "%conv" [.str "%same", .ref "Counter" r, .ref "Counter" r] c s =
      (.ok (.bool true), s) := dispatchO_same_ref _ _ s "Counter" r
  have hp : ClassChain.«chained?».params = ["c", "k"] := rfl
  simp only [ClassChain.Code.«chained?», hp, RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [rubym, S, Env.lookup_cons, St.setHeap] at hd ⊢
  simp [hd, hs, bindO_ok, Env.lookup_cons]

end SpinelSem.Specs.ClassChain
