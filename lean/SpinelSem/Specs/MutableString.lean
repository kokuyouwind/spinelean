import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MutableString

/-!
# tests/programs/mutable_string.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MutableString.Code.<メソッド名>`）と、
それが評価器と一致すること（`MutableString.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MutableString.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MutableString

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/mutable_string.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MutableString.program =
      { stdout := "\"012x\"\n012x!\n5\n5\ntrue\ntrue\n012x!\n012x!?\nfalse\n<a>\n<ul><li>a</li><li>b</li></ul>\nabcde\n[\"nop\"]\n>-nop\nnew!\nnew?\ntrue\ntrue\n<new>\nnewnew\nnewnew\nfalse\ntrue\ntrue\n[\"012x!\", \"\", \"lit\"]\nu2v\n012x!,y,u2v\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **grow の仕様**: 番地 `a` の書き換えできる String（中身 `t`）に `"x"` を足し、同じ String を返す。ほかの状態は変えない。
同じ番地を指すほかの変数からも書き換えが見える（`MutableString.program` の `t = s; t << "!"`）。 -/
theorem grow_call (ms : Methods) (hf : ms.find? "grow" = some MutableString.«grow») (a : Nat) (t : String)
    (ht : strGet st.heap a = some t) (k : Nat) (c : Ctx) :
    table ms (k + 1) "grow" [.ref "String" a] c st =
      (.ok (.ref "String" a), st.setHeap a (.strBuf (t ++ "x"))) := by
  rw [table_call (st2 := { env := [("v", .ref "String" a)], out := st.out, heap := st.heap.set a (.strBuf (t ++ "x")),
                           frames := st.frames }) hf rfl ?_]
  · rfl
  rw [MutableString.Code.«grow_eq»]
  simp only [MutableString.Code.«grow», MutableString.«grow», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
    bindO_ok, strLit, evalStr]
  simp [dispatch, dispatchO, strRefSendO, isBuiltinMethod, builtinMethodNames, ht, strOwnNames, strOwnO, strPiece,
    strSetO, St.setHeap, liftE, isAscii]

/-- **wrap の仕様**: `wrap(s)` は `"<" + s + ">"` を中身にした新しい書き換えできる String をヒープの末尾に作って返す。
ほかの状態は変えない。 -/
theorem wrap_call (ms : Methods) (hf : ms.find? "wrap" = some MutableString.«wrap») (s : String) (k : Nat) (c : Ctx)
    (st : St) :
    table ms (k + 1) "wrap" [.str s] c st =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf ("<" ++ s ++ ">")] }) := by
  rw [table_call (st2 := { env := [("out", .ref "String" st.heap.length), ("s", .str s)], out := st.out,
                           heap := st.heap ++ [.strBuf ("<" ++ s ++ ">")], frames := st.frames }) hf rfl ?_]
  rw [MutableString.Code.«wrap_eq»]
  simp only [MutableString.Code.«wrap», MutableString.«wrap», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
    bindO_ok, strLit, evalStr]
  simp [dispatch, dispatchO, strAllocO, allocO, strRefSendO, isBuiltinMethod, builtinMethodNames, strGet,
    strOwnNames, strOwnO, strPiece, strSetO, St.setHeap, liftE, isAscii, assign_run, Env.set, strDeref, Value.isStrRef,
    String.append_assoc, List.lookup]

/-- **twice の仕様**: 番地 `a` の書き換えできる String（中身 `t`）の `s * 2` は、`t ++ t` の（書き換えのない）文字列を返し、
状態を変えない（結果が 2^30 文字以下のとき）。 -/
theorem twice_call (ms : Methods) (hf : ms.find? "twice" = some MutableString.«twice») (a : Nat) (t : String)
    (ht : strGet st.heap a = some t) (hl : t.length * 2 ≤ 2 ^ 30) (k : Nat) (c : Ctx) :
    table ms (k + 1) "twice" [.ref "String" a] c st = (.ok (.str (t ++ t)), st) := by
  refine table_call_pure { st with env := [("s", .ref "String" a)] } (m := MutableString.«twice») hf rfl ?_ rfl
  rw [MutableString.Code.«twice_eq»]
  have hlen : ¬ (1073741824 < t.length * 2) := by omega
  simp [MutableString.Code.«twice», MutableString.«twice», rubym, Env.lookup_cons, binop, binopO, ht, strDeref,
    Value.isStrRef, evalBinOp, strBinOp, hlen, liftE]

/-- **same_ab? の仕様**: `"ab" == s` は、書き換えできる String の中身が `"ab"` かどうか（状態を変えない）。 -/
theorem same_ab_call (ms : Methods) (hf : ms.find? "same_ab?" = some MutableString.«same_ab?») (a : Nat) (t : String)
    (ht : strGet st.heap a = some t) (k : Nat) (c : Ctx) :
    table ms (k + 1) "same_ab?" [.ref "String" a] c st = (.ok (.bool (decide ("ab" = t))), st) := by
  refine table_call_pure { st with env := [("s", .ref "String" a)] } (m := MutableString.«same_ab?») hf rfl ?_ rfl
  rw [MutableString.Code.«same_ab?_eq»]
  simp [MutableString.Code.«same_ab?», MutableString.«same_ab?», rubym, Env.lookup_cons, strLit_run, ht,
    strDeref, Value.isStrRef, liftE, isAscii]

end SpinelSem.Specs.MutableString
