import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WithUnit
import SpinelSem.ObjectIdentityLemmas

/-!
# tests/programs/with_unit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WithUnit.Code.<メソッド名>`）と、
それが評価器と一致すること（`WithUnit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WithUnit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WithUnit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/with_unit.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WithUnit.program =
      { stdout := "\"12px\"\n\"-3px\"\n\"45px\"\n\"45px\"\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

theorem int_isSymbol (h : Heap) (n : Int) : isAVH h (.int n) "Symbol" = false := by simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className]
theorem int_isInteger (h : Heap) (n : Int) : isAVH h (.int n) "Integer" = true := by simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className]

/-- 書き換えできる String は、`to_s` を包むクラスのどれでもない -/
theorem str_isOther (h : Heap) (a : Nat) :
    ∀ k ∈ ["Symbol", "Integer", "Float", "Array", "Hash", "Rational", "Complex"], isAVH h (.ref "String" a) k = false := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className]

theorem isAM_int_sym (n : Int) (c : Ctx) (st : St) : isAM "Symbol" (.int n) c st = (.ok (.bool false), st) := by
  simp [isAM, int_isSymbol]
theorem isAM_int_int (n : Int) (c : Ctx) (st : St) : isAM "Integer" (.int n) c st = (.ok (.bool true), st) := by
  simp [isAM, int_isInteger]
theorem isAM_string (k : String) (hk : k ∈ ["Symbol", "Integer", "Float", "Array", "Hash", "Rational", "Complex"]) (a : Nat) (c : Ctx) (st : St) :
    isAM k (.ref "String" a) c st = (.ok (.bool false), st) := by
  simp [isAM, str_isOther st.heap a k hk]

theorem to_s_int (call : Callee) (n : Int) (c : Ctx) (st : St) :
    dispatch call (.int n) "to_s" [] c st = (.ok (.str (toString n)), st) := by
  simp [dispatch, dispatchO, primSendO, runtimeName, evalSend, liftE, isBuiltinMethod, builtinMethodNames, Value.className]

theorem str_new (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.str s) "%str_new" [] c st = (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf s] }) := by
  simp [dispatch, dispatchO, strAllocO, allocO]

theorem push_str (call : Callee) (a : Nat) (s t : String) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.strBuf s)) :
    dispatch call (.ref "String" a) "<<" [.str t] c st = (.ok (.ref "String" a), { st with heap := st.heap.set a (.strBuf (s ++ t)) }) := by
  simp [dispatch, dispatchO, strRefSendO,
        strGet, strOwnNames, strOwnO, strPiece, strDeref, strSetO, St.setHeap, Value.isStrRef, ha]

theorem to_s_ref (call : Callee) (a : Nat) (s : String) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.strBuf s)) :
    dispatch call (.ref "String" a) "to_s" [] c st = (.ok (.ref "String" a), st) := by
  simp [dispatch, dispatchO, strRefSendO,
        strGet, strGetF, ha]

/-- 値がもう書き換えできる String なら、性質を決める変換は何もしない -/
theorem made_ref (call : Callee) (g : String) (x : Value) (a : Nat) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%made", .str g, x, .ref "String" a] c st = (.ok (.ref "String" a), st) := by
  simp [dispatch, conv_made, madeO]

/-- `x.to_s` の読み方。x が String のときだけ、x 自身になる -/
def textM (call : Callee) : RubyM Value := do (if (← isAM "Symbol" (← var "x")).truthy then (do dispatch call .nil "%conv" [← strLit "%str_lit", ← dispatch call (← var "x") "to_s" []]) else (do (if (← orM (do orM (do orM (do orM (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Hash" (← var "x"))) (do isAM "Rational" (← var "x"))) (do isAM "Complex" (← var "x"))).truthy then (do dispatch call (← dispatch call (← var "x") "to_s" []) "%str_new" []) else (do dispatch call .nil "%conv" [← strLit "%made", ← strLit "to_s", ← var "x", ← dispatch call (← var "x") "to_s" []]))))

theorem with_unit_code (call : Callee) : WithUnit.Code.«with_unit» call = (do
    let _ ← assign "text" (← textM call)
    let _ ← dispatch call (← var "text") "<<" [← strLit "px"]
    var "text") := rfl

theorem textM_int (call : Callee) (n : Int) (c : Ctx) (st : St) (hx : st.env.lookup "x" = .int n) :
    textM call c st = (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf (toString n)] }) := by
  simp [textM, rubym, orM, bindO, Value.truthy, isAM_int_sym, isAM_int_int, to_s_int, str_new, hx]

theorem textM_string (call : Callee) (a : Nat) (s : String) (c : Ctx) (st : St) (hx : st.env.lookup "x" = .ref "String" a)
    (ha : st.heap[a]? = some (.strBuf s)) : textM call c st = (.ok (.ref "String" a), st) := by
  have hi := fun k hk (st : St) => isAM_string k hk a c st
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi
  simp [textM, rubym, orM, bindO, Value.truthy, h1, h2, h3, h4, h5, h6, h7, to_s_ref call a s c st ha, hx, strLit, evalStr, liftE, made_ref]

/-- **数を渡すと、`"12px"` のような新しい String を返す**。前からあったオブジェクトは変えない。どちらのモードでも同じ。 -/
theorem with_unit_int (ms : Methods) (hf : ms.find? "with_unit" = some WithUnit.«with_unit») (k : Nat) (c : Ctx) (st : St) (n : Int) :
    table ms (k + 2) "with_unit" [.int n] c st =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf (toString n ++ "px")] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := WithUnit.«with_unit») (vs := [.int n])
    (st2 := { st with env := [("text", .ref "String" st.heap.length), ("x", .int n)],
                      heap := st.heap ++ [.strBuf (toString n ++ "px")] })
    (v := .ref "String" st.heap.length) hf rfl (by
      rw [WithUnit.Code.«with_unit_eq», with_unit_code, RubyM.bind_run, textM_int _ n c _ (by simp [WithUnit.«with_unit», Env.lookup_cons])]
      simp [rubym, bindO, strLit, evalStr, Env.set, Env.lookup_cons, push_str (s := toString n), WithUnit.«with_unit»])
  rw [h]

/-- **String を渡すと、その String 自身に `"px"` を足して返す**。渡した側が持っている String も変わる。 -/
theorem with_unit_string (ms : Methods) (hf : ms.find? "with_unit" = some WithUnit.«with_unit») (k : Nat) (c : Ctx) (st : St) (a : Nat)
    (s : String) (ha : st.heap[a]? = some (.strBuf s)) :
    table ms (k + 2) "with_unit" [.ref "String" a] c st =
      (.ok (.ref "String" a), { st with heap := st.heap.set a (.strBuf (s ++ "px")) }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := WithUnit.«with_unit») (vs := [.ref "String" a])
    (st2 := { st with env := [("text", .ref "String" a), ("x", .ref "String" a)], heap := st.heap.set a (.strBuf (s ++ "px")) })
    (v := .ref "String" a) hf rfl (by
      rw [WithUnit.Code.«with_unit_eq», with_unit_code, RubyM.bind_run,
        textM_string _ a s c { st with env := WithUnit.«with_unit».params.zip [.ref "String" a] }
          (by simp [WithUnit.«with_unit», Env.lookup_cons]) ha]
      simp [rubym, bindO, strLit, evalStr, Env.set, Env.lookup_cons, push_str _ a s, ha, WithUnit.«with_unit»])
  rw [h]

end SpinelSem.Specs.WithUnit
