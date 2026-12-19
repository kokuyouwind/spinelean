import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LinkedList
import SpinelSem.ObjectLemmas

/-!
# tests/programs/linked_list.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LinkedList.Code.<メソッド名>`）と、
それが評価器と一致すること（`LinkedList.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LinkedList.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LinkedList

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/linked_list.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LinkedList.program =
      { stdout := "3 2 1 \n3 2 1 10 20 \n20 10 1 2 3 \n5\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### 値オブジェクトを使う Ruby のプログラムの定理

`tests/programs/linked_list.rb`（不変な連結リスト）と `tests/programs/fraction.rb`（約分つきの分数）を Ruby のまま書き、
仕様をここで証明する。流れは前と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
-/

/-! ## 不変な連結リスト（linked_list.rb） -/

/-- `Node.new(h, t)` の値。 -/
def nodeVal (h t : Value) : Value := .obj "Node" [("@tail", t), ("@head", h)]

/-- Lean のリストを、Ruby の連結リスト（空は nil）の値にする。 -/
def listVal : List Value → Value
  | [] => .nil
  | x :: xs => nodeVal x (listVal xs)

/-- linked_list.rb のメソッド表（クラスの定義の後に、メソッドを後に定義したものから並べる）。 -/
def llMs : Methods :=
  [LinkedList.«show», LinkedList.«range_list», LinkedList.«reverse», LinkedList.«rev_onto», LinkedList.«append»,
    LinkedList.«list_length»] ++ LinkedList.«Node».toMethods

theorem ll_find_head : llMs.find? (methodKey "Node" "head") = some (ClassMember.toMethod "Node" (.reader "head")) := by
  rfl
theorem ll_find_tail : llMs.find? (methodKey "Node" "tail") = some (ClassMember.toMethod "Node" (.reader "tail")) := by
  rfl
theorem ll_find_init :
    llMs.find? (ctorName "Node") = some (ClassMember.toMethod "Node" (.defn LinkedList.Node.«initialize»)) := by
  rfl

/-- `Node.new(h, t)` は `nodeVal h t` を返し、状態を変えない。 -/
theorem node_new (k : Nat) (h t : Value) (c : Ctx) (st : St) :
    newObj (table llMs (k + 1)) "Node" [h, t] c st = (.ok (nodeVal h t), st) := by
  refine newObj_of_body (m := LinkedList.Node.«initialize») (v := t)
    { env := [(ctorKey, nodeVal h t), ("head", h), ("tail", t)], out := st.out, heap := st.heap, frames := st.frames } ll_find_init rfl rfl
    ?_ ?_ rfl rfl
  · rw [LinkedList.Code.Node.«initialize_eq»]
    simp [LinkedList.Code.Node.«initialize», rubym, ivarSet, ivarSetO, curRef, setIvar, List.lookup, ctorKey, Env.set, Env.put, nodeVal,
      LinkedList.Node.«initialize»]
  · simp [Env.lookup, List.lookup, nodeVal]

theorem node_head (k : Nat) (h t : Value) (c : Ctx) (st : St) :
    dispatch (table llMs (k + 1)) (nodeVal h t) "head" [] c st = (.ok h, st) := by
  have := dispatch_reader (k := k) (fs := [("@tail", t), ("@head", h)]) (c := c) (st := st) (eq_false (by decide))
    ll_find_head
  simpa [nodeVal, Env.lookup, List.lookup] using this

theorem node_tail (k : Nat) (h t : Value) (c : Ctx) (st : St) :
    dispatch (table llMs (k + 1)) (nodeVal h t) "tail" [] c st = (.ok t, st) := by
  have := dispatch_reader (k := k) (fs := [("@tail", t), ("@head", h)]) (c := c) (st := st) (eq_false (by decide))
    ll_find_tail
  simpa [nodeVal, Env.lookup, List.lookup] using this

@[simp] theorem evalBinOp_eq_nodeVal_nil (m : IntMode) (h t : Value) :
    evalBinOp m .eq (nodeVal h t) .nil = .ok (.bool false) := by
  simp [nodeVal]

@[simp] theorem nodeVal_isObj (h t : Value) : (nodeVal h t).isObj = true := rfl

theorem listVal_eq_nil (m : IntMode) (xs : List Value) :
    evalBinOp m .eq (listVal xs) .nil = .ok (.bool (xs = [])) := by
  cases xs <;> simp [listVal, nodeVal]

/-- `list_length(l)` は、リストの長さを返し、状態を変えない（Spinel モードでは長さが int64 に収まること）。 -/
theorem list_length_call (xs : List Value) : ∀ (k : Nat), xs.length + 2 ≤ k → ∀ (c : Ctx),
    (c.mode = .cruby ∨ xs.length ≤ 9223372036854775807) → ∀ st,
    table llMs k "list_length" [listVal xs] c st = (.ok (.int xs.length), st) := by
  induction xs with
  | nil =>
    intro k hk c _ st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine table_call_pure { st with env := [("l", listVal [])] } (m := LinkedList.«list_length») rfl rfl ?_ rfl
    rw [LinkedList.Code.«list_length_eq»]
    simp [LinkedList.Code.«list_length», LinkedList.«list_length», rubym, listVal_eq_nil]
  | cons x xs ih =>
    intro k hk c hm st
    simp only [List.length_cons] at hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hfit : Fits c.mode (1 + (xs.length : Int)) :=
      fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    refine table_call_pure { st with env := [("l", listVal (x :: xs))] } (m := LinkedList.«list_length») rfl rfl ?_ rfl
    rw [LinkedList.Code.«list_length_eq»]
    have ih' := ih (k + 1) (by omega) c (by rcases hm with h | h; exact .inl h; exact .inr (by omega))
    simp [LinkedList.Code.«list_length», LinkedList.«list_length», rubym, listVal, node_tail, ih',
      evalBinOp_add hfit]
    omega

/-- `append(a, b)` は、2つのリストをつないだリストを返し、状態を変えない。 -/
theorem append_call (ys : List Value) (xs : List Value) : ∀ (k : Nat), xs.length + 2 ≤ k → ∀ (c : Ctx) st,
    table llMs k "append" [listVal xs, listVal ys] c st = (.ok (listVal (xs ++ ys)), st) := by
  induction xs with
  | nil =>
    intro k hk c st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine table_call_pure { st with env := [("a", listVal []), ("b", listVal ys)] } (m := LinkedList.«append»)
      rfl rfl ?_ rfl
    rw [LinkedList.Code.«append_eq»]
    simp [LinkedList.Code.«append», LinkedList.«append», rubym, listVal]
  | cons x xs ih =>
    intro k hk c st
    simp only [List.length_cons] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    refine table_call_pure { st with env := [("a", listVal (x :: xs)), ("b", listVal ys)] } (m := LinkedList.«append»)
      rfl rfl ?_ rfl
    rw [LinkedList.Code.«append_eq»]
    have ih' := ih (k + 1) (by omega) c
    simp [LinkedList.Code.«append», LinkedList.«append», rubym, listVal, node_head, node_tail, ih', node_new]

/-- `rev_onto(l, acc)` は、`l` を逆にして `acc` の前につないだリストを返し、状態を変えない。 -/
theorem rev_onto_call (xs : List Value) : ∀ (acc : List Value) (k : Nat), xs.length + 2 ≤ k → ∀ (c : Ctx) st,
    table llMs k "rev_onto" [listVal xs, listVal acc] c st = (.ok (listVal (xs.reverse ++ acc)), st) := by
  induction xs with
  | nil =>
    intro acc k hk c st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine table_call_pure { st with env := [("l", listVal []), ("acc", listVal acc)] } (m := LinkedList.«rev_onto»)
      rfl rfl ?_ rfl
    rw [LinkedList.Code.«rev_onto_eq»]
    simp [LinkedList.Code.«rev_onto», LinkedList.«rev_onto», rubym, listVal]
  | cons x xs ih =>
    intro acc k hk c st
    simp only [List.length_cons] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    refine table_call_pure { st with env := [("l", listVal (x :: xs)), ("acc", listVal acc)] }
      (m := LinkedList.«rev_onto») rfl rfl ?_ rfl
    rw [LinkedList.Code.«rev_onto_eq»]
    have ih' := ih (x :: acc) (k + 1) (by omega) c
    simp only [listVal] at ih'
    simp [LinkedList.Code.«rev_onto», LinkedList.«rev_onto», rubym, listVal, node_head, node_tail, ih', node_new]

/-- `reverse(l)` は、逆にしたリストを返し、状態を変えない。 -/
theorem ll_reverse_call (xs : List Value) (k : Nat) (hk : xs.length + 3 ≤ k) (c : Ctx) (st : St) :
    table llMs k "reverse" [listVal xs] c st = (.ok (listVal xs.reverse), st) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine table_call_pure { st with env := [("l", listVal xs)] } (m := LinkedList.«reverse») rfl rfl ?_ rfl
  rw [LinkedList.Code.«reverse_eq»]
  have h := rev_onto_call xs [] k (by omega) c { st with env := [("l", listVal xs)] }
  simp only [listVal, List.append_nil] at h
  simp [LinkedList.Code.«reverse», LinkedList.«reverse», rubym, h]

/-- n, n-1, ..., 1 のリスト（仕様）。 -/
def descList : Nat → List Value
  | 0 => []
  | n + 1 => .int (n + 1) :: descList n

theorem descList_length (n : Nat) : (descList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [descList, ih]

/-- `range_list(n)` は、n, n-1, ..., 1 のリストを返し、状態を変えない（Spinel モードでは n ≤ int64Max）。 -/
theorem range_list_call (n : Nat) : ∀ (k : Nat), n + 2 ≤ k → ∀ (c : Ctx),
    (c.mode = .cruby ∨ n ≤ 9223372036854775807) → ∀ st,
    table llMs k "range_list" [.int n] c st = (.ok (listVal (descList n)), st) := by
  induction n with
  | zero =>
    intro k hk c _ st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine table_call_pure { st with env := [("n", .int 0)] } (m := LinkedList.«range_list») rfl rfl ?_ rfl
    rw [LinkedList.Code.«range_list_eq»]
    simp [LinkedList.Code.«range_list», LinkedList.«range_list», rubym, listVal, descList]
  | succ n ih =>
    intro k hk c hm st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hsub : Fits c.mode ((n : Int) + 1 - 1) :=
      fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    refine table_call_pure { st with env := [("n", .int ((n + 1 : Nat) : Int))] } (m := LinkedList.«range_list»)
      rfl rfl ?_ rfl
    rw [LinkedList.Code.«range_list_eq»]
    have ih' := ih (k + 1) (by omega) c (by rcases hm with h | h; exact .inl h; exact .inr (by omega))
    have hn : (n : Int) + 1 - 1 = (n : Int) := by omega
    have h0 : ¬ ((n : Int) + 1 = 0) := by omega
    simp [LinkedList.Code.«range_list», LinkedList.«range_list», rubym, listVal, descList, evalBinOp_sub hsub, hn,
      ih', node_new, h0]

/-- `show(l)` の仕様: 要素の `to_s` に空白をつけて並べた文字列。 -/
def showSpec : List Value → String
  | [] => ""
  | x :: xs => x.toS ++ " " ++ showSpec xs

/-- `show(l)` は、要素が値オブジェクトでなければ `showSpec` の文字列を返し、状態を変えない。 -/
theorem show_call (xs : List Value) (hx : ∀ x ∈ xs, x.isObj = false) : ∀ (k : Nat), xs.length + 2 ≤ k → ∀ (c : Ctx) st,
    table llMs k "show" [listVal xs] c st = (.ok (.str (showSpec xs)), st) := by
  induction xs with
  | nil =>
    intro k hk c st
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine table_call_pure { st with env := [("l", listVal [])] } (m := LinkedList.«show») rfl rfl ?_ rfl
    rw [LinkedList.Code.«show_eq»]
    simp [LinkedList.Code.«show», LinkedList.«show», rubym, listVal, showSpec]
  | cons x xs ih =>
    intro k hk c st
    simp only [List.length_cons] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    refine table_call_pure { st with env := [("l", listVal (x :: xs))] } (m := LinkedList.«show») rfl rfl ?_ rfl
    rw [LinkedList.Code.«show_eq»]
    have ih' := ih (fun y hy => hx y (by simp [hy])) (k + 1) (by omega) c
    have hx0 : x.isObj = false := hx x (by simp)
    simp [LinkedList.Code.«show», LinkedList.«show», rubym, listVal, node_head, node_tail, ih', showSpec, hx0,
      interp_run, String.append_assoc]

/-- linked_list.rb のクラスとメソッドの定義（トップレベルの文の前まで）。 -/
def llDefs : Program :=
  [.classDef LinkedList.«Node», .defn LinkedList.«list_length», .defn LinkedList.«append», .defn LinkedList.«rev_onto»,
    .defn LinkedList.«reverse», .defn LinkedList.«range_list», .defn LinkedList.«show»]

theorem llDefs_prefix : LinkedList.program = llDefs ++ LinkedList.program.drop 7 := rfl

theorem node_ok : LinkedList.«Node».ok [] = true := by decide

theorem denoteTop_llDefs (k : Nat) (rest : Program) : denoteTop k [] (llDefs ++ rest) = denoteTop k llMs rest := by
  simp only [llDefs, List.cons_append, List.nil_append, denoteTop, node_ok, ite_true, List.append_nil]
  rfl

/-- **linked_list.rb の定義の後に `puts e` を1つ置いたプログラム**: 式 `e` が（十分大きな深さで）状態を変えずに
値オブジェクトでない値 `v` を返すなら、意味論で実行すると `v` を1行出力して正常終了する。 -/
theorem llProgram_correct (m : IntMode) (e : Expr) (v : Value) (hv : v.isObj = false)
    (h : ∃ N, ∀ k, N ≤ k → ∀ st, denote (table llMs k) e { mode := m, fuel := k } st = (.ok v, st))
    (hh : m = .cruby ∨ (llDefs ++ [TopStmt.expr (.puts [e])] : Program).hasHandler = false ∨
      (llDefs ++ [TopStmt.expr (.puts [e])] : Program).hasBigLit = false := by first | exact .inr (by no_handler) | exact .inl rfl) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (llDefs ++ [.expr (.puts [e])]) = expectedLines [v] :=
  putsProgram_correct m llDefs llMs e v denoteTop_llDefs hv h hh

/-- **`puts list_length(append(range_list(n), range_list(p)))` は n + p を出力する**
（CRuby モードではどんな n, p でも、Spinel モードでは n + p ≤ int64Max）。 -/
theorem list_length_append_rb (m : IntMode) (n p : Nat) (hm : m = .cruby ∨ n + p ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (llDefs ++ [.expr (.puts [.call "list_length"
        [.call "append" [.call "range_list" [.int n], .call "range_list" [.int p]]]])]) =
        { stdout := toString (n + p : Int) ++ "\n", error := none } := by
  have h := llProgram_correct m (.call "list_length"
    [.call "append" [.call "range_list" [.int n], .call "range_list" [.int p]]]) (.int (n + p : Nat)) rfl
    ⟨n + p + 3, fun k hk st => by
      have hc : ∀ q : Nat, q ≤ n + p → Fits m (q : Int) := fun q hq =>
        fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      have hm' : ∀ q : Nat, q ≤ n + p → ({ mode := m, fuel := k } : Ctx).mode = .cruby ∨ q ≤ 9223372036854775807 := fun q hq => by
        rcases hm with h | h; exact .inl h; exact .inr (by omega)
      have h1 := range_list_call n k (by omega) { mode := m, fuel := k } (hm' n (by omega))
      have h2 := range_list_call p k (by omega) { mode := m, fuel := k } (hm' p (by omega))
      have h3 := append_call (descList p) (descList n) k (by simp [descList_length]; omega) { mode := m, fuel := k }
      have h4 := list_length_call (descList n ++ descList p) k (by simp [descList_length]; omega) { mode := m, fuel := k }
        (by simpa [descList_length] using hm' (n + p) (by omega))
      simp only [denote_call, denoteArgs_cons, denoteArgs_nil, denote_int, evalLit_of_fits (hc n (by omega)),
        evalLit_of_fits (hc p (by omega)), liftE_ok, bindO_ok, h1, h2, h3, h4]
      simp [descList_length]⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [expectedLines]

/-- 1, 2, ..., n のリスト（仕様）。 -/
def ascList (n : Nat) : List Value := (List.range n).map fun (i : Nat) => .int ((i : Int) + 1)

theorem descList_reverse (n : Nat) : (descList n).reverse = ascList n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [descList, ih, ascList, List.range_succ]

theorem ascList_noObj (n : Nat) : ∀ x ∈ ascList n, x.isObj = false := by
  intro x hx
  simp only [ascList, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rfl

/-- **`puts show(reverse(range_list(n)))` は「1 2 ... n 」を出力する**（Spinel モードでは n ≤ int64Max）。 -/
theorem show_reverse_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (llDefs ++ [.expr (.puts [.call "show" [.call "reverse" [.call "range_list" [.int n]]]])]) =
        expectedLines [.str (showSpec (ascList n))] := by
  refine llProgram_correct m _ _ rfl ⟨n + 3, fun k hk st => ?_⟩
  have hc : Fits m (n : Int) := fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  have h1 := range_list_call n k (by omega) { mode := m, fuel := k } hm
  have h2 := ll_reverse_call (descList n) k (by simp [descList_length]; omega) { mode := m, fuel := k }
  have h3 := show_call (ascList n) (ascList_noObj n) k (by simp [ascList]; omega) { mode := m, fuel := k }
  rw [descList_reverse] at h2
  simp only [denote_call, denoteArgs_cons, denoteArgs_nil, denote_int, evalLit_of_fits hc, liftE_ok, bindO_ok,
    h1, h2, h3]

/-- **linked_list.rb 全体は、CRuby モードでも Spinel モードでも、5行を出力して正常終了する**。 -/
theorem linked_list_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LinkedList.program =
      { stdout := "3 2 1 \n3 2 1 10 20 \n20 10 1 2 3 \n5\n0\n", error := none } := by
  have hh : LinkedList.program.hasHandler = false := by decide +kernel
  refine (runDenote_correct m _ _ (by simp)).2 ⟨10, fun k hk => ?_⟩
  rw [llDefs_prefix] at hh
  rw [runDenote_eq, llDefs_prefix, denoteTop_llDefs, RunResult.adjust_of_safe (.inl hh)]
  have hf : ∀ q : Nat, q ≤ 20 → Fits m (q : Int) := fun q hq => fits_of_nonneg (by omega) (by omega)
  have h3 : ((3 : Nat) : Int) = 3 := rfl
  have e1 := range_list_call 3 k (by omega) { mode := m, fuel := k } (.inr (by omega))
  have e2 : ∀ st, table llMs k (ctorName "Node") [.obj "Node" [], .int 20, .nil] { mode := m, fuel := k } st =
      (.ok (listVal [.int 20]), st) := fun st => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact node_new k' _ _ _ st
  have e3 : ∀ st, table llMs k (ctorName "Node") [.obj "Node" [], .int 10, listVal [.int 20]] { mode := m, fuel := k } st =
      (.ok (listVal [Value.int 10, Value.int 20]), st) :=
    fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact node_new k' _ _ _ st
  have hd : descList 3 = [Value.int 3, Value.int 2, Value.int 1] := rfl
  rw [hd] at e1
  have e4 := append_call [Value.int 10, Value.int 20] [Value.int 3, Value.int 2, Value.int 1] k (by simp; omega) { mode := m, fuel := k }
  have e5 := ll_reverse_call [Value.int 3, Value.int 2, Value.int 1, Value.int 10, Value.int 20] k (by simp; omega) { mode := m, fuel := k }
  have e6 := show_call [Value.int 3, Value.int 2, Value.int 1] (by simp) k (by simp; omega) { mode := m, fuel := k }
  have e7 := show_call [Value.int 3, Value.int 2, Value.int 1, Value.int 10, Value.int 20] (by simp) k
    (by simp; omega) { mode := m, fuel := k }
  have e8 := show_call [Value.int 20, Value.int 10, Value.int 1, Value.int 2, Value.int 3] (by simp) k
    (by simp; omega) { mode := m, fuel := k }
  have e9 := list_length_call [Value.int 3, Value.int 2, Value.int 1, Value.int 10, Value.int 20] k (by simp; omega)
    { mode := m, fuel := k } (.inr (by simp))
  have e10 := list_length_call [] k (by simp; omega) { mode := m, fuel := k } (.inr (by simp))
  simp only [listVal] at e10
  simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil] at e4 e5
  rw [h3] at e1
  simp only [List.drop, LinkedList.program, denoteTop_expr, denote_assign, denote_call, denote_new, denote_puts,
    denote_var, denote_int, denote_nil, denoteArgs_cons, denoteArgs_nil,
    evalLit_of_fits (show Fits m 3 from hf 3 (by omega)), evalLit_of_fits (show Fits m 10 from hf 10 (by omega)),
    evalLit_of_fits (show Fits m 20 from hf 20 (by omega)), liftE_ok, bindO_ok, e1, e2, e3, Env.lookup_set_self,
    Env.lookup_set_of_ne _ _ (show "a" ≠ "b" by decide),  
    e6, e10]
  simp [e4, e5, e7, e8, e9, puts_run, Env.set, Env.put, Env.lookup, List.lookup, toRunResult,
    St.stdout, denoteTop_nil]
  decide

end SpinelSem.Specs.LinkedList
