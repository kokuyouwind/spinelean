import SpinelSem.ObjectLemmas
import SpinelSem.FromRuby.LinkedList
import SpinelSem.FromRuby.Frac

/-!
# BalasRuby 段階3: 値オブジェクトを使う Ruby のプログラムの定理

`tests/programs/linked_list.rb`（不変な連結リスト）と `tests/programs/fraction.rb`（約分つきの分数）を Ruby のまま書き、
仕様をここで証明する。流れは段階1・2と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem.Balas

open SpinelSem.FromRuby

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
    simp [LinkedList.Code.Node.«initialize», rubym, ivarSet, ivarSetO, curRef, setIvar, List.lookup, ctorKey, Env.set, nodeVal,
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
    simp [LinkedList.Code.«list_length», LinkedList.«list_length», rubym, listVal_eq_nil, listVal, node_tail, ih',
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

end SpinelSem.Balas

namespace SpinelSem.Balas
open SpinelSem.FromRuby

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
    (h : ∃ N, ∀ k, N ≤ k → ∀ st, denote (table llMs k) e { mode := m, fuel := k } st = (.ok v, st)) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (llDefs ++ [.expr (.puts [e])]) = expectedLines [v] :=
  putsProgram_correct m llDefs llMs e v denoteTop_llDefs hv h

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
  refine (runDenote_correct m _ _ (by simp)).2 ⟨10, fun k hk => ?_⟩
  rw [runDenote_eq, llDefs_prefix, denoteTop_llDefs]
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
    Env.lookup_set_of_ne _ _ (show "b" ≠ "a" by decide), Env.lookup_set_of_ne _ _ (show "a" ≠ "b" by decide), e4, e5,
    e6, e7, e8, e9, e10]
  simp [e4, e5, e6, e7, e8, e9, e10, puts_run, Env.set, Env.lookup, List.lookup, toRunResult, RunResult.adjust,
    St.stdout, denoteTop_nil]
  decide

end SpinelSem.Balas

/-! ## 約分つきの分数（fraction.rb） -/

namespace SpinelSem.Balas
open SpinelSem.FromRuby

/-- 約分の仕様。 -/
def fracNorm (n d : Int) : Int × Int :=
  let n' := if d < 0 then -n else n
  let d' := if d < 0 then -d else d
  let g : Int := (Nat.gcd n'.natAbs d'.natAbs : Nat)
  (n'.fdiv g, d'.fdiv g)

/-- 既約で分母が正。 -/
def Reduced (p : Int × Int) : Prop := 0 < p.2 ∧ Nat.gcd p.1.natAbs p.2.natAbs = 1

theorem fracNorm_spec (n d : Int) (hd : d ≠ 0) :
    Reduced (fracNorm n d) ∧ (fracNorm n d).1 * d = n * (fracNorm n d).2 := by
  -- 符号をそろえた分子と分母
  obtain ⟨n', d', hn', hd', hpos, hcross⟩ : ∃ n' d' : Int, (if d < 0 then -n else n) = n' ∧
      (if d < 0 then -d else d) = d' ∧ 0 < d' ∧ n' * d = n * d' := by
    by_cases h : d < 0
    · refine ⟨-n, -d, by simp [h], by simp [h], by omega, ?_⟩
      rw [Int.neg_mul, Int.mul_neg]
    · refine ⟨n, d, by simp [h], by simp [h], by omega, rfl⟩
  unfold fracNorm Reduced
  simp only [hn', hd']
  have hgpos : 0 < Nat.gcd n'.natAbs d'.natAbs := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg0 : (0 : Int) ≤ (Nat.gcd n'.natAbs d'.natAbs : Nat) := by omega
  have hgn : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) ∣ n' := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hgd : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) ∣ d' := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
  rw [Int.fdiv_eq_ediv_of_nonneg _ hg0, Int.fdiv_eq_ediv_of_nonneg _ hg0]
  refine ⟨⟨Int.ediv_pos_of_pos_of_dvd hpos hg0 hgd, ?_⟩, ?_⟩
  · rw [Int.natAbs_ediv_of_dvd hgn, Int.natAbs_ediv_of_dvd hgd, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  · generalize hG : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) = G at hgn hgd hg0
    have hG0 : G ≠ 0 := by rw [← hG]; omega
    apply Int.eq_of_mul_eq_mul_right hG0
    have e1 : n' / G * G = n' := Int.ediv_mul_cancel hgn
    have e2 : d' / G * G = d' := Int.ediv_mul_cancel hgd
    calc n' / G * d * G = n' / G * G * d := by rw [Int.mul_right_comm]
      _ = n' * d := by rw [e1]
      _ = n * d' := hcross
      _ = n * (d' / G * G) := by rw [e2]
      _ = n * (d' / G) * G := by rw [Int.mul_assoc]

/-- `Fraction` の値（`@num` と `@den`）。 -/
def fracVal (p : Int × Int) : Value := .obj "Fraction" [("@den", .int p.2), ("@num", .int p.1)]

/-- fraction.rb のメソッド表。 -/
def frMs : Methods := [Frac.«harmonic»] ++ Frac.«Fraction».toMethods ++ [Frac.«abs», Frac.«gcd»]

theorem neg_run {c : Ctx} {st : St} {a : Int} (h : Fits c.mode (-a)) : neg (.int a) c st = (.ok (.int (-a)), st) := by
  simp [neg, evalNeg, check_of_fits h, liftE]

/-- gcd(a, b) の呼び出しは `Nat.gcd a b` を返し、状態を変えない（`gcd_call` と同じ。メソッド表が fraction.rb のもの）。 -/
theorem gcd_call_fr (m : IntMode) (b : Nat) : ∀ (a : Nat),
    (m = .cruby ∨ ((a : Int) ≤ int64Max ∧ (b : Int) ≤ int64Max)) → ∀ k, b + 1 ≤ k →
    ∀ (c : Ctx), c.mode = m → ∀ st,
      table frMs k "gcd" [.int a, .int b] c st = (.ok (.int (Nat.gcd a b)), st) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
  intro a hab k hk c hc st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hp : Frac.gcd.params = ["a", "b"] := rfl
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } (m := Frac.gcd) rfl rfl ?_ rfl
  rw [Frac.Code.gcd_eq]
  have hab' : ("b" == "a") = false := by decide
  simp only [Frac.Code.gcd, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, hab', bindO_ok, lit_run (hfs 0 (by omega) (by omega)), binop_run, evalBinOp_eq, liftE_ok,
    truthy_bool]
  cases b with
  | zero => simp [var_run, Env.lookup, List.lookup]
  | succ b =>
    have hmod : Int.fmod ((a : Nat) : Int) ((b + 1 : Nat) : Int) = ((a % (b + 1) : Nat) : Int) :=
      (Int.ofNat_fmod a (b + 1)).symm
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
    have hfit : Fits c.mode ((a % (b + 1) : Nat) : Int) := by
      rw [hc]; exact fits_of_or (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by simp [int64Max] at h2; omega⟩)
    have ih' := ih (a % (b + 1)) hlt (b + 1)
      (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩) k (by omega) c hc
    have hg : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    simp only [show ¬ (((b + 1 : Nat) : Int) = 0) by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, hab', bindO_ok, binop_run,
      evalBinOp_mod (show ((b + 1 : Nat) : Int) ≠ 0 by omega) (hmod ▸ hfit), hmod, liftE_ok, ih', hg]

/-- `abs(x)` は |x| を返し、状態を変えない（Spinel モードでは x ≠ int64Min）。 -/
theorem abs_call (k : Nat) (x : Int) (c : Ctx) (hx : Fits c.mode (-x)) (st : St) :
    table frMs (k + 1) "abs" [.int x] c st = (.ok (.int (x.natAbs : Int)), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } (m := Frac.«abs») rfl rfl ?_ rfl
  rw [Frac.Code.«abs_eq»]
  by_cases h : x < 0
  · have e : -x = (x.natAbs : Int) := by omega
    simp [Frac.Code.«abs», Frac.«abs», rubym, h, neg_run hx, e]
  · have e : x = (x.natAbs : Int) := by omega
    simp [Frac.Code.«abs», Frac.«abs», rubym, h]
    exact e

/-- 範囲の条件: CRuby モードは何でもよく、Spinel モードは |x| ≤ int64Max（int64Min を除く int64）。 -/
def AbsFits (m : IntMode) (x : Int) : Prop := m = .cruby ∨ x.natAbs ≤ 9223372036854775807

theorem AbsFits.fits {m : IntMode} {x : Int} (h : AbsFits m x) : Fits m x := by
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨by simp [int64Min]; omega, by simp [int64Max]; omega⟩

theorem AbsFits.neg {m : IntMode} {x : Int} (h : AbsFits m x) : AbsFits m (-x) := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem AbsFits.of_le {m : IntMode} {x y : Int} (h : AbsFits m x) (hle : y.natAbs ≤ x.natAbs) : AbsFits m y := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem fr_find_init :
    frMs.find? (ctorName "Fraction") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«initialize»)) := rfl

/-- **`Fraction.new(n, d)`（d ≠ 0）は、約分して分母を正にした分数 `fracNorm n d` を返し、状態を変えない**
（Spinel モードでは |n|, |d| ≤ int64Max）。 -/
theorem fraction_new (n d : Int) (hd : d ≠ 0) (c : Ctx) (hn : AbsFits c.mode n) (hdf : AbsFits c.mode d) :
    ∀ k, d.natAbs + 3 ≤ k → ∀ st,
      newObj (table frMs k) "Fraction" [.int n, .int d] c st = (.ok (fracVal (fracNorm n d)), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  refine newObj_of_body' (m := Frac.Fraction.«initialize») fr_find_init rfl rfl ?_
  rw [Frac.Code.Fraction.«initialize_eq»]
  -- 符号をそろえた分子と分母
  obtain ⟨n', D, hn', hD, hpos, hfn, hfD⟩ : ∃ (n' : Int) (D : Nat), (if d < 0 then -n else n) = n' ∧
      (if d < 0 then -d else d) = (D : Int) ∧ 0 < D ∧ AbsFits c.mode n' ∧ AbsFits c.mode (D : Int) := by
    by_cases h : d < 0
    · exact ⟨-n, d.natAbs, by simp [h], by simp [h]; omega, by omega, hn.neg, hdf.of_le (by omega)⟩
    · exact ⟨n, d.natAbs, by simp [h], by simp [h]; omega, by omega, hn, hdf.of_le (by omega)⟩
  have hD0 : D ≤ d.natAbs := by
    by_cases h : d < 0 <;> simp [h] at hD <;> omega
  have hgcd := fun st => gcd_call_fr c.mode D n'.natAbs
    (by rcases hfn with h | h; exact .inl h; rcases hfD with h' | h'; exact .inl h'
        exact .inr ⟨by simp [int64Max]; omega, by simp [int64Max]; omega⟩) (k + 1) (by omega) c rfl st
  have habs := fun st => abs_call k n' c hfn.neg.fits st
  -- 約分に使う最大公約数と、割り算が範囲に収まること
  have hG0 : ((Nat.gcd n'.natAbs D : Nat) : Int) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_right n'.natAbs hpos; omega
  have hdivfit : ∀ x : Int, AbsFits c.mode x → Fits c.mode (x.fdiv (Nat.gcd n'.natAbs D : Nat)) := fun x hx =>
    (hx.of_le (by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.natAbs_ediv_le_natAbs _ _)).fits
  have hnorm : fracNorm n d = (n'.fdiv (Nat.gcd n'.natAbs D : Nat), (D : Int).fdiv (Nat.gcd n'.natAbs D : Nat)) := by
    simp only [fracNorm, hn', hD, Int.natAbs_natCast]
  rw [hnorm]
  by_cases h : d < 0
  · simp only [h, ite_true] at hn' hD
    subst hn'
    simp only [Int.natAbs_neg] at hgcd hdivfit hG0 ⊢
    simp [Frac.Code.Fraction.«initialize», Frac.Fraction.«initialize», rubym, h, neg_run hn.neg.fits,
      neg_run hdf.neg.fits, hD, habs, hgcd, ctorKey, evalBinOp_div hG0 (hdivfit _ hn.neg),
      evalBinOp_div hG0 (hdivfit _ hfD), ivarSet, ivarSetO, curRef, setIvar, Env.set, List.lookup, fracVal]
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [Env.lookup, List.lookup], rfl, rfl⟩
  · simp only [h, ite_false] at hn' hD
    subst hn' hD
    simp [Frac.Code.Fraction.«initialize», Frac.Fraction.«initialize», rubym, h, habs, hgcd, ctorKey,
      evalBinOp_div hG0 (hdivfit _ hn), evalBinOp_div hG0 (hdivfit _ hfD), ivarSet, ivarSetO, curRef, setIvar, Env.set,
      List.lookup, fracVal]
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [Env.lookup, List.lookup], rfl, rfl⟩

theorem fr_find_num : frMs.find? (methodKey "Fraction" "num") = some (ClassMember.toMethod "Fraction" (.reader "num")) :=
  rfl
theorem fr_find_den : frMs.find? (methodKey "Fraction" "den") = some (ClassMember.toMethod "Fraction" (.reader "den")) :=
  rfl
theorem fr_find_add :
    frMs.find? (methodKey "Fraction" "add") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«add»)) := rfl
theorem fr_find_mul :
    frMs.find? (methodKey "Fraction" "mul") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«mul»)) := rfl
theorem fr_find_show :
    frMs.find? (methodKey "Fraction" "show") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«show»)) :=
  rfl

theorem frac_num (k : Nat) (p : Int × Int) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 1)) (fracVal p) "num" [] c st = (.ok (.int p.1), st) := by
  have := dispatch_reader (k := k) (fs := [("@den", .int p.2), ("@num", .int p.1)]) (c := c) (st := st)
    (eq_false (by decide)) fr_find_num
  simpa [fracVal, Env.lookup, List.lookup] using this

theorem frac_den (k : Nat) (p : Int × Int) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 1)) (fracVal p) "den" [] c st = (.ok (.int p.2), st) := by
  have := dispatch_reader (k := k) (fs := [("@den", .int p.2), ("@num", .int p.1)]) (c := c) (st := st)
    (eq_false (by decide)) fr_find_den
  simpa [fracVal, Env.lookup, List.lookup] using this

theorem dispatch_frac (call : Callee) (p : Int × Int) {f : String} (hf : (f = "initialize") = False)
    (vs : List Value) (c : Ctx) (st : St) (ha : (f = "%alloc") = False := by decide) :
    dispatch call (fracVal p) f vs c st = call (methodKey "Fraction" f) (fracVal p :: vs) c st :=
  dispatch_obj call _ _ hf vs ha

theorem selfVal_frac (p : Int × Int) (env : Env) (out : List String) (c : Ctx) :
    selfVal c { env := (selfKey, fracVal p) :: env, out } = (.ok (fracVal p), { env := (selfKey, fracVal p) :: env, out }) :=
  selfVal_run_self _ _ _ (by simp [List.lookup])

/-- **`a.add(b)` は `Fraction.new(a.num * b.den + b.num * a.den, a.den * b.den)`、つまり約分した和を返し、状態を変えない**
（分母は 0 でない。Spinel モードでは途中の積と和の絶対値が int64Max 以下）。 -/
theorem frac_add (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (c : Ctx)
    (h1 : AbsFits c.mode (a.1 * b.2)) (h2 : AbsFits c.mode (b.1 * a.2))
    (h3 : AbsFits c.mode (a.1 * b.2 + b.1 * a.2)) (h4 : AbsFits c.mode (a.2 * b.2)) :
    ∀ k, (a.2 * b.2).natAbs + 4 ≤ k → ∀ st,
      dispatch (table frMs k) (fracVal a) "add" [fracVal b] c st =
        (.ok (fracVal (fracNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2))), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal a), ("other", fracVal b)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«add»)) fr_find_add rfl ?_ rfl
  have hnew := fraction_new (a.1 * b.2 + b.1 * a.2) (a.2 * b.2) (Int.mul_ne_zero ha hb) c h3 h4 (k + 1) (by omega)
  show denote _ Frac.Fraction.«add».body _ _ = _
  rw [Frac.Code.Fraction.«add_eq»]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Frac.Code.Fraction.«add», ClassMember.toMethod, Frac.Fraction.«add», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den,
    evalBinOp_mul h1.fits,
    evalBinOp_mul h2.fits, evalBinOp_add h3.fits, evalBinOp_mul h4.fits, hnew]

/-- **`a.mul(b)` は約分した積を返し、状態を変えない**。 -/
theorem frac_mul (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (c : Ctx)
    (h1 : AbsFits c.mode (a.1 * b.1)) (h4 : AbsFits c.mode (a.2 * b.2)) :
    ∀ k, (a.2 * b.2).natAbs + 4 ≤ k → ∀ st,
      dispatch (table frMs k) (fracVal a) "mul" [fracVal b] c st =
        (.ok (fracVal (fracNorm (a.1 * b.1) (a.2 * b.2))), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal a), ("other", fracVal b)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«mul»)) fr_find_mul rfl ?_ rfl
  have hnew := fraction_new (a.1 * b.1) (a.2 * b.2) (Int.mul_ne_zero ha hb) c h1 h4 (k + 1) (by omega)
  show denote _ Frac.Fraction.«mul».body _ _ = _
  rw [Frac.Code.Fraction.«mul_eq»]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Frac.Code.Fraction.«mul», ClassMember.toMethod, Frac.Fraction.«mul», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den, evalBinOp_mul h1.fits, evalBinOp_mul h4.fits, hnew]

/-- 分数の表示（`show` の仕様）。 -/
def showFrac (p : Int × Int) : String := toString p.1 ++ "/" ++ toString p.2

/-- `a.show` は `"num/den"` を返し、状態を変えない。 -/
theorem frac_show (p : Int × Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 2)) (fracVal p) "show" [] c st = (.ok (.str (showFrac p)), st) := by
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal p)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«show»)) fr_find_show rfl ?_ rfl
  show denote _ Frac.Fraction.«show».body _ _ = _
  rw [Frac.Code.Fraction.«show_eq»]
  simp [Frac.Code.Fraction.«show», ClassMember.toMethod, Frac.Fraction.«show», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den, interp_run, showFrac, String.append_assoc]

/-- 分数の和（仕様）: 約分した `a.1/a.2 + b.1/b.2`。 -/
def fracAdd (a b : Int × Int) : Int × Int := fracNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

/-- 分数の積（仕様）。 -/
def fracMul (a b : Int × Int) : Int × Int := fracNorm (a.1 * b.1) (a.2 * b.2)

/-- **足し算の結果はいつも既約で、分母は正。値は和に等しい**（分母が 0 でなければ、既約でない入力でもよい）。 -/
theorem fracAdd_spec (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    Reduced (fracAdd a b) ∧ (fracAdd a b).1 * (a.2 * b.2) = (a.1 * b.2 + b.1 * a.2) * (fracAdd a b).2 :=
  fracNorm_spec _ _ (Int.mul_ne_zero ha hb)

/-- **掛け算の結果はいつも既約で、分母は正。値は積に等しい**。 -/
theorem fracMul_spec (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    Reduced (fracMul a b) ∧ (fracMul a b).1 * (a.2 * b.2) = (a.1 * b.1) * (fracMul a b).2 :=
  fracNorm_spec _ _ (Int.mul_ne_zero ha hb)

/-- fraction.rb のクラスとメソッドの定義（トップレベルの文の前まで）。 -/
def frDefs : Program :=
  [.defn Frac.«gcd», .defn Frac.«abs», .classDef Frac.«Fraction», .defn Frac.«harmonic»]

theorem frDefs_prefix : Frac.program = frDefs ++ Frac.program.drop 4 := rfl

theorem fraction_ok : Frac.«Fraction».ok [Frac.«abs», Frac.«gcd»] = true := by decide

theorem denoteTop_frDefs (k : Nat) (rest : Program) : denoteTop k [] (frDefs ++ rest) = denoteTop k frMs rest := by
  simp only [frDefs, List.cons_append, List.nil_append, denoteTop, fraction_ok, ite_true]
  rfl

theorem fracNorm_le (n d : Int) :
    (fracNorm n d).1.natAbs ≤ n.natAbs ∧ (fracNorm n d).2.natAbs ≤ d.natAbs := by
  unfold fracNorm
  simp only
  have hg : (0 : Int) ≤ (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat) := by omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ hg, Int.fdiv_eq_ediv_of_nonneg _ hg]
  have h1 := Int.natAbs_ediv_le_natAbs (if d < 0 then -n else n)
    (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat)
  have h2 := Int.natAbs_ediv_le_natAbs (if d < 0 then -d else d)
    (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat)
  by_cases h : d < 0 <;> simp only [h, ite_true, ite_false, Int.natAbs_neg] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

/-- 分母は正（d ≠ 0 のとき）。 -/
theorem fracNorm_den_ne (n d : Int) (hd : d ≠ 0) : (fracNorm n d).2 ≠ 0 := by
  have := (fracNorm_spec n d hd).1.1; omega

/-- **`puts Fraction.new(n1, d1).add(Fraction.new(n2, d2)).show` は、約分した和 `fracAdd` を「分子/分母」で出力する**
（分母は 0 でない。Spinel モードでは |n1|, |d1|, |n2|, |d2| ≤ 2^31 - 1。結果が既約なことは `fracAdd_spec`）。 -/
theorem fraction_add_rb (m : IntMode) (n1 d1 n2 d2 : Int) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hm : m = .cruby ∨ (n1.natAbs ≤ 2147483647 ∧ d1.natAbs ≤ 2147483647 ∧ n2.natAbs ≤ 2147483647 ∧
      d2.natAbs ≤ 2147483647)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (frDefs ++ [.expr (.puts [.send (.send (.new "Fraction" [.int n1, .int d1]) "add"
        [.new "Fraction" [.int n2, .int d2]]) "show" []])]) =
        expectedLines [.str (showFrac (fracAdd (fracNorm n1 d1) (fracNorm n2 d2)))] := by
  refine putsProgram_correct m frDefs frMs _ _ denoteTop_frDefs rfl ⟨d1.natAbs * d2.natAbs + d1.natAbs + d2.natAbs + 6,
    fun k hk st => ?_⟩
  have hn1 : AbsFits m n1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hn2 : AbsFits m n2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd1' : AbsFits m d1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd2' : AbsFits m d2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have e1 := fraction_new n1 d1 hd1 { mode := m, fuel := k } hn1 hd1' k (by omega)
  have e2 := fraction_new n2 d2 hd2 { mode := m, fuel := k } hn2 hd2' k (by omega)
  simp only [denote_send_dispatch, denote_new_newObj, denoteArgs_cons, denoteArgs_nil, denote_int,
    evalLit_of_fits hn1.fits, evalLit_of_fits hn2.fits, evalLit_of_fits hd1'.fits, evalLit_of_fits hd2'.fits,
    liftE_ok, bindO_ok, e1, e2]
  obtain ⟨ha1, ha2⟩ := fracNorm_le n1 d1
  obtain ⟨hb1, hb2⟩ := fracNorm_le n2 d2
  have ha0 := fracNorm_den_ne n1 d1 hd1
  have hb0 := fracNorm_den_ne n2 d2 hd2
  generalize fracNorm n1 d1 = a at ha1 ha2 ha0 e1 ⊢
  generalize fracNorm n2 d2 = b at hb1 hb2 hb0 e2 ⊢
  have hfit : ∀ x : Int, x.natAbs ≤ 2147483647 → AbsFits m x := fun x hx => by
    rcases hm with h | h; exact .inl h; exact .inr (by omega)
  -- 途中の積と和の範囲（Spinel モード）
  have hB : ∀ x y : Int, x.natAbs ≤ 2147483647 → y.natAbs ≤ 2147483647 → (x * y).natAbs ≤ 4611686014132420609 :=
    fun x y hx hy => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
  have hfits : AbsFits m (a.1 * b.2) ∧ AbsFits m (b.1 * a.2) ∧ AbsFits m (a.1 * b.2 + b.1 * a.2) ∧
      AbsFits m (a.2 * b.2) := by
    rcases hm with h | ⟨h1, h2, h3, h4⟩
    · exact ⟨.inl h, .inl h, .inl h, .inl h⟩
    · have e1 := hB a.1 b.2 (by omega) (by omega)
      have e2 := hB b.1 a.2 (by omega) (by omega)
      have e3 := hB a.2 b.2 (by omega) (by omega)
      have e4 : (a.1 * b.2 + b.1 * a.2).natAbs ≤ (a.1 * b.2).natAbs + (b.1 * a.2).natAbs := Int.natAbs_add_le _ _
      exact ⟨.inr (by omega), .inr (by omega), .inr (by omega), .inr (by omega)⟩
  have hab : (a.2 * b.2).natAbs ≤ d1.natAbs * d2.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha2 hb2
  have hn1 : AbsFits m n1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hn2 : AbsFits m n2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd1' : AbsFits m d1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd2' : AbsFits m d2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have e3 := frac_add a b ha0 hb0 { mode := m, fuel := k } hfits.1 hfits.2.1 hfits.2.2.1 hfits.2.2.2 k (by omega)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have e4 := frac_show (fracAdd a b) k' { mode := m, fuel := k' + 2 }
  simp only [fracAdd] at e4
  simp only [e3, bindO_ok, e4, fracAdd]

end SpinelSem.Balas
