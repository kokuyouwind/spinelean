import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Stack
import SpinelSem.HeapLemmas

/-!
# tests/programs/stack.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Stack.Code.<メソッド名>`）と、
それが評価器と一致すること（`Stack.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Stack.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Stack

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/stack.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Stack.program =
      { stdout := "3\n6\n3\n2\n10\n10\n2\n1\ntrue\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階4: ヒープ・配列・ブロックを使う Ruby のプログラムの定理

`tests/programs/binary_search.rb`（二分探索）、`tests/programs/insertion_sort.rb`（その場で並べ替える挿入ソート）、
`tests/programs/stack.rb`（配列を中に持つスタックのクラス）を Ruby のまま書き、仕様をここで証明する。
流れは段階1〜3と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について仕様を示す。
ヒープは分離論理を使わず、番地と中身をそのまま書く（docs/decisions/2026-11-30-heap-array-block.md）。
-/

/-! ## スタック（stack.rb） -/

/-- stack.rb のメソッド表（クラス `Stack` のメソッド。`@size` を initialize の外で書き換えるので、ヒープに置くクラス）。 -/
def stMs : Methods := Stack.«Stack».toMethods

/-- スタックの表し方: 番地 `r` のオブジェクトの `@items` が番地 `b` の整数の配列 `xs`、`@size` がその長さ。 -/
def StackAt (h : Heap) (r b : Nat) (xs : List Int) : Prop :=
  ∃ fs, fieldsGet h r = some fs ∧ Env.lookup fs "@items" = .ref "Array" b ∧ Env.lookup fs "@size" = .int xs.length ∧
    arrGet h b = some (ints xs)

/-- `push(x)` は、スタックを `xs ++ [x]` にして自分自身を返す。ほかの番地は変えない。 -/
theorem stack_push (r b k : Nat) (xs : List Int) (x : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table stMs (k + 1) (methodKey "Stack" "push") [.ref "Stack" r, .int x] c st = (.ok (.ref "Stack" r), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap r b (xs ++ [x]) ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ r → q ≠ b → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hbr := fieldsGet_arrGet_ne hf ha
  have hadd : Fits c.mode ((xs.length : Int) + 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  let H : Heap := (st.heap.set b (.arr (ints xs ++ [.int x]))).set r (.fields (Env.set fs "@size" (.int ((xs.length : Int) + 1))))
  refine ⟨{ st with heap := H },
    table_call (m := { name := methodKey "Stack" "push", params := [selfKey, "x"], body := Stack.Stack.«push».body })
      (st2 := { env := [(selfKey, .ref "Stack" r), ("x", .int x)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H], ?_⟩
  · rw [Stack.Code.Stack.«push_eq»]
    have hf2 : fieldsGet (st.heap.set b (.arr (ints xs ++ [.int x]))) r = some fs := by rw [fieldsGet_set_ne hbr]; exact hf
    have hr : curRef [("self", .ref "Stack" r), ("x", .int x)] = some r := rfl
    simp [Stack.Code.Stack.«push», rubym, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons, selfKey, hf, hf2, hi, hsz,
      dispatch_array, arr_push_run (h := ha), selfVal, evalSelf, liftE, St.setHeap, H, evalBinOp_add hadd, lit_run hc1]
  · have hbl := arrGet_lt ha
    have hrl := fieldsGet_lt hf
    refine ⟨Env.set fs "@size" (.int ((xs.length : Int) + 1)), fieldsGet_set_self (by simpa using hrl) _,
      by rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hi, by simp [Env.lookup_set_self], ?_⟩
    show arrGet H b = _
    simp only [H]
    rw [arrGet_set_ne (Ne.symm hbr), arrGet_set_self hbl]
    simp [ints]
  · intro q hqr hqb
    simp [H, List.getElem?_set, Ne.symm hqr, Ne.symm hqb]
/-- 空のスタックの `pop` は nil を返し、何も変えない。 -/
theorem stack_pop_nil (r b k : Nat) (c : Ctx) (st : St) (hS : StackAt st.heap r b []) :
    table stMs (k + 1) (methodKey "Stack" "pop") [.ref "Stack" r] c st = (.ok .nil, st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "pop", params := [selfKey], body := Stack.Stack.«pop».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«pop_eq»]
  simp [Stack.Code.Stack.«pop», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz, lit_run hc0, evalBinOp_eq]

/-- 空でないスタック `ys ++ [v]` の `pop` は `v` を返し、スタックを `ys` にする。ほかの番地は変えない。 -/
theorem stack_pop (r b k : Nat) (ys : List Int) (v : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b (ys ++ [v]))
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table stMs (k + 1) (methodKey "Stack" "pop") [.ref "Stack" r] c st = (.ok (.int v), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap r b ys ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ r → q ≠ b → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hbr := fieldsGet_arrGet_ne hf ha
  have hbl := arrGet_lt ha
  have hrl := fieldsGet_lt hf
  have hsub : Fits c.mode (((ys ++ [v]).length : Int) - 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by simp <;> omega, by simp <;> omega⟩)
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  let fs' := Env.set fs "@size" (.int (ys.length : Int))
  let H : Heap := (st.heap.set r (.fields fs')).set b (.arr (ints ys))
  have ha2 : arrGet (st.heap.set r (.fields fs')) b = some (ints ys ++ [.int v]) := by
    rw [arrGet_set_ne hbr.symm, ha]; simp [ints]
  refine ⟨{ st with heap := H },
    table_call (m := { name := methodKey "Stack" "pop", params := [selfKey], body := Stack.Stack.«pop».body })
      (st2 := { env := [(selfKey, .ref "Stack" r)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H], ?_⟩
  · rw [Stack.Code.Stack.«pop_eq»]
    have hne : ¬ (((ys ++ [v]).length : Int) = 0) := by simp <;> omega
    simp only [Stack.Code.Stack.«pop», rubym, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons, selfKey, hf, hsz,
      lit_run hc0, lit_run hc1, evalBinOp_eq, hne, decide_false, truthy_bool, Bool.false_eq_true, ite_false,
      evalBinOp_sub hsub, St.setHeap, ite_true, ite_true]
    simp [fieldsGet_set_self hrl, fs', Env.lookup_set_of_ne _ _ (show "@items" ≠ "@size" by decide), hi, dispatch_array,
      St.setHeap, H]
    exact arr_pop_run_snoc rfl ha2
  · refine ⟨fs', ?_, by simp [fs', Env.lookup_set_of_ne _ _ (show "@items" ≠ "@size" by decide), hi],
      by simp [fs', Env.lookup_set_self], ?_⟩
    · show fieldsGet H r = _
      simp only [H]; rw [fieldsGet_set_ne hbr, fieldsGet_set_self hrl]
    · show arrGet H b = _
      simp only [H]; exact arrGet_set_self (by simpa using hbl) _
  · intro q hqr hqb
    simp [H, List.getElem?_set, Ne.symm hqr, Ne.symm hqb]

/-- 空のスタックの `peek` は nil。 -/
theorem stack_peek_nil (r b k : Nat) (c : Ctx) (st : St) (hS : StackAt st.heap r b []) :
    table stMs (k + 1) (methodKey "Stack" "peek") [.ref "Stack" r] c st = (.ok .nil, st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "peek", params := [selfKey], body := Stack.Stack.«peek».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«peek_eq»]
  simp [Stack.Code.Stack.«peek», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz, lit_run hc0, evalBinOp_eq]

/-- 空でないスタック `ys ++ [v]` の `peek` は `v` を返し、何も変えない。 -/
theorem stack_peek (r b k : Nat) (ys : List Int) (v : Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b (ys ++ [v]))
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    table stMs (k + 1) (methodKey "Stack" "peek") [.ref "Stack" r] c st = (.ok (.int v), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hsub : Fits c.mode (((ys ++ [v]).length : Int) - 1) :=
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by simp <;> omega, by simp <;> omega⟩)
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  have hne : ¬ (((ys ++ [v]).length : Int) = 0) := by simp <;> omega
  have hidx : arrIndex (ints (ys ++ [v])) (ys.length : Int) = .int v := by
    rw [arrIndex_ints _ (by simp)]
    simp
  refine table_call_pure (m := { name := methodKey "Stack" "peek", params := [selfKey], body := Stack.Stack.«peek».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«peek_eq»]
  simp only [Stack.Code.Stack.«peek», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz,
    lit_run hc0, lit_run hc1, evalBinOp_eq, hne, decide_false, truthy_bool, Bool.false_eq_true, ite_false,
    evalBinOp_sub hsub, ite_true, ite_true]
  simp [hi, dispatch_array]
  rw [← hidx]; exact arr_index_run (st := { env := [("self", .ref "Stack" r)], out := st.out, heap := st.heap, frames := st.frames }) rfl ha _

/-- `empty?` は、スタックが空かどうか。何も変えない。 -/
theorem stack_empty (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs) :
    table stMs (k + 1) (methodKey "Stack" "empty?") [.ref "Stack" r] c st = (.ok (.bool xs.isEmpty), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "empty?", params := [selfKey], body := Stack.Stack.«empty?».body })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«empty?_eq»]
  cases xs <;> simp [Stack.Code.Stack.«empty?», rubym, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hsz,
    lit_run hc0, evalBinOp_eq] <;> omega

/-- `size`（`attr_reader`）は、スタックの長さ。何も変えない。 -/
theorem stack_size (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs) :
    table stMs (k + 1) (methodKey "Stack" "size") [.ref "Stack" r] c st = (.ok (.int xs.length), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hr : curRef [("self", .ref "Stack" r)] = some r := rfl
  refine table_call_pure (m := { name := methodKey "Stack" "size", params := [selfKey], body := .ivar "@size" })
    { st with env := [(selfKey, .ref "Stack" r)] } rfl rfl ?_ rfl
  simp [denote, ivar, ivarO, hr, selfKey, hf, hsz]

theorem sum_take_succ' (xs : List Int) {i : Nat} (hi : i < xs.length) : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append, List.sum_singleton]

/-- `sum` は、スタックの要素の和（`each` のブロックで足す）。何も変えない。
途中の和が Integer の範囲に収まり、繰り返しの上限が長さより大きいこと。 -/
theorem stack_sum (r b k : Nat) (xs : List Int) (c : Ctx) (st : St) (hS : StackAt st.heap r b xs)
    (hm : ∀ i, Fits c.mode (xs.take i).sum) (hfuel : xs.length < c.fuel) :
    table stMs (k + 1) (methodKey "Stack" "sum") [.ref "Stack" r] c st = (.ok (.int xs.sum), st) := by
  obtain ⟨fs, hf, hi, hsz, ha⟩ := hS
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("t", .int 0), ("self", .ref "Stack" r)] = some r := rfl
  let S : Nat → St := fun i => { env := [("t", .int (xs.take i).sum), ("self", .ref "Stack" r)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table stMs k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      have hadd : Fits c.mode ((xs.take i).sum + xs[i]) := by have := hm (i + 1); rwa [sum_take_succ' xs hi] at this
      refine ⟨.int ((xs.take i).sum + xs[i]), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, evalBinOp_add hadd,
        sum_take_succ' xs hi]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := { name := methodKey "Stack" "sum", params := [selfKey], body := Stack.Stack.«sum».body })
    (S xs.length) rfl rfl ?_ rfl
  rw [Stack.Code.Stack.«sum_eq»]
  have h0 : ({ st with env := [(selfKey, .ref "Stack" r)] } : St).env.set "t" (.int 0) = (S 0).env := by
    simp [S, Env.set, selfKey]
  simp only [Stack.Code.Stack.«sum», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ env := Env.set ([selfKey].zip [Value.ref "Stack" r]) "t" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St)
      = S 0 := by simp [S, Env.set, selfKey]
  have hI : ivar "@items" c (S 0) = (.ok (.ref "Array" b), S 0) := by
    rw [← hi]; exact ivarO_ref (st := S 0) (r := r) rfl hf "@items"
  rw [hs0, hI, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- `Stack.new`: 新しい番地 `n`（ヒープの末尾）に空のスタックを作る。中の配列は番地 `n + 1`。それまでの番地は変えない。 -/
theorem stack_new (k : Nat) (c : Ctx) (st : St) :
    ∃ st', table stMs (k + 1) (ctorName "Stack") [.obj "Stack" []] c st = (.ok (.ref "Stack" st.heap.length), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ StackAt st'.heap st.heap.length (st.heap.length + 1) [] ∧
      st'.heap.length = st.heap.length + 2 ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let n := st.heap.length
  let fs : List (String × Value) := [("@size", .int 0), ("@items", .ref "Array" (n + 1))]
  let H : Heap := st.heap ++ [.fields fs, .arr []]
  have hr : curRef [("%ctor", .ref "Stack" n)] = some n := rfl
  refine ⟨{ st with heap := H },
    table_call (m := (ClassMember.defn Stack.Stack.«initialize»).toMethod "Stack" |>.allocFirst "Stack")
      (st2 := { env := [("%ctor", .ref "Stack" n)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, rfl, rfl, ?_, by simp [H, n], ?_⟩
  · simp [MethodDef.allocFirst, ClassMember.toMethod, ctorName, methodKey, denote, denoteArgs, Stack.Stack.«initialize», rubym, ctorKey, dispatch, dispatchO, allocName, allocO, arrLit,
      ivarSet, ivarSetO, hr, Env.set, Env.lookup_cons, fieldsGet, St.setHeap, H, fs, n]
  · refine ⟨fs, by simp [fieldsGet, H, n], by simp [fs, n, Env.lookup_cons], by simp [fs, Env.lookup_cons], ?_⟩
    simp [arrGet, H, n, ints, List.getElem?_append_right]
  · intro q hq
    simp [H, List.getElem?_append_left hq]

end SpinelSem.Specs.Stack
