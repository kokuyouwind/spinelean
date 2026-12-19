import SpinelSem.StructLemmas
import SpinelSem.ObjectLemmas

/-!
# Data（と Struct）のオブジェクトを作る仕様の証明の補題

docs/decisions/2026-12-02-data-module.md。`C = Data.define(:x, ...)` と `C = Struct.new(:x, ...)` の `C.new(v₁, ...)` は、
意味論では `C#initialize(%ctor, x₁, ...)`（`dataMethods`・`structMethods` の先頭）を呼ぶ。本体は、作りかけのオブジェクトを
ヒープに移してから（`%ctor = %ctor.%alloc`）、メンバーごとに `@x = x` を実行し、`%ctor` を返す。

- `recordCtorBody xs`: その本体の式
- `ivar_chain_run`: `@x₁ = x₁; ...; %ctor` の部分の結果（ヒープの番地 a のフィールドに、引数の値を順に書く）
- `record_new_call`: `C.new(vs)` は、ヒープの末尾に新しいオブジェクトを置いてその参照を返す。フィールドは
  `recordFields xs vs`（メンバー x ごとに `@x` に引数の値）。出力とローカル変数は変えない
-/

namespace SpinelSem

variable {c : Ctx}

/-- `@x₁ = x₁; ...; %ctor`。 -/
def ivarChain (xs : List String) : Expr := xs.foldr (fun x b => .seq (.ivarSet ("@" ++ x) (.var x)) b) (.var ctorKey)

/-- Data・Struct の initialize の本体（`dataMethods`・`structMethods` と同じ式）。 -/
def recordCtorBody (xs : List String) : Expr :=
  .seq (.assign ctorKey (.send (.var ctorKey) allocName [])) (ivarChain xs)

/-- メンバー `xs` に値 `vs` を渡して作ったオブジェクトのフィールド（前から順に `@x` に書く）。 -/
def recordFields (xs : List String) (vs : List Value) : List (String × Value) :=
  xs.foldl (fun fs x => Env.ivarUpd fs ("@" ++ x) (Env.lookup (xs.zip vs) x)) []

theorem ivar_chain_hasProcRet (xs : List String) : (ivarChain xs).hasProcRet = false := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    simp only [ivarChain, List.foldr_cons] at ih ⊢
    simp [Expr.hasProcRet, ih]

theorem recordCtorBody_hasProcRet (xs : List String) : (recordCtorBody xs).hasProcRet = false := by
  simp [recordCtorBody, Expr.hasProcRet, Expr.hasProcRetList, ivar_chain_hasProcRet]

theorem heap_set_of_fieldsGet {h : Heap} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet h a = some fs) :
    h.set a (.fields fs) = h := by
  unfold fieldsGet at hg
  split at hg
  · rename_i heq
    apply List.ext_getElem? ; intro i
    rw [List.getElem?_set]
    split
    · subst_vars
      have : i < h.length := by
        rcases Nat.lt_or_ge i h.length with hl | hl
        · exact hl
        · rw [List.getElem?_eq_none hl] at heq; cases heq
      simp only [this, ite_true]
      cases hg; exact heq.symm
    · rfl
  · cases hg

/-- `@x₁ = x₁; ...; %ctor`: いまのオブジェクト（番地 a）のフィールドに、ローカル変数の値を前から順に書き、`%ctor` を返す。 -/
theorem ivar_chain_run (call : Callee) {a : Nat} {cls : String} (xs : List String) :
    ∀ (S : St) (fs : List (String × Value)), S.env.lookup ctorKey = .ref cls a → fieldsGet S.heap a = some fs →
      denote call (ivarChain xs) c S =
        (.ok (.ref cls a), { S with heap := S.heap.set a (.fields (xs.foldl (fun fs x =>
          Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)) fs)) }) := by
  induction xs with
  | nil =>
    intro S fs hk hg
    simp only [ivarChain, List.foldr_nil, List.foldl_nil, heap_set_of_fieldsGet hg]
    show ((Except.ok (S.env.lookup ctorKey), S) : Outcome Value) = _
    rw [hk]
  | cons x r ih =>
    intro S fs hk hg
    have hr : curRef S.env = some a := by
      unfold curRef
      unfold Env.lookup at hk
      split at hk <;> simp_all
    have h1 : denote call (.ivarSet ("@" ++ x) (.var x)) c S =
        (.ok (S.env.lookup x), S.setHeap a (.fields (Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)))) := by
      show ivarSetO S ("@" ++ x) (S.env.lookup x) = _
      exact ivarSetO_ref hr hg _ _
    have hlt : a < S.heap.length := fieldsGet_lt hg
    have hg' : fieldsGet (S.setHeap a (.fields (Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)))).heap a =
        some (Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)) := by
      simp only [St.setHeap]; exact fieldsGet_set_self hlt _
    have h2 := ih (S.setHeap a (.fields (Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)))) _ hk hg'
    show bindO (denote call (.ivarSet ("@" ++ x) (.var x)) c S) (fun _ st' => denote call (ivarChain r) c st') = _
    rw [h1]
    simp only [bindO]
    rw [h2]
    simp [St.setHeap, List.set_set]

/-- **`C.new(vs)` の仕様**（Data・Struct）: ヒープの末尾にフィールド `recordFields xs vs` のオブジェクトを置き、その参照を返す。
出力・ローカル変数・ほかの番地は変えない。 -/
theorem record_new_call {ms : Methods} {k : Nat} {cls : String} {m : MethodDef} {xs : List String} {vs : List Value}
    {st : St} (hf : ms.find? (ctorName cls) = some m) (hp : m.params = ctorKey :: xs) (hb : m.body = recordCtorBody xs)
    (hl : xs.length = vs.length) (hk : ctorKey ∉ xs) (hrest : m.rest = none := by no_rest) :
    newObj (table ms (k + 1)) cls vs c st =
      (.ok (.ref cls st.heap.length), { st with heap := st.heap ++ [.fields (recordFields xs vs)] }) := by
  unfold newObj
  obtain ⟨S, hS⟩ : ∃ S : St,
      S = { st with env := (ctorKey, .ref cls st.heap.length) :: xs.zip vs, heap := st.heap ++ [.fields []] } :=
    ⟨_, rfl⟩
  have hSk : S.env.lookup ctorKey = .ref cls st.heap.length := by
    rw [hS]; simp [Env.lookup, List.lookup]
  have hSg : fieldsGet S.heap st.heap.length = some [] := by
    rw [hS]; simp [fieldsGet]
  have hlook : ∀ x ∈ xs, S.env.lookup x = Env.lookup (xs.zip vs) x := by
    intro x hx
    have hne : x ≠ ctorKey := fun h => hk (h ▸ hx)
    rw [hS]
    simp only [Env.lookup, List.lookup]
    have : (x == ctorKey) = false := by simp [hne]
    rw [this]
  have hfold : ∀ (ys : List String), (∀ y ∈ ys, y ∈ xs) → ∀ fs : List (String × Value),
      ys.foldl (fun fs x => Env.ivarUpd fs ("@" ++ x) (S.env.lookup x)) fs =
        ys.foldl (fun fs x => Env.ivarUpd fs ("@" ++ x) (Env.lookup (xs.zip vs) x)) fs := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y r ih =>
      intro hy fs
      simp only [List.foldl_cons]
      rw [hlook y (hy y (by simp))]
      exact ih (fun z hz => hy z (by simp [hz])) _
  have hassign : denote (table ms k) (.assign ctorKey (.send (.var ctorKey) allocName [])) c
      { st with env := m.params.zip (.obj cls [] :: vs) } = (.ok (.ref cls st.heap.length), S) := by
    rw [hp, hS]
    simp only [List.zip_cons_cons]
    have hd : ∀ S0 : St, dispatch (table ms k) (.obj cls []) allocName [] c S0 =
        (.ok (.ref cls S0.heap.length), { S0 with heap := S0.heap ++ [.fields []] }) := by
      intro S0; simp [dispatch, dispatchO, allocO]
    simp only [denote, denoteArgs, RubyM.bind_run, var_run, RubyM.pure_run, bindO, Env.lookup, List.lookup, BEq.rfl,
      hd, assign_run]
    simp only [Env.set, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, St.mk.injEq, Prod.mk.injEq,
      true_and, and_true, List.cons.injEq]
    rw [List.filter_eq_self]
    intro p hp'
    have := List.of_mem_zip hp'
    simp only [bne_iff_ne, ne_eq]
    intro h; exact hk (h ▸ this.1)
  rw [table_call (st2 := { S with heap := S.heap.set st.heap.length (.fields (recordFields xs vs)) }) hf
      (by simp [hp, hl]) ?_ (by rw [hb]; exact recordCtorBody_hasProcRet xs)]
  · congr 1
    rw [hS]; simp
  · rw [hb]
    show bindO (denote (table ms k) (.assign ctorKey (.send (.var ctorKey) allocName [])) c _) (fun _ st' => _) = _
    rw [hassign]
    simp only [bindO]
    rw [ivar_chain_run _ xs S [] hSk hSg, recordFields, hfold xs (fun _ h => h)]

end SpinelSem
