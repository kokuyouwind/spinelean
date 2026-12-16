import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Observable
import SpinelSem.RestLemmas

/-!
# tests/programs/observable.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Observable.Code.<メソッド名>`）と、
それが評価器と一致すること（`Observable.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Observable.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Observable

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/observable.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Observable.program =
      { stdout := "0\n:update\n1\n2\n[[\"w1\", [\"test\", 123]], [\"w1\", [42]], [\"w2\", [42]], [\"w1\", []], [\"w2\", []]]\n\":update\"\n[\"w2\", [:cats]]\n3\n3\n[[\"w2\", [7]], [\"w1\", :deliver, 7]]\n:deliver\n2\nfalse\ntrue\n[[\"w2\", :deliver, 2], [\"w1\", :deliver, 2]]\n0\n10\n\"observer does not respond to `missing'\"\nfalse\n[\"price 12\", \"price 9\"]\nfalse\ntrue\ntrue\nfalse\nfalse\nnil\n2\nfalse\nfalse\n\"price 1\"\n20\n\"price 20\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`Observable`（Spinel の packages/observer）の仕様。観測する側はヒープに置いたオブジェクト（`.ref C a`）で、
Hash `@observer_peers` のキーとして同一性で比べる。

- `notify_unchanged`: changed でなければ、`notify_observers` は誰にも通知せず nil を返す
- `notify_changed`: changed なら、`@observer_peers` の組の順に、観測する側のメソッドを1回ずつ呼び（`Notified`）、
  `@observer_state` を false に戻して false を返す
- `add_observer_new`: 新しい観測する側を登録すると、組の末尾に足す（だから通知は登録した順）
- `prog_tables`: このファイルのクラス（`Ticker`・`Watcher`・`Stock`・`Log`）は、上の定理のメソッド表の前提を満たす
-/

/-- `include Observable` したクラス `T` の `notify_observers` のメソッド表の項目。 -/
def notifyM (T : String) : MethodDef :=
  { name := methodKey T "notify_observers", params := [selfKey], body := Observable.Observable.«notify_observers».body,
    rest := some "arg" }

theorem notifyM_eq (T : String) : ClassMember.toMethod T (.defn Observable.Observable.«notify_observers») = notifyM T := by
  simp [ClassMember.toMethod, notifyM, Observable.Observable.«notify_observers»]

/-- **changed でなければ通知しない**: `@observer_state` が偽（代入していない・nil・false）なら、`notify_observers(*xs)` は
観測する側を1つも呼ばずに nil を返す。状態は、引数をまとめた配列（`*arg`）がヒープの末尾に増えるだけ。 -/
theorem notify_unchanged (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs : List (String × Value))
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = false) :
    table ms (k + 2) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok .nil, { st with heap := st.heap ++ [.arr xs] }) := by
  let S0 : St :=
    { env := [(selfKey, .ref T o), ("arg", .ref "Array" st.heap.length)], out := st.out,
      heap := st.heap ++ [.arr xs], frames := st.frames }
  have hk0 : hashObjKeyOk (st.heap ++ [.arr xs]) T = true := by
    rw [hashObjKeyOk_append (by simp [HeapObj.noMark])]; exact hk
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hf0 : fieldsGet (st.heap ++ [.arr xs]) o = some fs := fieldsGet_append_list hfs _
  have hid : ∀ (x : String) (s : St), s.heap = st.heap ++ [.arr xs] →
      table ms (k + 1) (methodKey T "%ivar_defined") [.ref T o, .str x] c s =
        (.ok (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil), s) := by
    intro x s hs; exact table_ivar_defined hiv (hs ▸ hk0) (hs ▸ hf0)
  have hdp : ∀ (f : String) (vs : List Value) (s : St), (f = "initialize") = False → (f = allocName) = False →
      dispatch (table ms (k + 1)) (.ref T o) f vs c s = table ms (k + 1) (methodKey T f) (.ref T o :: vs) c s :=
    fun f vs s hf ha => dispatch_ref (st := s) _ o h1 h2 hf vs h3 ha h4
  have hrd : ∀ (x : String), ivar x c S0 = (.ok (Env.lookup fs x), S0) := by
    intro x
    simp [ivar, ivarO, curRef, S0, selfKey, ctorKey, hf0, List.lookup]
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by
    simp [selfVal, evalSelf, S0, selfKey, liftE, List.lookup]
  have hid0 : ∀ x, dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str x] c S0 =
      (.ok (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil), S0) := by
    intro x; rw [hdp _ _ _ (by simp) (by simp [allocName])]; exact hid x S0 rfl
  have hsl1 : strLit "@observer_state" c S0 = (.ok (.str "@observer_state"), S0) := strLit_run (by decide)
  have hb : denote (table ms (k + 1)) (notifyM T).body c S0 = (.ok .nil, S0) := by
    rw [show (notifyM T).body = Observable.Observable.«notify_observers».body from rfl,
      Observable.Code.Observable.«notify_observers_eq»]
    simp only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0]
    by_cases hd : (fs.any fun p => p.fst == "@observer_state") = true
    · simp [hd, hrd, hst]
    · simp [hd]
  have h := table_call_rest (k := k + 1) (r := "arg") (vs := .ref T o :: xs) hms rfl (by simp [notifyM]) hb (by rfl)
  rw [h]

/-- 観測する側を登録した順に1回ずつ呼ぶ: Hash `@observer_peers`（番地 `p`）の組 `ps`（観測する側のオブジェクトと、呼ぶメソッドの
名前の Symbol）の前から順に、組 `(o, :f)` ごとに `o.f(*xs)` を1回呼ぶと、ヒープと出力が `h` から `h'` になる。
呼ばれる側は Hash と引数の配列（番地 `A`）を書き換えない。呼ぶメソッドは `o` のクラスの表にある（`%` を含まない、
initialize でない名前）。 -/
inductive Notified (ms : Methods) (k : Nat) (c : Ctx) (p A : Nat) (xs : List Value) :
    List (Value × Value) → Heap × List String → Heap × List String → Prop
  | nil (h : Heap × List String) : Notified ms k c p A xs [] h h
  | cons {C f : String} {a : Nat} {d : MethodDef} {v : Value} {ps : List (Value × Value)} {h h1 h2 : Heap × List String} :
      hashObjKeyOk h.1 C = true → notTaken ms (methodKey C "%splat") = true → '%' ∉ f.toList → f ≠ "initialize" →
      ms.find? (methodKey C f) = some d →
      (∀ s : St, s.heap = h.1 → s.out = h.2 →
        table ms k (methodKey C f) (.ref C a :: xs) c s = (.ok v, { s with heap := h1.1, out := h1.2 })) →
      hashGet h1.1 p = hashGet h.1 p → arrGet h1.1 A = arrGet h.1 A →
      Notified ms k c p A xs ps h1 h2 → Notified ms k c p A xs ((.ref C a, .sym f) :: ps) h h2

/-- インスタンス変数の表で真の値を持つ名前は、表にある（`defined?(@x)` が真）。 -/
theorem lookup_truthy_any {fs : List (String × Value)} {x : String} (h : (Env.lookup fs x).truthy = true) :
    (fs.any fun p => p.1 == x) = true := by
  induction fs with
  | nil => simp [Env.lookup, Value.truthy] at h
  | cons q fs ih =>
    by_cases hq : q.1 = x
    · simp [hq]
    · have hb : (x == q.1) = false := by simp [Ne.symm hq]
      have : Env.lookup (q :: fs) x = Env.lookup fs x := by simp only [Env.lookup, List.lookup, hb]
      rw [this] at h
      simp [ih h]

/-- **changed なら、登録した順に1回ずつ通知する**: `@observer_state` が真で、`@observer_peers` が Hash（組 `es`）なら、
`notify_observers(*xs)` は `es` の前から順に、組 `(o, :f)` ごとに `o.f(*xs)` を1回ずつ呼び（`Notified`）、
`@observer_state` を false にして false を返す。呼ばれる側が見るヒープは、引数の配列（番地 `st.heap.length`）を足し、
繰り返しの間の印として Hash の `each` の数を1つ増やしたもの。終わると `each` の数は元に戻る。
出力は呼ばれた側が出したものだけ。 -/
theorem notify_changed (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fs' : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (m : Nat)
    (H' : Heap) (O' : List String)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd m)) (hfuel : es.length < c.fuel)
    (hN : Notified ms (k + 1) c p st.heap.length xs es
      (((st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1))), st.out) (H', O'))
    (hfo : fieldsGet H' o = some fs') :
    table ms (k + 2) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok (.bool false),
        { st with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.set fs' "@observer_state" (.bool false)))
                  out := O' }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref T o), ("arg", .ref "Array" L)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.arr xs], frames := st.frames }
  have hk0 : hashObjKeyOk (st.heap ++ [.arr xs]) T = true := by
    rw [hashObjKeyOk_append (by simp [HeapObj.noMark])]; exact hk
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hf0 : fieldsGet (st.heap ++ [.arr xs]) o = some fs := fieldsGet_append_list hfs _
  have hdp : ∀ (f : String) (vs : List Value) (s : St), (f = "initialize") = False → (f = allocName) = False →
      dispatch (table ms (k + 1)) (.ref T o) f vs c s = table ms (k + 1) (methodKey T f) (.ref T o :: vs) c s :=
    fun f vs s hf ha => dispatch_ref (st := s) _ o h1 h2 hf vs h3 ha h4
  have hrd : ∀ (x : String), ivar x c S0 = (.ok (Env.lookup fs x), S0) := by
    intro x
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, hf0, List.lookup]
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by
    simp [selfVal, evalSelf, S0, E0, selfKey, liftE, List.lookup]
  have hid0 : ∀ x, dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str x] c S0 =
      (.ok (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil), S0) := by
    intro x; rw [hdp _ _ _ (by simp) (by simp [allocName])]; exact table_ivar_defined hiv hk0 hf0
  have hsl1 : strLit "@observer_state" c S0 = (.ok (.str "@observer_state"), S0) := strLit_run (by decide)
  have hsl2 : strLit "@observer_peers" c S0 = (.ok (.str "@observer_peers"), S0) := strLit_run (by decide)
  have htr1 : (Value.str "instance-variable").truthy = true := rfl
  have hd1 := lookup_truthy_any hst
  have hd2 : (fs.any fun p => p.1 == "@observer_peers") = true := lookup_truthy_any (by simp [hpe, Value.truthy])
  -- Hash の繰り返し
  have hpl : p < st.heap.length := (List.getElem?_eq_some_iff.1 hp).1
  have hp0 : S0.heap[p]? = some (.hash es dd m) := by
    simp [S0, List.getElem?_append_left hpl, hp]
  let blk : Block := blockM ["k", "v"] ["k", "v"] (do
    dispatch (table ms (k + 1)) (← var "k") "%splat" [← var "v", ← var "arg"])
  let I : Nat → St → Prop := fun i s => s.env = E0 ∧ s.frames = st.frames ∧
    Notified ms (k + 1) c p L xs (es.drop i) (s.heap, s.out) (H', O') ∧
    hashGet s.heap p = some (es, dd, m + 1) ∧ arrGet s.heap L = some xs
  have hstep : ∀ i (hi : i < es.length) s, I i s → ∃ v s', blk.run [es[i].1, es[i].2] c s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s hI
    obtain ⟨hse, hsfr, hsN, hsg, hsa⟩ := hI
    rw [List.drop_eq_getElem_cons hi] at hsN
    generalize hei : es[i] = e at hsN ⊢
    generalize hhs : (s.heap, s.out) = hs at hsN
    cases hsN with
    | @cons C f a d v ps h h1 h2 hko hnt hpc hin hfd hcall hgp hga hrest =>
    subst hhs
    obtain ⟨c1, c2, c3, c4⟩ := objKey_ne hko
    let s1 : St := { s with env := ("v", .sym f) :: ("k", .ref C a) :: E0 }
    have hsp : table ms (k + 1) (methodKey C "%splat") [.ref C a, .sym f, .ref "Array" L] c s1 =
        (.ok v, { s1 with heap := h1.1, out := h1.2 }) := by
      rw [table_splat' (st := s1) hnt hko hpc hin hfd hsa]
      exact hcall s1 rfl rfl
    have hdsp : dispatch (table ms (k + 1)) (.ref C a) "%splat" [.sym f, .ref "Array" L] c s1 =
        (.ok v, { s1 with heap := h1.1, out := h1.2 }) := by
      rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]; exact hsp
    refine ⟨v, { s with heap := h1.1, out := h1.2 }, ?_, ?_⟩
    · simp only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, hse, E0, selfKey, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp only [s1, E0, selfKey] at hdsp
      rw [hdsp]
      simp [handleO, excO, restoreVars, List.lookup]
    · refine ⟨hse, hsfr, hrest, ?_, ?_⟩
      · simpa [hgp] using hsg
      · simpa [hga] using hsa
  have hE := each_hash_inv (mode := c.mode) (blk := fun ws s => blk.run ws c s) (bound := c.fuel) (st := S0) I
    (hashGet_of_eq hp0) (fun i s hs => hs.2.2.2.1) hstep hfuel (by
      have hpl' : p < (st.heap ++ [HeapObj.arr xs]).length := by simp; omega
      have hset : (hashIterSet (· + 1) p S0).heap = (st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1)) := by
        simp [hashIterSet, hp0, St.setHeap, S0]
      refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0], ?_, ?_, ?_⟩
      · rw [hset]; simpa [hashIterSet, hp0, St.setHeap, S0] using hN
      · rw [hset, hashGet, List.getElem?_set_self hpl']
      · rw [hset]; simp [arrGet, L, show p ≠ st.heap.length by omega])
  obtain ⟨s', hE1, hE2⟩ := hE
  obtain ⟨he', hfr', hN', hg', -⟩ := hE2
  rw [List.drop_length] at hN'
  have hHO : (s'.heap, s'.out) = (H', O') := by cases hN'; rfl
  simp only [Prod.mk.injEq] at hHO
  obtain ⟨hH, hO⟩ := hHO
  have hsend : sendBlock (table ms (k + 1)) (.ref "Hash" p) "each" [] blk c S0 =
      (.ok (.ref "Hash" p), hashIterSet (· - 1) p s') := by
    rw [sendBlock_hash]; exact hE1
  simp only [blk] at hsend
  -- 最後の `@observer_state = false`
  have hpH : H'[p]? = some (.hash es dd (m + 1)) := by
    rw [← hH]; simp only [hashGet] at hg'; split at hg' <;> simp_all
  have hop : o ≠ p := by
    intro hop; subst hop; simp [fieldsGet, hpH] at hfo
  have hfin : ivarSet "@observer_state" (.bool false) c (hashIterSet (· - 1) p s') =
      (.ok (.bool false), { s' with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.set fs' "@observer_state" (.bool false))) }) := by
    have hcr : curRef (hashIterSet (· - 1) p s').env = some o := by
      simp [hashIterSet, hH, hpH, St.setHeap, he', E0, curRef, selfKey, ctorKey, List.lookup]
    have hfg : fieldsGet (hashIterSet (· - 1) p s').heap o = some fs' := by
      simp [hashIterSet, hH, hpH, St.setHeap, fieldsGet, Ne.symm hop]
      simpa [fieldsGet] using hfo
    simp only [ivarSet, ivarSetO, hcr, hfg]
    simp [hashIterSet, hH, hpH, St.setHeap]
  have hb : denote (table ms (k + 1)) (notifyM T).body c S0 = (.ok (.bool false),
      { s' with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.set fs' "@observer_state" (.bool false))) }) := by
    rw [show (notifyM T).body = Observable.Observable.«notify_observers».body from rfl,
      Observable.Code.Observable.«notify_observers_eq»]
    simp only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0,
      hd1, ite_true, hrd, htr1]
    simp only [hst, ite_true, RubyM.bind_run, hsf, hsl2, bindO_ok, hid0, hd2, htr1, hrd, hpe, hsend, hfin]
    done
  have h := table_call_rest (k := k + 1) (r := "arg") (vs := .ref T o :: xs) hms rfl (by simp [notifyM]) hb (by rfl)
  rw [h]
  cases st; simp [hO]


/-- `include Observable` したクラス `T` の `add_observer` のメソッド表の項目。 -/
def addM (T : String) : MethodDef :=
  { name := methodKey T "add_observer", params := [selfKey, "observer", "func"],
    body := Observable.Observable.«add_observer».body, defaults := [.sym "update"] }

theorem addM_eq (T : String) : ClassMember.toMethod T (.defn Observable.Observable.«add_observer») = addM T := by
  simp [ClassMember.toMethod, addM, Observable.Observable.«add_observer»]

/-- **登録は末尾に足す**: `@observer_peers` が Hash（組 `es`、繰り返しの途中でない）で、`o` がまだ登録されておらず、
`o` のクラスがメソッド `f` を持つなら、`add_observer(o, :f)` は組 `(o, :f)` を `es` の末尾に足して `:f` を返す。
`notify_changed` と合わせると、通知は登録した順になる。 -/
theorem add_observer_new (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (d : MethodDef)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd 0))
    (hkc : hashObjKeyOk st.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hnew : hashLookup es (.ref C a) = none) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a, .sym f] c st =
      (.ok (.sym f), { st with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym f)]) dd 0) }) := by
  let E0 : Env := [(selfKey, .ref T o), ("observer", .ref C a), ("func", .sym f)]
  let S0 : St := { st with env := E0 }
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  obtain ⟨c1, c2, c3, c4⟩ := objKey_ne hkc
  have hd2 : (fs.any fun p => p.1 == "@observer_peers") = true := lookup_truthy_any (by simp [hpe, Value.truthy])
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by
    simp [selfVal, evalSelf, S0, E0, selfKey, liftE, List.lookup]
  have hsl2 : strLit "@observer_peers" c S0 = (.ok (.str "@observer_peers"), S0) := strLit_run (by decide)
  have hid0 : dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str "@observer_peers"] c S0 =
      (.ok (.str "instance-variable"), S0) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4, table_ivar_defined (st := S0) hiv hk hfs]
    simp [hd2]
  have hrs : dispatch (table ms (k + 1)) (.ref C a) "respond_to?" [.sym f] c S0 = (.ok (.bool true), S0) := by
    rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]
    exact table_respond_to (st := S0) hrt hkc hpc hin hfd
  have hrd : ivar "@observer_peers" c S0 = (.ok (.ref "Hash" p), S0) := by
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, hfs, List.lookup, hpe]
  have hb : denote (table ms (k + 1)) (addM T).body c { st with env := (addM T).params.zip [.ref T o, .ref C a, .sym f] } =
      (.ok (.sym f), { S0 with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym f)]) dd 0) }) := by
    rw [show (addM T).body = Observable.Observable.«add_observer».body from rfl,
      Observable.Code.Observable.«add_observer_eq»]
    show Observable.Code.Observable.«add_observer» (table ms (k + 1)) c S0 = _
    simp only [Observable.Code.Observable.«add_observer», RubyM.bind_run, hsf, hsl2, bindO_ok, hid0]
    have htr1 : (Value.str "instance-variable").truthy = true := rfl
    have hvo : var "observer" c S0 = (.ok (.ref C a), S0) := by simp [var_run, S0, E0, selfKey, Env.lookup, List.lookup]
    have hvf : var "func" c S0 = (.ok (.sym f), S0) := by simp [var_run, S0, E0, selfKey, Env.lookup, List.lookup]
    have hst : dispatch (table ms (k + 1)) (.ref "Hash" p) "[]=" [.ref C a, .sym f] c S0 =
        (.ok (.sym f), { S0 with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym f)]) dd 0) }) := by
      simp [dispatch, dispatchO, hashSendO, hashRefKeyO_obj (st := S0) hkc, S0, hashObjKeyO, hashGet, hp, hashInsert, hnew, hashKeyIn, hashKeyLike, hashKeyOk, St.setHeap]
    have htr2 : (Value.bool true).truthy = true := rfl
    simp only [htr1, ite_true, RubyM.bind_run, RubyM.pure_run, bindO_ok, hvo, hvf, hrs, htr2, hrd, hst]
  rw [table_call hma rfl hb (by rfl)]

/-- このファイルのプログラムが作るメソッド表（`runTop` がクラスの定義ごとに先頭に足すのと同じ順）。 -/
def progMs : Methods :=
  [Observable.«Observable», Observable.«Ticker», Observable.«Watcher», Observable.«Stock», Observable.«Log»].foldl
    (fun ms cd => cd.methodsIn ms ++ ms) []

/-- このファイルのクラスは、上の定理のメソッド表の前提（内部の名前を横取りしない）を満たす。 -/
theorem prog_tables :
    notTaken progMs (methodKey "Ticker" "%ivar_defined") = true ∧ notTaken progMs (methodKey "Stock" "%ivar_defined") = true ∧
    notTaken progMs (methodKey "Watcher" "%splat") = true ∧ notTaken progMs (methodKey "Log" "%splat") = true ∧
    notTaken progMs (methodKey "Watcher" "respond_to?") = true ∧ notTaken progMs (methodKey "Log" "respond_to?") = true := by
  decide +kernel


end SpinelSem.Specs.Observable
