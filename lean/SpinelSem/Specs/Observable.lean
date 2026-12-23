import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Observable
import SpinelSem.RestLemmas
import SpinelSem.HashEachDeleteLemmas
import SpinelSem.HashEachRaiseLemmas
import SpinelSem.PlainKeyLemmas

/-!
# tests/programs/observable.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Observable.Code.<メソッド名>`）と、
それが評価器と一致すること（`Observable.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Observable.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Observable

open SpinelSem SpinelSem.FromRuby

set_option maxHeartbeats 400000 in
/-- **tests/programs/observable.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Observable.program =
      { stdout := "0\n:update\n1\n2\n[[\"w1\", [\"test\", 123]], [\"w1\", [42]], [\"w2\", [42]], [\"w1\", []], [\"w2\", []]]\n\":update\"\n[\"w2\", [:cats]]\n3\n3\n[[\"w2\", [7]], [\"w1\", :deliver, 7]]\n:deliver\n2\nfalse\ntrue\n[[\"w2\", :deliver, 2], [\"w1\", :deliver, 2]]\n0\n10\n\"observer does not respond to `missing'\"\nfalse\n[\"price 12\", \"price 9\"]\nfalse\ntrue\ntrue\nfalse\nfalse\nnil\n2\nfalse\nfalse\n\"price 1\"\n20\n\"price 20\"\n1\n[[\"w3\", [1]], [1], [\"w3\", [2]]]\n[[:switch, [1]], [\"w4\", :deliver, 1]]\n\"can't add a new key into hash during iteration\"\n[[\"w5\", [1]]]\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`Observable`（Spinel の packages/observer）の仕様。観測する側はヒープに置いたオブジェクト（`.ref C a`）で、
Hash `@observer_peers` のキーとして同一性で比べる。

- `notify_unchanged`: changed でなければ、`notify_observers` は誰にも通知せず nil を返す
- `notify_changed`: changed なら、`@observer_peers` の組の順に、観測する側のメソッドを1回ずつ呼び（`Notified`）、
  `@observer_state` を false に戻して false を返す
- `add_observer_new`: 新しい観測する側を登録すると、組の末尾に足す（だから通知は登録した順）
- `add_observer_default`・`add_observer_first`: 既定引数の `func = :update` で呼べ、`@observer_peers` がまだなければ新しい Hash を作って
  1組だけ入れる
- `delete_observer_some`・`delete_observer_none`: 登録した観測する側の組を消す（通知の途中で消してもよい。`each` の途中の
  `Hash#delete` は意味論に入れた）／`@observer_peers` がなければ何もしない
- `watcher_update`・`notified_watchers`・`notify_watchers`: 観測する側を具体的なクラス `Watcher` にした例。`Watcher` だけを
  登録した Hash への通知は、それぞれの `@count` を1増やし、`@out` の配列に名前と引数の組を足した状態で終わる（`watchersRun`）
- `notify_changed_del`: `notify_changed` の、呼ばれる側が `@observer_peers` の組を消してよい版（関係 `NotifiedD`。まだ残っている
  組だけを呼び、消えた組は飛ばす）。`Notified` は `NotifiedD` の特別な場合（`NotifiedD.of_notified`）
- `quitter_update`・`notify_quitter_watchers`: 通知を受けると `delete_observer(self)` で自分を外す `Quitter` の例。先頭の
  `Quitter` が通知の途中で外れても、後ろの `Watcher` は1つも飛ばさずに通知され、`Watcher` の組だけが残る
- `notify_changed_mut`: `notify_changed_del` をさらに広げ、呼ばれる側が組の値（呼ぶメソッドの名前）を書き換えてもよい版（関係
  `NotifiedM`。始めたときのキーの順に、キーがまだあればそのときの値のメソッドを呼ぶ）。`NotifiedD` は `NotifiedM` の特別な場合
  （`NotifiedD.toM`）で、`notify_changed_del` はその系
- `add_observer_ins`: `add_observer(o, :f)` は `@observer_peers[o] = :f`（登録済みなら呼ぶメソッドを書き換え、並びは変えない。
  通知の途中でも登録済みなら書き換えられる）。`add_observer_new` はその系
- `watcher_deliver`・`switcher_update`・`notify_switcher_watcher`: 通知を受けると `add_observer(@target, :deliver)` で後ろの
  `Watcher` の呼ぶメソッドを変える `Switcher` の例。後ろの `Watcher` には書き換えた後の `deliver` が届く
- `add_body_err`・`add_observer_default_err`・`recruiter_update`・`notify_recruit`: 通知の途中で、まだ登録されていない観測する側を
  `add_observer` で足そうとすると RuntimeError で止まる（`Recruiter` の例）。前の観測する側には通知済み、後ろには通知せず、
  `@observer_state` は真のまま、Hash の組と `each` の数は元に戻る
- `prog_tables`: このファイルのクラス（`Ticker`・`Watcher`・`Stock`・`Quitter`・`Switcher`・`Recruiter`・`Log`）は、上の定理のメソッド表の前提を満たす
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
    simp -implicitDefEqProofs only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0]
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
      have : Env.lookup (q :: fs) x = Env.lookup fs x := by simp -implicitDefEqProofs only [Env.lookup, List.lookup, hb]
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
        { st with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false)))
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
    · simp -implicitDefEqProofs only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, Env.put, hse, E0, selfKey, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp -implicitDefEqProofs only [s1, E0, selfKey] at hdsp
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
  simp -implicitDefEqProofs only [Prod.mk.injEq] at hHO
  obtain ⟨hH, hO⟩ := hHO
  have hsend : sendBlock (table ms (k + 1)) (.ref "Hash" p) "each" [] blk c S0 =
      (.ok (.ref "Hash" p), hashIterSet (· - 1) p s') := by
    rw [sendBlock_hash]; exact hE1
  simp -implicitDefEqProofs only [blk] at hsend
  -- 最後の `@observer_state = false`
  have hpH : H'[p]? = some (.hash es dd (m + 1)) := by
    rw [← hH]; simp -implicitDefEqProofs only [hashGet] at hg'; split at hg' <;> simp_all
  have hop : o ≠ p := by
    intro hop; subst hop; simp [fieldsGet, hpH] at hfo
  have hfin : ivarSet "@observer_state" (.bool false) c (hashIterSet (· - 1) p s') =
      (.ok (.bool false), { s' with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
    have hcr : curRef (hashIterSet (· - 1) p s').env = some o := by
      simp [hashIterSet, hH, hpH, St.setHeap, he', E0, curRef, selfKey, ctorKey, List.lookup]
    have hfg : fieldsGet (hashIterSet (· - 1) p s').heap o = some fs' := by
      simp [hashIterSet, hH, hpH, St.setHeap, fieldsGet, Ne.symm hop]
      simpa [fieldsGet] using hfo
    simp -implicitDefEqProofs only [ivarSet, ivarSetO, hcr, hfg]
    simp [hashIterSet, hH, hpH, St.setHeap]
  have hb : denote (table ms (k + 1)) (notifyM T).body c S0 = (.ok (.bool false),
      { s' with heap := (H'.set p (.hash es dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
    rw [show (notifyM T).body = Observable.Observable.«notify_observers».body from rfl,
      Observable.Code.Observable.«notify_observers_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0,
      hd1, ite_true, hrd, htr1]
    simp -implicitDefEqProofs only [hst, ite_true, RubyM.bind_run, hsf, hsl2, bindO_ok, hid0, hd2, htr1, hrd, hpe, hsend, hfin]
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

/-- `add_observer` の本体の後半（`@observer_peers` があるとき）: 変数 `observer`・`func` と self を読める状態 `S` で、
`respond_to?` を確かめてから Hash（番地 `p`、組 `es`、`each` の数 `n`）の `[o'] = :f` をする（`hashInsert`。登録済みなら値を
書き換え、まだなら末尾に足す）。繰り返しの途中（`n ≠ 0`）では、新しいキーは足せないので登録済みのときだけ。 -/
theorem add_body_ins (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (S : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (n : Nat) (d : MethodDef)
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hself : List.lookup selfKey S.env = some (.ref T o)) (hctor : List.lookup ctorKey S.env = none)
    (hobs : List.lookup "observer" S.env = some (.ref C a)) (hfun : List.lookup "func" S.env = some (.sym f))
    (hk : hashObjKeyOk S.heap T = true) (hfs : fieldsGet S.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : S.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk S.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hok : n = 0 ∨ (hashLookup es (.ref C a)).isSome = true) :
    Observable.Code.Observable.«add_observer» (table ms (k + 1)) c S =
      (.ok (.sym f), { S with heap := S.heap.set p (.hash (hashInsert es (.ref C a) (.sym f)) dd n) }) := by
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  obtain ⟨c1, c2, c3, c4⟩ := objKey_ne (keyOk_of_plain hkc)
  have hd2 : (fs.any fun p => p.1 == "@observer_peers") = true := lookup_truthy_any (by simp [hpe, Value.truthy])
  have hsf : selfVal c S = (.ok (.ref T o), S) := by simp [selfVal, evalSelf, hself, liftE]
  have hsl2 : strLit "@observer_peers" c S = (.ok (.str "@observer_peers"), S) := strLit_run (by decide)
  have hid0 : dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str "@observer_peers"] c S =
      (.ok (.str "instance-variable"), S) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4, table_ivar_defined (st := S) hiv hk hfs]
    simp [hd2]
  have hrs : dispatch (table ms (k + 1)) (.ref C a) "respond_to?" [.sym f] c S = (.ok (.bool true), S) := by
    rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]
    exact table_respond_to (st := S) hrt (keyOk_of_plain hkc) hpc hin hfd
  have hrd : ivar "@observer_peers" c S = (.ok (.ref "Hash" p), S) := by
    simp [ivar, ivarO, curRef, hctor, hself, hfs, hpe]
  have hvo : var "observer" c S = (.ok (.ref C a), S) := by simp [var_run, Env.lookup, hobs]
  have hvf : var "func" c S = (.ok (.sym f), S) := by simp [var_run, Env.lookup, hfun]
  have hst : dispatch (table ms (k + 1)) (.ref "Hash" p) "[]=" [.ref C a, .sym f] c S =
      (.ok (.sym f), { S with heap := S.heap.set p (.hash (hashInsert es (.ref C a) (.sym f)) dd n) }) := by
    rcases hok with rfl | hl
    · simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc, hashSendO, hashRefKeyO_obj (st := S) (keyOk_of_plain hkc), hashObjKeyO, hashGet, hp, hashKeyIn,
        hashKeyLike, hashKeyOk, St.setHeap]
    · have hl' : (hashLookup es (.ref C a)).isNone = false := by simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hl
      simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc, hashSendO, hashRefKeyO_obj (st := S) (keyOk_of_plain hkc), hashObjKeyO, hashGet, hp, hashKeyIn,
        hashKeyLike, hashKeyOk, St.setHeap, hl']
  have htr1 : (Value.str "instance-variable").truthy = true := rfl
  have htr2 : (Value.bool true).truthy = true := rfl
  simp -implicitDefEqProofs only [Observable.Code.Observable.«add_observer», RubyM.bind_run, hsf, hsl2, bindO_ok, hid0]
  simp -implicitDefEqProofs only [htr1, ite_true, RubyM.bind_run, RubyM.pure_run, bindO_ok, hvo, hvf, hrs, htr2, hrd, hst]

/-- `add_body_ins` の、まだ登録されていない（繰り返しの途中でない）とき: 組 `(o', :f)` を末尾に足す。 -/
theorem add_body_peers (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (S : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (d : MethodDef)
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hself : List.lookup selfKey S.env = some (.ref T o)) (hctor : List.lookup ctorKey S.env = none)
    (hobs : List.lookup "observer" S.env = some (.ref C a)) (hfun : List.lookup "func" S.env = some (.sym f))
    (hk : hashObjKeyOk S.heap T = true) (hfs : fieldsGet S.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : S.heap[p]? = some (.hash es dd 0))
    (hkc : plainKeyOk S.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hnew : hashLookup es (.ref C a) = none) :
    Observable.Code.Observable.«add_observer» (table ms (k + 1)) c S =
      (.ok (.sym f), { S with heap := S.heap.set p (.hash (es ++ [(.ref C a, .sym f)]) dd 0) }) := by
  have h := add_body_ins ms T o k C f a c S fs p es dd 0 d hiv hrt hself hctor hobs hfun hk hfs hpe hp hkc hpc hin hfd
    (Or.inl rfl)
  simpa [hashInsert, hnew] using h

/-- **登録や呼ぶメソッドを書き換える**: `@observer_peers` が Hash（組 `es`、`each` の数 `n`）で、`o'` のクラスがメソッド `f` を
持つなら、`add_observer(o', :f)` は `@observer_peers[o'] = :f` をして（`hashInsert`。登録済みなら呼ぶメソッドを `:f` に変え、
並びの位置は変えない）`:f` を返す。通知の途中（`n ≠ 0`）では、`o'` が登録済みのときだけ。 -/
theorem add_observer_ins (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (n : Nat) (d : MethodDef)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk st.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hok : n = 0 ∨ (hashLookup es (.ref C a)).isSome = true) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a, .sym f] c st =
      (.ok (.sym f), { st with heap := st.heap.set p (.hash (hashInsert es (.ref C a) (.sym f)) dd n) }) := by
  have hb := add_body_ins ms T o k C f a c { st with env := (addM T).params.zip [.ref T o, .ref C a, .sym f] } fs p es dd n d
    hiv hrt (by simp [addM, selfKey]) (by simp [addM, selfKey, ctorKey, List.lookup])
    (by simp [addM, selfKey, List.lookup]) (by simp [addM, selfKey, List.lookup]) hk hfs hpe hp hkc hpc hin hfd hok
  rw [← Observable.Code.Observable.«add_observer_eq»] at hb
  rw [table_call hma rfl hb (by rfl)]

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
    (hkc : plainKeyOk st.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hnew : hashLookup es (.ref C a) = none) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a, .sym f] c st =
      (.ok (.sym f), { st with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym f)]) dd 0) }) := by
  have h := add_observer_ins ms T o k C f a c st fs p es dd 0 d hma hiv hrt hk hfs hpe hp hkc hpc hin hfd (Or.inl rfl)
  simpa [hashInsert, hnew] using h

theorem addM_defaults (T : String) :
    ((addM T).withDefaults 2).body = .seq (.assign "func" (.sym "update")) Observable.Observable.«add_observer».body := rfl

/-- **既定引数**: `add_observer(o)`（`func` を省く）は `add_observer(o, :update)` と同じく、組 `(o, :update)` を末尾に足して
`:update` を返す（既定値 `:update` を `func` に代入してから本体を実行する）。 -/
theorem add_observer_default (ms : Methods) (T : String) (o k : Nat) (C : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (d : MethodDef)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd 0))
    (hkc : plainKeyOk st.heap C = true)
    (hfd : ms.find? (methodKey C "update") = some d) (hnew : hashLookup es (.ref C a) = none) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a] c st =
      (.ok (.sym "update"), { st with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym "update")]) dd 0) }) := by
  let S : St := { st with env := [("func", .sym "update"), (selfKey, .ref T o), ("observer", .ref C a)] }
  have hb := add_body_peers ms T o k C "update" a c S fs p es dd d hiv hrt (by simp [S, selfKey, List.lookup])
    (by simp [S, selfKey, ctorKey, List.lookup]) (by simp [S, selfKey, List.lookup]) (by simp [S, List.lookup]) hk hfs hpe hp
    hkc (by decide) (by decide) hfd hnew
  have hb' : denote (table ms (k + 1)) ((addM T).withDefaults 2).body c
      { st with env := (addM T).params.zip [.ref T o, .ref C a] } =
      (.ok (.sym "update"), { S with heap := st.heap.set p (.hash (es ++ [(.ref C a, .sym "update")]) dd 0) }) := by
    rw [addM_defaults, denote_seq, denote_assign, denote_sym]
    simp -implicitDefEqProofs only [bindO_ok, Observable.Code.Observable.«add_observer_eq»]
    exact hb
  rw [table_call_opt hma (by simp [addM]) (by simp [addM, MethodDef.optOk]) hb' (by show ((addM T).withDefaults 2).body.hasProcRet = false; rw [addM_defaults]; decide)]

/-- **最初の登録**: `@observer_peers` がまだないなら、`add_observer(o, :f)` は新しい Hash（ヒープの末尾）を作って
`@observer_peers` に入れ、組 `(o, :f)` だけを持たせて `:f` を返す。 -/
theorem add_observer_first (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (d : MethodDef)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hnone : (fs.any fun p => p.1 == "@observer_peers") = false)
    (hkc : plainKeyOk st.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a, .sym f] c st =
      (.ok (.sym f), { st with heap := st.heap.set o (.fields (Env.put fs "@observer_peers" (.ref "Hash" st.heap.length))) ++
        [.hash [(.ref C a, .sym f)] .nil 0] }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref T o), ("observer", .ref C a), ("func", .sym f)]
  let S0 : St := { st with env := E0 }
  let H1 : Heap := (st.heap ++ [HeapObj.hash [] .nil 0]).set o (.fields (Env.put fs "@observer_peers" (.ref "Hash" L)))
  let S1 : St := { S0 with heap := H1 }
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  obtain ⟨c1, c2, c3, c4⟩ := objKey_ne (keyOk_of_plain hkc)
  have hol : o < L := fieldsGet_lt hfs
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by
    simp [selfVal, evalSelf, S0, E0, selfKey, liftE, List.lookup]
  have hsl2 : strLit "@observer_peers" c S0 = (.ok (.str "@observer_peers"), S0) := strLit_run (by decide)
  have hid0 : dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str "@observer_peers"] c S0 = (.ok .nil, S0) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4, table_ivar_defined (st := S0) hiv hk hfs]
    simp [hnone]
  have hhl : hashLit [.nil] c S0 = (.ok (.ref "Hash" L), { S0 with heap := st.heap ++ [HeapObj.hash [] .nil 0] }) := by
    simp [hashLit, hashLitO, hashPairs, hashLitKeysOk, allocO, S0, L]
  have hset : ivarSet "@observer_peers" (.ref "Hash" L) c { S0 with heap := st.heap ++ [HeapObj.hash [] .nil 0] } =
      (.ok (.ref "Hash" L), S1) := by
    have hf0 : fieldsGet (st.heap ++ [HeapObj.hash [] .nil 0]) o = some fs := fieldsGet_append_list hfs _
    simp [ivarSet, ivarSetO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, St.setHeap, S1, H1]
  have hgo : (st.heap ++ [HeapObj.hash [] .nil 0])[o]? = some (.fields fs) := by
    rw [List.getElem?_append_left hol]; simp -implicitDefEqProofs only [fieldsGet] at hfs; split at hfs <;> simp_all
  have hkc1 : plainKeyOk H1 C = true := by
    simp -implicitDefEqProofs only [H1]
    rw [plainKeyOk, keyInfo_set (o' := .fields (Env.put fs "@observer_peers" (.ref "Hash" L))) hgo (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]), keyInfo_append (by simp [HeapObj.noMark])]; exact hkc
  have hrs : dispatch (table ms (k + 1)) (.ref C a) "respond_to?" [.sym f] c S1 = (.ok (.bool true), S1) := by
    rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]
    exact table_respond_to (st := S1) hrt (keyOk_of_plain hkc1) hpc hin hfd
  have hfs1 : fieldsGet H1 o = some (Env.put fs "@observer_peers" (.ref "Hash" L)) := by
    simp -implicitDefEqProofs only [H1, fieldsGet]; rw [List.getElem?_set_self (by simp; omega)]
  have hrd : ivar "@observer_peers" c S1 = (.ok (.ref "Hash" L), S1) := by
    simp [ivar, ivarO, curRef, S1, S0, E0, selfKey, ctorKey, List.lookup, hfs1, hnone, Env.lookup, Env.set, Env.put]
  have hvo : var "observer" c S1 = (.ok (.ref C a), S1) := by simp [var_run, S1, S0, E0, selfKey, Env.lookup, List.lookup]
  have hvf : var "func" c S1 = (.ok (.sym f), S1) := by simp [var_run, S1, S0, E0, selfKey, Env.lookup, List.lookup]
  have hpL : H1[L]? = some (.hash [] .nil 0) := by
    simp [H1, show o ≠ L by omega, L]
  have hst : dispatch (table ms (k + 1)) (.ref "Hash" L) "[]=" [.ref C a, .sym f] c S1 =
      (.ok (.sym f), { S1 with heap := H1.set L (.hash [(.ref C a, .sym f)] .nil 0) }) := by
    have hS1 : S1.heap = H1 := rfl
    simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc1, hashSendO, hashRefKeyO_obj (st := S1) (keyOk_of_plain hkc1), hashObjKeyO, hashGet, hS1, hpL, hashInsert, hashLookup,
      hashKeyIn, hashKeyLike, hashKeyOk, St.setHeap]
  have htr2 : (Value.bool true).truthy = true := rfl
  have hb : denote (table ms (k + 1)) (addM T).body c { st with env := (addM T).params.zip [.ref T o, .ref C a, .sym f] } =
      (.ok (.sym f), { S1 with heap := H1.set L (.hash [(.ref C a, .sym f)] .nil 0) }) := by
    rw [show (addM T).body = Observable.Observable.«add_observer».body from rfl,
      Observable.Code.Observable.«add_observer_eq»]
    show Observable.Code.Observable.«add_observer» (table ms (k + 1)) c S0 = _
    simp -implicitDefEqProofs only [Observable.Code.Observable.«add_observer», RubyM.bind_run, hsf, hsl2, bindO_ok, hid0]
    simp [Value.truthy, RubyM.bind_run, hhl, bindO_ok, hset, hvo, hvf, hrs, hrd, hst]
  rw [table_call hma rfl hb (by rfl)]
  have hH : H1.set L (.hash [(.ref C a, .sym f)] .nil 0) =
      st.heap.set o (.fields (Env.put fs "@observer_peers" (.ref "Hash" L))) ++ [.hash [(.ref C a, .sym f)] .nil 0] := by
    simp -implicitDefEqProofs only [H1, L]
    rw [List.set_append_left _ _ hol, List.set_append_right _ _ (by simp)]
    simp
  simp [S1, S0, hH, L]

/-- `include Observable` したクラス `T` の `delete_observer` のメソッド表の項目。 -/
def delM (T : String) : MethodDef :=
  { name := methodKey T "delete_observer", params := [selfKey, "observer"], body := Observable.Observable.«delete_observer».body }

theorem delM_eq (T : String) : ClassMember.toMethod T (.defn Observable.Observable.«delete_observer») = delM T := by
  simp [ClassMember.toMethod, delM, Observable.Observable.«delete_observer»]

/-- `delete_observer(o')` の本体を、Hash の `delete` の呼び出しにする（`@observer_peers` が Hash `p` のとき）。 -/
theorem delete_body (ms : Methods) (T : String) (o k : Nat) (x : Value) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat)
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) :
    denote (table ms (k + 1)) (delM T).body c { st with env := (delM T).params.zip [.ref T o, x] } =
      dispatch (table ms (k + 1)) (.ref "Hash" p) "delete" [x] c { st with env := [(selfKey, .ref T o), ("observer", x)] } := by
  let S0 : St := { st with env := [(selfKey, .ref T o), ("observer", x)] }
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hd2 : (fs.any fun p => p.1 == "@observer_peers") = true := lookup_truthy_any (by simp [hpe, Value.truthy])
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by simp [selfVal, evalSelf, S0, selfKey, liftE, List.lookup]
  have hsl2 : strLit "@observer_peers" c S0 = (.ok (.str "@observer_peers"), S0) := strLit_run (by decide)
  have hid0 : dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str "@observer_peers"] c S0 =
      (.ok (.str "instance-variable"), S0) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4, table_ivar_defined (st := S0) hiv hk hfs]
    simp [hd2]
  have hrd : ivar "@observer_peers" c S0 = (.ok (.ref "Hash" p), S0) := by
    simp [ivar, ivarO, curRef, S0, selfKey, ctorKey, hfs, List.lookup, hpe]
  have hvo : var "observer" c S0 = (.ok x, S0) := by simp [var_run, S0, selfKey, Env.lookup, List.lookup]
  rw [show (delM T).body = Observable.Observable.«delete_observer».body from rfl,
    Observable.Code.Observable.«delete_observer_eq»]
  show Observable.Code.Observable.«delete_observer» (table ms (k + 1)) c S0 = _
  have htr1 : (Value.str "instance-variable").truthy = true := rfl
  simp -implicitDefEqProofs only [Observable.Code.Observable.«delete_observer», RubyM.bind_run, hsf, hsl2, bindO_ok, hid0, htr1, ite_true,
    hrd, hvo]
  rfl

/-- **登録を消す**: `o'` が登録されていれば、`delete_observer(o')` は組を `@observer_peers` から消し、呼ぶメソッドの名前を返す。
通知の途中（Hash の `each` の数 `n` が 0 でない）でもよい（消えた組は、まだ渡していなければ繰り返しが飛ばす）。 -/
theorem delete_observer_some (ms : Methods) (T : String) (o k : Nat) (C : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd v : Value) (n : Nat)
    (hmd : ms.find? (methodKey T "delete_observer") = some (delM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk st.heap C = true) (hv : hashLookup es (.ref C a) = some v) :
    table ms (k + 2) (methodKey T "delete_observer") [.ref T o, .ref C a] c st =
      (.ok v, { st with heap := st.heap.set p (.hash (hashErase es (.ref C a)) dd n) }) := by
  let S0 : St := { st with env := [(selfKey, .ref T o), ("observer", .ref C a)] }
  have hb := delete_body ms T o k (.ref C a) c st fs p hiv hk hfs hpe
  have hd : dispatch (table ms (k + 1)) (.ref "Hash" p) "delete" [.ref C a] c S0 =
      (.ok v, { S0 with heap := st.heap.set p (.hash (hashErase es (.ref C a)) dd n) }) := by
    simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc, hashSendO, hashRefKeyO_obj (st := S0) (keyOk_of_plain hkc), hashObjKeyO, hashGet, S0, hp, hv,
      hashKeyIn, hashKeyLike, hashKeyOk, St.setHeap]
  rw [show ({ st with env := [(selfKey, .ref T o), ("observer", .ref C a)] } : St) = S0 from rfl, hd] at hb
  rw [table_call hmd rfl hb (by rfl)]

/-- **登録されていなければ何もしない**: `o'` が登録されていなければ、`delete_observer(o')` は nil を返し、状態を変えない。 -/
theorem delete_observer_none (ms : Methods) (T : String) (o k : Nat) (C : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (n : Nat)
    (hmd : ms.find? (methodKey T "delete_observer") = some (delM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk st.heap C = true) (hv : hashLookup es (.ref C a) = none) :
    table ms (k + 2) (methodKey T "delete_observer") [.ref T o, .ref C a] c st = (.ok .nil, st) := by
  let S0 : St := { st with env := [(selfKey, .ref T o), ("observer", .ref C a)] }
  have hb := delete_body ms T o k (.ref C a) c st fs p hiv hk hfs hpe
  have hd : dispatch (table ms (k + 1)) (.ref "Hash" p) "delete" [.ref C a] c S0 = (.ok .nil, S0) := by
    simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc, hashSendO, hashRefKeyO_obj (st := S0) (keyOk_of_plain hkc), hashObjKeyO, hashGet, S0, hp, hv,
      hashKeyIn, hashKeyLike, hashKeyOk]
  rw [show ({ st with env := [(selfKey, .ref T o), ("observer", .ref C a)] } : St) = S0 from rfl, hd] at hb
  rw [table_call hmd rfl hb (by rfl)]

/-! ### 通知の途中で組が消える・組の値が変わる形 -/

/-- 観測する側を登録した順に呼び、呼ばれる側が組を消してよい版の `Notified`: Hash `@observer_peers`（番地 `p`、既定値 `d`、
`each` の数 `n`）の組を始めたときの並び `ps` の前から順に見て、組 `(o, :f)` が、そのときの Hash にまだ残っていれば `o.f(*xs)` を
1回呼び（`cons`）、もう消えていれば呼ばずに飛ばす（`skip`）と、ヒープと出力が `h` から `h'` になる。
呼ばれる側は Hash の組を消してよい（呼んだ後の組は呼ぶ前の組の部分列）が、足したり並べ替えたりはせず、引数の配列（番地 `A`）は
書き換えない。 -/
inductive NotifiedD (ms : Methods) (k : Nat) (c : Ctx) (p A : Nat) (xs : List Value) (d : Value) (n : Nat) :
    List (Value × Value) → Heap × List String → Heap × List String → Prop
  | nil (h : Heap × List String) : NotifiedD ms k c p A xs d n [] h h
  | skip {e : Value × Value} {es ps : List (Value × Value)} {h h2 : Heap × List String} :
      hashGet h.1 p = some (es, d, n) → e ∉ es →
      NotifiedD ms k c p A xs d n ps h h2 → NotifiedD ms k c p A xs d n (e :: ps) h h2
  | cons {C f : String} {a : Nat} {dm : MethodDef} {v : Value} {es es' ps : List (Value × Value)}
      {h h1 h2 : Heap × List String} :
      hashGet h.1 p = some (es, d, n) → (.ref C a, .sym f) ∈ es →
      hashObjKeyOk h.1 C = true → notTaken ms (methodKey C "%splat") = true → '%' ∉ f.toList → f ≠ "initialize" →
      ms.find? (methodKey C f) = some dm →
      (∀ s : St, s.heap = h.1 → s.out = h.2 →
        table ms k (methodKey C f) (.ref C a :: xs) c s = (.ok v, { s with heap := h1.1, out := h1.2 })) →
      hashGet h1.1 p = some (es', d, n) → es'.Sublist es → arrGet h1.1 A = arrGet h.1 A →
      NotifiedD ms k c p A xs d n ps h1 h2 → NotifiedD ms k c p A xs d n ((.ref C a, .sym f) :: ps) h h2

/-- 呼ばれる側が Hash を変えない `Notified` は、`NotifiedD` の特別な場合（組はどれも消えずに残る）。 -/
theorem NotifiedD.of_notified {ms : Methods} {k : Nat} {c : Ctx} {p A : Nat} {xs : List Value} {d : Value} {n : Nat}
    {es : List (Value × Value)} :
    ∀ {ps : List (Value × Value)} {h h2 : Heap × List String}, Notified ms k c p A xs ps h h2 →
      hashGet h.1 p = some (es, d, n) → ps ⊆ es → NotifiedD ms k c p A xs d n ps h h2 := by
  intro ps h h2 hN
  induction hN with
  | nil h => intro _ _; exact .nil h
  | cons hko hnt hpc hin hfd hcall hgp hga _ ih =>
    intro hg hsub
    refine .cons hg (hsub (List.mem_cons_self ..)) hko hnt hpc hin hfd hcall (by rw [hgp]; exact hg) (List.Sublist.refl _) hga
      (ih (by rw [hgp]; exact hg) (fun x hx => hsub (List.mem_cons_of_mem _ hx)))

/-- 観測する側を登録した順に呼び、呼ばれる側が組を消しても、組の値（呼ぶメソッドの名前）を書き換えてもよい版の `Notified`:
Hash `@observer_peers`（番地 `p`、既定値 `d`、`each` の数 `n`）のキーを始めたときの並び `ks` の前から順に見て、キー `o` が
そのときの Hash にまだあれば、そのときの値 `:f` で `o.f(*xs)` を1回呼び（`cons`）、もうなければ呼ばずに飛ばす（`skip`）と、
ヒープと出力が `h` から `h'` になる。呼ばれる側は組を消したり、既にあるキーの値を書き換えたりしてよい（呼んだ後のキーの並びは
呼ぶ前のキーの並びの部分列）が、キーを足したり並べ替えたりはせず、引数の配列（番地 `A`）は書き換えない。 -/
inductive NotifiedM (ms : Methods) (k : Nat) (c : Ctx) (p A : Nat) (xs : List Value) (d : Value) (n : Nat) :
    List Value → Heap × List String → Heap × List String → Prop
  | nil (h : Heap × List String) : NotifiedM ms k c p A xs d n [] h h
  | skip {x : Value} {es : List (Value × Value)} {ks : List Value} {h h2 : Heap × List String} :
      hashGet h.1 p = some (es, d, n) → x ∉ es.map Prod.fst →
      NotifiedM ms k c p A xs d n ks h h2 → NotifiedM ms k c p A xs d n (x :: ks) h h2
  | cons {C f : String} {a : Nat} {dm : MethodDef} {v : Value} {es es' : List (Value × Value)} {ks : List Value}
      {h h1 h2 : Heap × List String} :
      hashGet h.1 p = some (es, d, n) → (.ref C a, .sym f) ∈ es →
      hashObjKeyOk h.1 C = true → notTaken ms (methodKey C "%splat") = true → '%' ∉ f.toList → f ≠ "initialize" →
      ms.find? (methodKey C f) = some dm →
      (∀ s : St, s.heap = h.1 → s.out = h.2 →
        table ms k (methodKey C f) (.ref C a :: xs) c s = (.ok v, { s with heap := h1.1, out := h1.2 })) →
      hashGet h1.1 p = some (es', d, n) → (es'.map Prod.fst).Sublist (es.map Prod.fst) → arrGet h1.1 A = arrGet h.1 A →
      NotifiedM ms k c p A xs d n ks h1 h2 → NotifiedM ms k c p A xs d n (.ref C a :: ks) h h2

/-- 組が消えるだけの `NotifiedD` は、`NotifiedM` の特別な場合（いまの組が始めたときの組 `es₀` の部分列で、`es₀` のキーが
重ならないとき）。 -/
theorem NotifiedD.toM {ms : Methods} {k : Nat} {c : Ctx} {p A : Nat} {xs : List Value} {d : Value} {n : Nat}
    {es₀ : List (Value × Value)} (hnd : (es₀.map Prod.fst).Nodup) :
    ∀ {ps : List (Value × Value)} {h h2 : Heap × List String}, NotifiedD ms k c p A xs d n ps h h2 → ps ⊆ es₀ →
      (∀ es, hashGet h.1 p = some (es, d, n) → es.Sublist es₀) → NotifiedM ms k c p A xs d n (ps.map Prod.fst) h h2 := by
  intro ps h h2 hN
  induction hN with
  | nil h => intro _ _; exact .nil h
  | skip hg hnm _ ih =>
    intro hps hsub
    refine .skip hg (fun hx => ?_) (ih (fun x hx => hps (List.mem_cons_of_mem _ hx)) hsub)
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hx
    exact hnm (eq_of_mem_of_fst_eq hnd ((hsub _ hg).subset hy) (hps (List.mem_cons_self ..)) hyk ▸ hy)
  | cons hg hmem hko hnt hpc hin hfd hcall hg1 hsub1 hga _ ih =>
    intro hps hsub
    exact .cons hg hmem hko hnt hpc hin hfd hcall hg1 (hsub1.map _) hga
      (ih (fun x hx => hps (List.mem_cons_of_mem _ hx)) (fun es hg' => by rw [hg1] at hg'; cases hg'; exact hsub1.trans (hsub _ hg)))

/-- **通知の途中で登録を消しても、呼ぶメソッドを変えてもよい**: `notify_changed` の、呼ばれる側が `@observer_peers` の組を
消したり、既にある組の値を書き換えたり（`add_observer` で登録済みの観測する側の呼ぶメソッドを変える）してよい版。
`@observer_state` が真で、`@observer_peers` が Hash（組 `es`、キーは重ならない）なら、`notify_observers(*xs)` は `es` のキーの
前から順に、キー `o` がまだあればそのときの値 `:f` で `o.f(*xs)` を1回呼び、なければ飛ばし（`NotifiedM`）、`@observer_state` を
false にして false を返す。Hash の組は、呼ばれた側が変えた後の `es'` になる。 -/
theorem notify_changed_mut (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fs' : List (String × Value)) (p : Nat) (es es' : List (Value × Value)) (dd : Value) (m : Nat)
    (H' : Heap) (O' : List String)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (hN : NotifiedM ms (k + 1) c p st.heap.length xs dd (m + 1) (es.map Prod.fst)
      (((st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1))), st.out) (H', O'))
    (hpH : H'[p]? = some (.hash es' dd (m + 1)))
    (hfo : fieldsGet H' o = some fs') :
    table ms (k + 2) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok (.bool false),
        { st with heap := (H'.set p (.hash es' dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false)))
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
    NotifiedM ms (k + 1) c p L xs dd (m + 1) ((es.map Prod.fst).drop i) (s.heap, s.out) (H', O') ∧
    (∃ ec, hashGet s.heap p = some (ec, dd, m + 1) ∧ (ec.map Prod.fst).Sublist (es.map Prod.fst)) ∧ arrGet s.heap L = some xs
  have hstep : ∀ i (hi : i < es.length) s ec e, I i s → hashGet s.heap p = some (ec, dd, m + 1) → e ∈ ec →
      e.1 = es[i].1 → ∃ v s', blk.run [e.1, e.2] c s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s ec e hI hgc hmem hke
    obtain ⟨hse, hsfr, hsN, ⟨ec0, hg0, hsub0⟩, hsa⟩ := hI
    have hec : ec = ec0 := by rw [hg0] at hgc; cases hgc; rfl
    subst hec
    have hndc := hnd.sublist hsub0
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_map] at hsN
    generalize hei : es[i].1 = x at hsN hke
    generalize hhs : (s.heap, s.out) = hs at hsN
    cases hsN with
    | skip hgs hnm _ =>
      subst hhs; simp only at hgs; rw [hg0] at hgs; cases hgs
      exact absurd (List.mem_map.2 ⟨e, hmem, hke⟩) hnm
    | @cons C f a dm v ec1 ec2 ps h h1 h2 hgs hmem1 hko hnt hpc hin hfd hcall hg1 hsub1 hga hrest =>
    subst hhs
    simp only at hgs; rw [hg0] at hgs; cases hgs
    have he : e = (.ref C a, .sym f) := eq_of_mem_of_fst_eq hndc hmem hmem1 hke
    subst he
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
    · simp -implicitDefEqProofs only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, Env.put, hse, E0, selfKey, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp -implicitDefEqProofs only [s1, E0, selfKey] at hdsp
      rw [hdsp]
      simp [handleO, excO, restoreVars, List.lookup]
    · refine ⟨hse, hsfr, hrest, ⟨ec2, hg1, hsub1.trans hsub0⟩, ?_⟩
      simpa [hga] using hsa
  have hskip : ∀ i (hi : i < es.length) s ec, I i s → hashGet s.heap p = some (ec, dd, m + 1) →
      es[i].1 ∉ ec.map Prod.fst → I (i + 1) s := by
    intro i hi s ec hI hgc hnm
    obtain ⟨hse, hsfr, hsN, hgs0, hsa⟩ := hI
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_map] at hsN
    refine ⟨hse, hsfr, ?_, hgs0, hsa⟩
    generalize hei : es[i].1 = x at hsN hnm
    cases hsN with
    | skip _ _ hrest => exact hrest
    | cons hgs hmem =>
      simp only at hgs; rw [hgc] at hgs; cases hgs; exact absurd (List.mem_map_of_mem hmem) hnm
  have hE := each_hash_key_inv (mode := c.mode) (blk := fun ws s => blk.run ws c s) (bound := c.fuel) (st := S0) hnd I
    (hashGet_of_eq hp0) (fun i s hs => hs.2.2.2.1) hstep hskip hfuel (by
      have hpl' : p < (st.heap ++ [HeapObj.arr xs]).length := by simp; omega
      have hset : (hashIterSet (· + 1) p S0).heap = (st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1)) := by
        simp [hashIterSet, hp0, St.setHeap, S0]
      refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0], ?_, ?_, ?_⟩
      · rw [hset]; simpa [hashIterSet, hp0, St.setHeap, S0] using hN
      · rw [hset, hashGet, List.getElem?_set_self hpl']; exact ⟨es, rfl, List.Sublist.refl _⟩
      · rw [hset]; simp [arrGet, L, show p ≠ st.heap.length by omega])
  obtain ⟨s', hE1, hE2⟩ := hE
  obtain ⟨he', hfr', hN', -, -⟩ := hE2
  rw [show (es.map Prod.fst).drop es.length = [] by simp] at hN'
  have hHO : (s'.heap, s'.out) = (H', O') := by cases hN'; rfl
  simp -implicitDefEqProofs only [Prod.mk.injEq] at hHO
  obtain ⟨hH, hO⟩ := hHO
  have hsend : sendBlock (table ms (k + 1)) (.ref "Hash" p) "each" [] blk c S0 =
      (.ok (.ref "Hash" p), hashIterSet (· - 1) p s') := by
    rw [sendBlock_hash]; exact hE1
  simp -implicitDefEqProofs only [blk] at hsend
  -- 最後の `@observer_state = false`
  have hpH' : s'.heap[p]? = some (.hash es' dd (m + 1)) := by rw [hH]; exact hpH
  have hop : o ≠ p := by
    intro hop; subst hop; simp [fieldsGet, hpH] at hfo
  have hfin : ivarSet "@observer_state" (.bool false) c (hashIterSet (· - 1) p s') =
      (.ok (.bool false), { s' with heap := (H'.set p (.hash es' dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
    have hcr : curRef (hashIterSet (· - 1) p s').env = some o := by
      simp [hashIterSet, hpH', St.setHeap, he', E0, curRef, selfKey, ctorKey, List.lookup]
    have hfg : fieldsGet (hashIterSet (· - 1) p s').heap o = some fs' := by
      simp [hashIterSet, hH, hpH, St.setHeap, fieldsGet, Ne.symm hop]
      simpa [fieldsGet] using hfo
    simp -implicitDefEqProofs only [ivarSet, ivarSetO, hcr, hfg]
    simp [hashIterSet, hH, hpH, St.setHeap]
  have hb : denote (table ms (k + 1)) (notifyM T).body c S0 = (.ok (.bool false),
      { s' with heap := (H'.set p (.hash es' dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
    rw [show (notifyM T).body = Observable.Observable.«notify_observers».body from rfl,
      Observable.Code.Observable.«notify_observers_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0,
      hd1, ite_true, hrd, htr1]
    simp -implicitDefEqProofs only [hst, ite_true, RubyM.bind_run, hsf, hsl2, bindO_ok, hid0, hd2, htr1, hrd, hpe, hsend, hfin]
    done
  have h := table_call_rest (k := k + 1) (r := "arg") (vs := .ref T o :: xs) hms rfl (by simp [notifyM]) hb (by rfl)
  rw [h]
  cases st; simp [hO]


/-- **通知の途中で登録を消してもよい**: `notify_changed` の、呼ばれる側が `@observer_peers` の組を消してよい版
（`delete_observer` を呼ぶ観測する側など）。`@observer_state` が真で、`@observer_peers` が Hash（組 `es`、キーは重ならない）なら、
`notify_observers(*xs)` は `es` の前から順に、組 `(o, :f)` がまだ残っていれば `o.f(*xs)` を1回呼び、消えていれば飛ばし
（`NotifiedD`）、`@observer_state` を false にして false を返す。Hash の組は、呼ばれた側が消した後の `es'` になる。 -/
theorem notify_changed_del (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fs' : List (String × Value)) (p : Nat) (es es' : List (Value × Value)) (dd : Value) (m : Nat)
    (H' : Heap) (O' : List String)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (hN : NotifiedD ms (k + 1) c p st.heap.length xs dd (m + 1) es
      (((st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1))), st.out) (H', O'))
    (hpH : H'[p]? = some (.hash es' dd (m + 1)))
    (hfo : fieldsGet H' o = some fs') :
    table ms (k + 2) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok (.bool false),
        { st with heap := (H'.set p (.hash es' dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false)))
                  out := O' }) := by
  have hpl : p < (st.heap ++ [HeapObj.arr xs]).length := by
    have := (List.getElem?_eq_some_iff.1 hp).1; simp; omega
  refine notify_changed_mut ms T o k xs c st fs fs' p es es' dd m H' O' hms hiv hk hfs hst hpe hp hnd hfuel
    (NotifiedD.toM hnd hN (fun _ h => h) (fun es1 hg => ?_)) hpH hfo
  rw [hashGet, List.getElem?_set_self hpl] at hg; cases hg; exact List.Sublist.refl _

/-! ### 観測する側を `Watcher` にした例 -/

/-- `Watcher#update` のメソッド表の項目。 -/
def updM : MethodDef :=
  { name := methodKey "Watcher" "update", params := [selfKey], body := Observable.Watcher.«update».body, rest := some "args" }

theorem updM_eq : ClassMember.toMethod "Watcher" (.defn Observable.Watcher.«update») = updM := by
  simp [ClassMember.toMethod, updM, Observable.Watcher.«update»]

/-- `Watcher#update(*args)` を呼んだ後のヒープ: 引数の配列（番地 `L`）と組 `[@name, args]`（番地 `L + 1`）を末尾に足し、
`@count` を1つ増やし、`@out`（番地 `q`、中身 `ys`）の末尾に組を足す。 -/
def updHeap (h : Heap) (w q : Nat) (fs : List (String × Value)) (n : Int) (ys xs : List Value) : Heap :=
  (((h ++ [HeapObj.arr xs]).set w (.fields (Env.put fs "@count" (.int (n + 1))))) ++
    [HeapObj.arr [Env.lookup fs "@name", .ref "Array" h.length]]).set q (.arr (ys ++ [.ref "Array" (h.length + 1)]))

/-- **`Watcher#update(*args)`**: `@count`（整数 `n`）を1つ増やし、`@out` の配列の末尾に `[@name, args]` を足して、
その配列を返す。出力はしない。 -/
theorem watcher_update (ms : Methods) (k w q : Nat) (xs : List Value) (c : Ctx) (st : St) (fs : List (String × Value))
    (n : Int) (ys : List Value)
    (hmu : ms.find? (methodKey "Watcher" "update") = some updM)
    (hw : fieldsGet st.heap w = some fs) (hcn : Env.lookup fs "@count" = .int n) (hfit : Fits c.mode (n + 1))
    (hout : Env.lookup fs "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys) :
    table ms (k + 2) (methodKey "Watcher" "update") (.ref "Watcher" w :: xs) c st =
      (.ok (.ref "Array" q), { st with heap := updHeap st.heap w q fs n ys xs }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref "Watcher" w), ("args", .ref "Array" L)]
  let H0 : Heap := st.heap ++ [.arr xs]
  let S0 : St := { env := E0, out := st.out, heap := H0, frames := st.frames }
  let fs1 := Env.put fs "@count" (.int (n + 1))
  let H1 : Heap := H0.set w (.fields fs1)
  let S1 : St := { S0 with heap := H1 }
  let H2 : Heap := H1 ++ [.arr [Env.lookup fs "@name", .ref "Array" L]]
  let S2 : St := { S0 with heap := H2 }
  have hwl : w < L := fieldsGet_lt hw
  have hql : q < L := by
    simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all; exact (List.getElem?_eq_some_iff.1 (by assumption)).1
  have hqw : q ≠ w := by
    rintro rfl; simp -implicitDefEqProofs only [arrGet, fieldsGet] at hq hw; split at hq <;> simp_all
  have hf0 : fieldsGet H0 w = some fs := fieldsGet_append_list hw _
  have hcur : ∀ (h : Heap), curRef ({ S0 with heap := h } : St).env = some w := by
    intro h; simp [curRef, S0, E0, selfKey, ctorKey, List.lookup]
  have hrc : ivar "@count" c S0 = (.ok (.int n), S0) := by
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, hcn]
  have hl1 : lit 1 c S0 = (.ok (.int 1), S0) := lit_run (fits_of_nonneg (by decide) (by decide))
  have had : binop .add (.int n) (.int 1) c S0 = (.ok (.int (n + 1)), S0) := by
    rw [binop_int, evalBinOp_add hfit, liftE_ok]
  have hs1 : ivarSet "@count" (.int (n + 1)) c S0 = (.ok (.int (n + 1)), S1) := by
    simp [ivarSet, ivarSetO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, St.setHeap, S1, H1, fs1]
  have hf1 : fieldsGet H1 w = some fs1 := by
    simp -implicitDefEqProofs only [H1, fieldsGet]; rw [List.getElem?_set_self (by simp [H0]; omega)]
  have hrd : ∀ x, x ≠ "@count" → ivar x c S1 = (.ok (Env.lookup fs x), S1) := by
    intro x hx
    simp [ivar, ivarO, curRef, S1, S0, E0, selfKey, ctorKey, List.lookup, hf1, fs1, Env.lookup_put_of_ne _ _ hx]
  have hva : var "args" c S1 = (.ok (.ref "Array" L), S1) := by
    simp [var_run, S1, S0, E0, selfKey, Env.lookup, List.lookup]
  have hal : arrLit [Env.lookup fs "@name", .ref "Array" L] c S1 = (.ok (.ref "Array" (L + 1)), S2) := by
    simp [arrLit, allocO, S1, S2, H2, H1, H0, L]
  have hq2 : arrGet H2 q = some ys := by
    have : arrGet H1 q = some ys := by
      simp -implicitDefEqProofs only [H1, arrGet]; rw [List.getElem?_set_ne (Ne.symm hqw)]
      simpa [arrGet, H0] using arrGet_append_list hq [HeapObj.arr xs]
    exact arrGet_append_list this _
  have hpush : dispatch (table ms (k + 1)) (.ref "Array" q) "<<" [.ref "Array" (L + 1)] c S2 =
      (.ok (.ref "Array" q), S2.setHeap q (.arr (ys ++ [.ref "Array" (L + 1)]))) := by
    rw [dispatch_array, arr_shovel_run rfl hq2]
  have hb : denote (table ms (k + 1)) updM.body c S0 =
      (.ok (.ref "Array" q), S2.setHeap q (.arr (ys ++ [.ref "Array" (L + 1)]))) := by
    rw [show updM.body = Observable.Watcher.«update».body from rfl,
      Observable.Code.Watcher.«update_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Watcher.«update», RubyM.bind_run, hrc, hl1, bindO_ok, had, hs1,
      hrd "@out" (by decide), hout, hrd "@name" (by decide), hva, hal, hpush]
  have h := table_call_rest (k := k + 1) (r := "args") (vs := .ref "Watcher" w :: xs) hmu rfl (by simp [updM]) hb
    (by rfl)
  rw [h]
  simp [St.setHeap, S2, S0, H2, H1, H0, updHeap, L, fs1]

/-- `Watcher` の番地 `w` に `update(*xs)` を1回送った後のヒープ（`@count` が整数で1つ増やしても 64 bit に収まり、`@out` が
配列で、引数の配列 `A` とは別のときだけ）。 -/
def watcherStep (A : Nat) (xs : List Value) (h : Heap) (w : Nat) : Option Heap :=
  match fieldsGet h w with
  | some fs =>
    match Env.lookup fs "@count", Env.lookup fs "@out" with
    | .int n, .ref "Array" q =>
      match arrGet h q with
      | some ys => if 0 ≤ n ∧ n + 1 ≤ 9223372036854775807 ∧ q ≠ A then some (updHeap h w q fs n ys xs) else none
      | none => none
    | _, _ => none
  | none => none

/-- `Watcher` の並び `ws` に前から順に `update(*xs)` を送った後のヒープ。 -/
def watchersRun (A : Nat) (xs : List Value) : Heap → List Nat → Option Heap
  | h, [] => some h
  | h, w :: ws => (watcherStep A xs h w).bind (fun h1 => watchersRun A xs h1 ws)

theorem updHeap_get {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value} {i : Nat}
    (hi : i < h.length) (hw : i ≠ w) (hq : i ≠ q) : (updHeap h w q fs n ys xs)[i]? = h[i]? := by
  simp -implicitDefEqProofs only [updHeap]
  rw [List.getElem?_set_ne (Ne.symm hq), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hw),
    List.getElem?_append_left hi]

theorem updHeap_length {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value} :
    (updHeap h w q fs n ys xs).length = h.length + 2 := by
  simp [updHeap]

/-- **`Watcher` の並びに通知する**: Hash の組が、`Watcher` の並び `ws` のそれぞれと `:update` の組なら、`Notified` が成り立つ
（`notify_changed` の前提）。通知の後のヒープは `watchersRun`（各 `Watcher` の `@count` が1つ増え、`@out` の配列の末尾に
`[@name, args]` が足される）、出力は変わらない。 -/
theorem notified_watchers (ms : Methods) (k : Nat) (c : Ctx) (p A : Nat) (xs : List Value)
    (hmu : ms.find? (methodKey "Watcher" "update") = some updM)
    (hsp : notTaken ms (methodKey "Watcher" "%splat") = true) :
    ∀ (ws : List Nat) (h H' : Heap) (O : List String), hashObjKeyOk h "Watcher" = true →
      (∃ e, hashGet h p = some e) → (∃ zs, arrGet h A = some zs) → watchersRun A xs h ws = some H' →
      Notified ms (k + 2) c p A xs (ws.map fun w => (.ref "Watcher" w, .sym "update")) (h, O) (H', O) := by
  intro ws
  induction ws with
  | nil => intro h H' O _ _ _ hr; simp -implicitDefEqProofs only [watchersRun, Option.some.injEq] at hr; subst hr; exact .nil _
  | cons w ws ih =>
    intro h H' O hk ⟨e, he⟩ ⟨zs, hz⟩ hr
    simp -implicitDefEqProofs only [watchersRun] at hr
    cases hs : watcherStep A xs h w with
    | none => simp [hs] at hr
    | some h1 =>
    simp -implicitDefEqProofs only [hs, Option.bind_some] at hr
    unfold watcherStep at hs
    split at hs
    · rename_i fs hfs
      split at hs
      · rename_i n q hcn hout
        split at hs
        · rename_i ys hq
          split at hs
          · rename_i hc
            simp -implicitDefEqProofs only [Option.some.injEq] at hs
            subst hs
            have hwl : w < h.length := fieldsGet_lt hfs
            have hpl : p < h.length := by
              simp -implicitDefEqProofs only [hashGet] at he; split at he <;> simp_all; exact (List.getElem?_eq_some_iff.1 (by assumption)).1
            have hAl : A < h.length := by
              simp -implicitDefEqProofs only [arrGet] at hz; split at hz <;> simp_all; exact (List.getElem?_eq_some_iff.1 (by assumption)).1
            have hpw : p ≠ w := by rintro rfl; simp -implicitDefEqProofs only [hashGet, fieldsGet] at he hfs; split at he <;> simp_all
            have hpq : p ≠ q := by rintro rfl; simp -implicitDefEqProofs only [hashGet, arrGet] at he hq; split at he <;> simp_all
            have hAw : A ≠ w := by rintro rfl; simp -implicitDefEqProofs only [arrGet, fieldsGet] at hz hfs; split at hz <;> simp_all
            have hAq : A ≠ q := fun h' => hc.2.2 h'.symm
            have hgp : hashGet (updHeap h w q fs n ys xs) p = hashGet h p := by
              simp -implicitDefEqProofs only [hashGet, updHeap_get hpl hpw hpq]
            have hga : arrGet (updHeap h w q fs n ys xs) A = arrGet h A := by
              simp -implicitDefEqProofs only [arrGet, updHeap_get hAl hAw hAq]
            have hgw : h[w]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hfs; split at hfs <;> simp_all
            have hgq : h[q]? = some (.arr ys) := by simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
            have hk1 : hashObjKeyOk (updHeap h w q fs n ys xs) "Watcher" = true := by
              have hql : q < h.length := (List.getElem?_eq_some_iff.1 hgq).1
              have hqw : w ≠ q := by rintro rfl; rw [hgw] at hgq; cases hgq
              simp -implicitDefEqProofs only [updHeap]
              rw [hashObjKeyOk_set (o := .arr ys) (by
                  rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne hqw,
                    List.getElem?_append_left hql, hgq]) (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
                hashObjKeyOk_append (by simp [HeapObj.noMark]),
                hashObjKeyOk_set (o := .fields fs) (by rw [List.getElem?_append_left hwl, hgw]) (by simp [HeapObj.noMark])
                  (by simp [HeapObj.noMark]),
                hashObjKeyOk_append (by simp [HeapObj.noMark])]
              exact hk
            refine Notified.cons (v := .ref "Array" q) hk hsp (by decide) (by decide) hmu (fun s hsh hso => ?_) (by rw [hgp]) (by rw [hga])
              (ih _ _ O hk1 ⟨e, by rw [hgp, he]⟩ ⟨zs, by rw [hga, hz]⟩ hr)
            have hfit : Fits c.mode (n + 1) := fits_of_nonneg (by omega) hc.2.1
            rw [watcher_update ms k w q xs c s fs n ys hmu (hsh ▸ hfs) hcn hfit hout (hsh ▸ hq)]
            subst hsh; cases s; simp_all
          · simp at hs
        · simp at hs
      · simp at hs
    · simp at hs

/-- **`Watcher` だけを登録した `notify_observers`**: changed で、`@observer_peers` の組が `Watcher` の並び `ws` と `:update` なら、
`notify_observers(*xs)` は `ws` の前から順に `update(*xs)` を1回ずつ送り（`watchersRun`）、何も出力せずに false を返す。 -/
theorem notify_watchers (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fs' : List (String × Value)) (p : Nat) (ws : List Nat) (dd : Value) (m : Nat) (H' : Heap)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hmu : ms.find? (methodKey "Watcher" "update") = some updM)
    (hsp : notTaken ms (methodKey "Watcher" "%splat") = true)
    (hk : hashObjKeyOk st.heap T = true) (hkw : hashObjKeyOk st.heap "Watcher" = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash (ws.map fun w => (.ref "Watcher" w, .sym "update")) dd m))
    (hfuel : ws.length < c.fuel)
    (hrun : watchersRun st.heap.length xs
      ((st.heap ++ [HeapObj.arr xs]).set p (.hash (ws.map fun w => (.ref "Watcher" w, .sym "update")) dd (m + 1))) ws = some H')
    (hfo : fieldsGet H' o = some fs') :
    table ms (k + 3) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok (.bool false), { st with heap :=
        (H'.set p (.hash (ws.map fun w => (.ref "Watcher" w, .sym "update")) dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
  have hpl : p < st.heap.length := (List.getElem?_eq_some_iff.1 hp).1
  have hp1 : (st.heap ++ [HeapObj.arr xs])[p]? = some (.hash (ws.map fun w => (.ref "Watcher" w, .sym "update")) dd m) := by
    rw [List.getElem?_append_left hpl, hp]
  have hN := notified_watchers ms k c p st.heap.length xs hmu hsp ws _ H' st.out (by
      rw [hashObjKeyOk_set hp1 (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]), hashObjKeyOk_append (by simp [HeapObj.noMark])]
      exact hkw)
    ⟨_, by simp -implicitDefEqProofs only [hashGet]; rw [List.getElem?_set_self (by simp; omega)]⟩
    ⟨xs, by simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne (by omega)]; simp⟩ hrun
  have h := notify_changed ms T o (k + 1) xs c st fs fs' p _ dd m H' st.out hms hiv hk hfs hst hpe hp (by simpa using hfuel) hN hfo
  rw [show k + 3 = k + 1 + 2 by omega, h]

/-! ### 通知を1回受けると自分を外す `Quitter` の例 -/

/-- `Quitter#update` のメソッド表の項目。 -/
def quitM : MethodDef :=
  { name := methodKey "Quitter" "update", params := [selfKey], body := Observable.Quitter.«update».body, rest := some "args" }

theorem quitM_eq : ClassMember.toMethod "Quitter" (.defn Observable.Quitter.«update») = quitM := by
  simp [ClassMember.toMethod, quitM, Observable.Quitter.«update»]

/-- `Quitter#update(*args)` の前半を実行した後のヒープ: 引数の配列（番地 `h.length`）を末尾に足し、`@calls` を1つ増やし、
`@out`（番地 `q`、中身 `ys`）の末尾にその配列を足す。 -/
def quitHeap (h : Heap) (w q : Nat) (fs : List (String × Value)) (n : Int) (ys xs : List Value) : Heap :=
  ((h ++ [HeapObj.arr xs]).set w (.fields (Env.put fs "@calls" (.int (n + 1))))).set q (.arr (ys ++ [.ref "Array" h.length]))

theorem quitHeap_get {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value} {i : Nat}
    (hi : i < h.length) (hw : i ≠ w) (hq : i ≠ q) : (quitHeap h w q fs n ys xs)[i]? = h[i]? := by
  simp -implicitDefEqProofs only [quitHeap]
  rw [List.getElem?_set_ne (Ne.symm hq), List.getElem?_set_ne (Ne.symm hw), List.getElem?_append_left hi]

/-- **`Quitter#update(*args)`**: `@calls`（整数 `n`）を1つ増やし、`@out` の配列の末尾に引数の配列を足してから、
`@subject`（`include Observable` したクラス `T` のオブジェクト `o`）の `delete_observer(self)` を呼ぶ。自分が
`@observer_peers` に登録されていれば、その組を消して、呼ぶメソッドの名前 `v` を返す。通知の途中（Hash の `each` の数 `nn` が
0 でない）でもよい。 -/
theorem quitter_update (ms : Methods) (T : String) (o k w q : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fso : List (String × Value)) (n : Int) (ys : List Value) (p : Nat) (es : List (Value × Value)) (dd v : Value)
    (nn : Nat)
    (hmq : ms.find? (methodKey "Quitter" "update") = some quitM)
    (hmd : ms.find? (methodKey T "delete_observer") = some (delM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hw : fieldsGet st.heap w = some fs) (hcn : Env.lookup fs "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hout : Env.lookup fs "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys)
    (hsb : Env.lookup fs "@subject" = .ref T o) (how : o ≠ w)
    (hk : hashObjKeyOk st.heap T = true) (hkq : plainKeyOk st.heap "Quitter" = true)
    (hfo : fieldsGet st.heap o = some fso) (hpe : Env.lookup fso "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd nn)) (hv : hashLookup es (.ref "Quitter" w) = some v) :
    table ms (k + 3) (methodKey "Quitter" "update") (.ref "Quitter" w :: xs) c st =
      (.ok v, { st with heap := (quitHeap st.heap w q fs n ys xs).set p (.hash (hashErase es (.ref "Quitter" w)) dd nn) }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref "Quitter" w), ("args", .ref "Array" L)]
  let H0 : Heap := st.heap ++ [.arr xs]
  let S0 : St := { env := E0, out := st.out, heap := H0, frames := st.frames }
  let fs1 := Env.put fs "@calls" (.int (n + 1))
  let H1 : Heap := H0.set w (.fields fs1)
  let S1 : St := { S0 with heap := H1 }
  let H2 : Heap := H1.set q (.arr (ys ++ [.ref "Array" L]))
  let S2 : St := { S0 with heap := H2 }
  have hwl : w < L := fieldsGet_lt hw
  have hgw : st.heap[w]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hw; split at hw <;> simp_all
  have hgq : st.heap[q]? = some (.arr ys) := by simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
  have hgo : st.heap[o]? = some (.fields fso) := by simp -implicitDefEqProofs only [fieldsGet] at hfo; split at hfo <;> simp_all
  have hql : q < L := (List.getElem?_eq_some_iff.1 hgq).1
  have hol : o < L := (List.getElem?_eq_some_iff.1 hgo).1
  have hpl : p < L := (List.getElem?_eq_some_iff.1 hp).1
  have hqw : q ≠ w := by rintro rfl; rw [hgw] at hgq; cases hgq
  have hqo : q ≠ o := by rintro rfl; rw [hgo] at hgq; cases hgq
  have hpw : p ≠ w := by rintro rfl; rw [hgw] at hp; cases hp
  have hpq : p ≠ q := by rintro rfl; rw [hgq] at hp; cases hp
  have hpo : p ≠ o := by rintro rfl; rw [hgo] at hp; cases hp
  have hf0 : fieldsGet H0 w = some fs := fieldsGet_append_list hw _
  have hrc : ivar "@calls" c S0 = (.ok (.int n), S0) := by
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, hcn]
  have hl1 : lit 1 c S0 = (.ok (.int 1), S0) := lit_run (fits_of_nonneg (by decide) (by decide))
  have had : binop .add (.int n) (.int 1) c S0 = (.ok (.int (n + 1)), S0) := by
    rw [binop_int, evalBinOp_add hfit, liftE_ok]
  have hs1 : ivarSet "@calls" (.int (n + 1)) c S0 = (.ok (.int (n + 1)), S1) := by
    simp [ivarSet, ivarSetO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, St.setHeap, S1, H1, fs1]
  have hf1 : fieldsGet H1 w = some fs1 := by
    simp -implicitDefEqProofs only [H1, fieldsGet]; rw [List.getElem?_set_self (by simp [H0]; omega)]
  have hf2 : fieldsGet H2 w = some fs1 := by
    simp -implicitDefEqProofs only [H2, fieldsGet]; rw [List.getElem?_set_ne hqw]; simpa [fieldsGet] using hf1
  have hrd1 : ivar "@out" c S1 = (.ok (.ref "Array" q), S1) := by
    simp [ivar, ivarO, curRef, S1, S0, E0, selfKey, ctorKey, List.lookup, hf1, fs1, Env.lookup_put_of_ne _ _ (by decide : "@out" ≠ "@calls"), hout]
  have hva : var "args" c S1 = (.ok (.ref "Array" L), S1) := by
    simp [var_run, S1, S0, E0, selfKey, Env.lookup, List.lookup]
  have hq1 : arrGet H1 q = some ys := by
    simp -implicitDefEqProofs only [H1, arrGet]; rw [List.getElem?_set_ne hqw.symm]
    simpa [arrGet, H0] using arrGet_append_list hq [HeapObj.arr xs]
  have hpush : dispatch (table ms (k + 2)) (.ref "Array" q) "<<" [.ref "Array" L] c S1 =
      (.ok (.ref "Array" q), S2) := by
    rw [dispatch_array, arr_shovel_run rfl hq1]; rfl
  have hrd2 : ivar "@subject" c S2 = (.ok (.ref T o), S2) := by
    simp [ivar, ivarO, curRef, S2, S0, E0, selfKey, ctorKey, List.lookup, hf2, fs1, Env.lookup_put_of_ne _ _ (by decide : "@subject" ≠ "@calls"), hsb]
  have hsf : selfVal c S2 = (.ok (.ref "Quitter" w), S2) := by
    simp [selfVal, evalSelf, S2, S0, E0, selfKey, liftE, List.lookup]
  -- `delete_observer(self)` を呼ぶときのヒープ
  have hg2 : ∀ i, i < L → i ≠ w → i ≠ q → H2[i]? = st.heap[i]? := by
    intro i hi h1 h2
    simp -implicitDefEqProofs only [H2, H1, H0]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1), List.getElem?_append_left hi]
  have hi2 : ∀ C, keyInfo H2 C = keyInfo st.heap C := by
    intro C
    simp -implicitDefEqProofs only [H2, H1, H0]
    rw [keyInfo_set (o := .arr ys) (by
        rw [List.getElem?_set_ne (Ne.symm hqw), List.getElem?_append_left hql, hgq]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_set (o := .fields fs) (by rw [List.getElem?_append_left hwl, hgw]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark])]
  have hk2 : ∀ C, hashObjKeyOk H2 C = hashObjKeyOk st.heap C := fun C => congrArg Prod.fst (hi2 C)
  have hdel := delete_observer_some ms T o k "Quitter" w c S2 fso p es dd v nn hmd hiv (by rw [hk2]; exact hk)
    (by simp -implicitDefEqProofs only [fieldsGet, S2]; rw [hg2 o hol how hqo.symm, hgo]) hpe (by simp -implicitDefEqProofs only [S2]; rw [hg2 p hpl hpw hpq, hp])
    (by rw [plainKeyOk, hi2]; exact hkq) hv
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hdsp : dispatch (table ms (k + 2)) (.ref T o) "delete_observer" [.ref "Quitter" w] c S2 =
      (.ok v, { S2 with heap := H2.set p (.hash (hashErase es (.ref "Quitter" w)) dd nn) }) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4]; exact hdel
  have hb : denote (table ms (k + 2)) quitM.body c S0 =
      (.ok v, { S2 with heap := H2.set p (.hash (hashErase es (.ref "Quitter" w)) dd nn) }) := by
    rw [show quitM.body = Observable.Quitter.«update».body from rfl, Observable.Code.Quitter.«update_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Quitter.«update», RubyM.bind_run, hrc, hl1, bindO_ok, had, hs1, hrd1, hva, hpush, hrd2,
      hsf, hdsp]
  have h := table_call_rest (k := k + 2) (r := "args") (vs := .ref "Quitter" w :: xs) hmq rfl (by simp [quitM]) hb
    (by rfl)
  rw [h]
  simp [S2, S0, H2, H1, H0, quitHeap, L, fs1]

/-- 呼ばれる側が Hash を変えない `Notified` の前後で、Hash の組は同じ。 -/
theorem Notified.hashGet_eq {ms : Methods} {k : Nat} {c : Ctx} {p A : Nat} {xs : List Value}
    {ps : List (Value × Value)} {h h2 : Heap × List String} (hN : Notified ms k c p A xs ps h h2) :
    hashGet h2.1 p = hashGet h.1 p := by
  induction hN with
  | nil => rfl
  | cons _ _ _ _ _ _ hgp _ _ ih => rw [ih, hgp]

/-- `Watcher` だけを登録した Hash と `Quitter` 1つの組のキーは重ならない。 -/
theorem quitter_watchers_nodup {w : Nat} {ws : List Nat} (hnd : ws.Nodup) :
    ((((.ref "Quitter" w, .sym "update") :: ws.map fun x => (.ref "Watcher" x, .sym "update")) :
      List (Value × Value)).map Prod.fst).Nodup := by
  simp -implicitDefEqProofs only [List.map_cons, List.map_map]
  refine List.nodup_cons.2 ⟨by simp [Function.comp_def], ?_⟩
  exact List.Pairwise.map _ (fun a b hab heq => hab (by simpa using heq)) hnd

/-- **途中で1つ外れても、残りの観測する側には通知する**: changed で、`@observer_peers` の組が、先頭の `Quitter`（番地 `w`）と、
その後の `Watcher` の並び `ws`（どれも `:update`）なら、`notify_observers(*xs)` は、まず `Quitter` に通知し（`Quitter` は
`delete_observer(self)` で自分の組を消す）、その後も `Watcher` を1つも飛ばさずに前から順に `update(*xs)` を送り
（`watchersRun`）、false を返す。`@observer_peers` には `Watcher` の組だけが残る。
CRuby は繰り返しの間に消えた組に印をつけるので、次の組を飛ばさない（Spinel 2026.10.25 は組を詰めるので、次の `Watcher` を飛ばす。
tests/programs/spinel_bug_hash_delete_during_each.rb）。 -/
theorem notify_quitter_watchers (ms : Methods) (T : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fs' fw : List (String × Value)) (p w q : Nat) (n : Int) (ys : List Value) (ws : List Nat) (dd : Value) (m : Nat)
    (H' : Heap)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hmd : ms.find? (methodKey T "delete_observer") = some (delM T))
    (hmq : ms.find? (methodKey "Quitter" "update") = some quitM)
    (hsq : notTaken ms (methodKey "Quitter" "%splat") = true)
    (hmu : ms.find? (methodKey "Watcher" "update") = some updM)
    (hsp : notTaken ms (methodKey "Watcher" "%splat") = true)
    (hk : hashObjKeyOk st.heap T = true) (hkq : plainKeyOk st.heap "Quitter" = true)
    (hkw : hashObjKeyOk st.heap "Watcher" = true)
    (hfs : fieldsGet st.heap o = some fs) (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash ((.ref "Quitter" w, .sym "update") :: ws.map fun x => (.ref "Watcher" x, .sym "update")) dd m))
    (hnd : ws.Nodup) (hfuel : ws.length + 1 < c.fuel)
    (hw : fieldsGet st.heap w = some fw) (hcn : Env.lookup fw "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hout : Env.lookup fw "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys)
    (hsb : Env.lookup fw "@subject" = .ref T o) (how : o ≠ w)
    (hrun : watchersRun st.heap.length xs
      ((quitHeap ((st.heap ++ [HeapObj.arr xs]).set p
          (.hash ((.ref "Quitter" w, .sym "update") :: ws.map fun x => (.ref "Watcher" x, .sym "update")) dd (m + 1)))
        w q fw n ys xs).set p (.hash (ws.map fun x => (.ref "Watcher" x, .sym "update")) dd (m + 1))) ws = some H')
    (hfo : fieldsGet H' o = some fs') :
    table ms (k + 4) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.ok (.bool false),
        { st with heap := (H'.set p (.hash (ws.map fun x => (.ref "Watcher" x, .sym "update")) dd m)).set o (.fields (Env.put fs' "@observer_state" (.bool false))) }) := by
  let L := st.heap.length
  let rs : List (Value × Value) := ws.map fun x => (.ref "Watcher" x, .sym "update")
  let es : List (Value × Value) := (.ref "Quitter" w, .sym "update") :: rs
  let h0 : Heap := (st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1))
  let h1 : Heap := (quitHeap h0 w q fw n ys xs).set p (.hash rs dd (m + 1))
  have hpl : p < L := (List.getElem?_eq_some_iff.1 hp).1
  have hgw : st.heap[w]? = some (.fields fw) := by simp -implicitDefEqProofs only [fieldsGet] at hw; split at hw <;> simp_all
  have hgq : st.heap[q]? = some (.arr ys) := by simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
  have hgo : st.heap[o]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hfs; split at hfs <;> simp_all
  have hwl : w < L := (List.getElem?_eq_some_iff.1 hgw).1
  have hql : q < L := (List.getElem?_eq_some_iff.1 hgq).1
  have hol : o < L := (List.getElem?_eq_some_iff.1 hgo).1
  have hpw : p ≠ w := by rintro rfl; rw [hgw] at hp; cases hp
  have hpq : p ≠ q := by rintro rfl; rw [hgq] at hp; cases hp
  have hpo : p ≠ o := by rintro rfl; rw [hgo] at hp; cases hp
  have hqw : q ≠ w := by rintro rfl; rw [hgw] at hgq; cases hgq
  have hg0 : ∀ i, i < L → i ≠ p → h0[i]? = st.heap[i]? := by
    intro i hi hip; simp -implicitDefEqProofs only [h0]; rw [List.getElem?_set_ne (Ne.symm hip), List.getElem?_append_left hi]
  have hl0 : h0.length = L + 1 := by simp [h0, L]
  have hp0 : h0[p]? = some (.hash es dd (m + 1)) := by simp -implicitDefEqProofs only [h0]; rw [List.getElem?_set_self (by simp; omega)]
  have hi0 : ∀ C, keyInfo h0 C = keyInfo st.heap C := by
    intro C; simp -implicitDefEqProofs only [h0]
    rw [keyInfo_set (o := .hash es dd m) (by rw [List.getElem?_append_left hpl, hp]) (by simp [HeapObj.noMark])
      (by simp [HeapObj.noMark]), keyInfo_append (by simp [HeapObj.noMark])]
  have hk0 : ∀ C, hashObjKeyOk h0 C = hashObjKeyOk st.heap C := fun C => congrArg Prod.fst (hi0 C)
  -- `Quitter` の後のヒープ `h1`
  have hgq0 : h0[q]? = some (.arr ys) := by rw [hg0 q hql hpq.symm, hgq]
  have hgw0 : h0[w]? = some (.fields fw) := by rw [hg0 w hwl hpw.symm, hgw]
  have hi1 : ∀ C, keyInfo h1 C = keyInfo st.heap C := by
    intro C; simp -implicitDefEqProofs only [h1, quitHeap]
    rw [keyInfo_set (o := .hash es dd (m + 1)) (by
        rw [List.getElem?_set_ne (Ne.symm hpq), List.getElem?_set_ne (Ne.symm hpw), List.getElem?_append_left (by omega), hp0])
        (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
      keyInfo_set (o := .arr ys) (by
        rw [List.getElem?_set_ne hqw.symm, List.getElem?_append_left (by omega), hgq0]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_set (o := .fields fw) (by rw [List.getElem?_append_left (by omega), hgw0]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark]), hi0]
  have hk1 : ∀ C, hashObjKeyOk h1 C = hashObjKeyOk st.heap C := fun C => congrArg Prod.fst (hi1 C)
  have hql1 : (quitHeap h0 w q fw n ys xs).length = L + 2 := by simp [quitHeap, hl0]
  have hgp1 : hashGet h1 p = some (rs, dd, m + 1) := by
    simp -implicitDefEqProofs only [hashGet, h1]; rw [List.getElem?_set_self (by omega)]
  have hga0 : arrGet h0 L = some xs := by
    simp -implicitDefEqProofs only [arrGet, h0]; rw [List.getElem?_set_ne (by omega)]; simp [L]
  have hga1 : arrGet h1 L = arrGet h0 L := by
    simp -implicitDefEqProofs only [arrGet, h1]; rw [List.getElem?_set_ne (by omega), quitHeap_get (by omega) (by omega) (by omega)]
  have hv : hashLookup es (.ref "Quitter" w) = some (.sym "update") := by
    simp [es, hashLookup, keyNorm]
  have her : hashErase es (.ref "Quitter" w) = rs := by
    simp -implicitDefEqProofs only [es, rs, hashErase, keyNorm, List.filter_cons, List.filter_map]
    simp -implicitDefEqProofs only [Function.comp_def]
    simp [List.filter_eq_self.2]
  -- 残りの `Watcher` への通知
  have hNw := notified_watchers ms (k + 1) c p L xs hmu hsp ws h1 H' st.out (by rw [hk1]; exact hkw)
    ⟨_, hgp1⟩ ⟨xs, by rw [hga1, hga0]⟩ hrun
  have hpH : H'[p]? = some (.hash rs dd (m + 1)) := by
    have := hNw.hashGet_eq; simp only at this; rw [hgp1] at this
    simp -implicitDefEqProofs only [hashGet] at this; split at this <;> simp_all
  have hND : NotifiedD ms (k + 3) c p L xs dd (m + 1) es (h0, st.out) (H', st.out) := by
    refine .cons (v := .sym "update") (es := es) (es' := rs) (h1 := (h1, st.out)) (by simp [hashGet, hp0]) (List.mem_cons_self ..)
      (by rw [hk0]; exact keyOk_of_plain hkq) hsq (by decide) (by decide) hmq (fun s hsh hso => ?_) hgp1 (List.sublist_cons_self _ _)
      (by rw [hga1]) (NotifiedD.of_notified hNw hgp1 (fun _ h => h))
    have hq' := quitter_update ms T o k w q xs c s fw fs n ys p es dd (.sym "update") (m + 1) hmq hmd hiv
      (by simp -implicitDefEqProofs only [fieldsGet, hsh]; rw [hgw0]) hcn hfit hout (by simp -implicitDefEqProofs only [arrGet, hsh]; rw [hgq0]) hsb how
      (by rw [hsh, hk0]; exact hk) (by rw [plainKeyOk, hsh, hi0]; exact hkq) (by simp -implicitDefEqProofs only [fieldsGet, hsh]; rw [hg0 o hol hpo.symm, hgo])
      hpe (by rw [hsh]; exact hp0) hv
    rw [hq', her, hsh, ← hso]
  have h := notify_changed_del ms T o (k + 2) xs c st fs fs' p es rs dd m H' st.out hms hiv hk hfs hst hpe hp
    (quitter_watchers_nodup hnd) (by simpa [es, rs] using hfuel) hND hpH hfo
  rw [show k + 4 = k + 2 + 2 by omega, h]

/-! ### 通知を受けると後ろの観測する側の呼ぶメソッドを変える `Switcher` の例 -/

/-- `Watcher#deliver` のメソッド表の項目。 -/
def dlvM : MethodDef :=
  { name := methodKey "Watcher" "deliver", params := [selfKey, "item"], body := Observable.Watcher.«deliver».body }

theorem dlvM_eq : ClassMember.toMethod "Watcher" (.defn Observable.Watcher.«deliver») = dlvM := by
  simp [ClassMember.toMethod, dlvM, Observable.Watcher.«deliver»]

/-- `Watcher#deliver(item)` を呼んだ後のヒープ: 組 `[@name, :deliver, item]` を末尾に足し、`@out`（番地 `q`、中身 `ys`）の
末尾にその組を足す。 -/
def dlvHeap (h : Heap) (q : Nat) (fs : List (String × Value)) (ys : List Value) (x : Value) : Heap :=
  (h ++ [HeapObj.arr [Env.lookup fs "@name", .sym "deliver", x]]).set q (.arr (ys ++ [.ref "Array" h.length]))

/-- **`Watcher#deliver(item)`**: `@out` の配列の末尾に `[@name, :deliver, item]` を足して、その配列を返す。出力はしない。 -/
theorem watcher_deliver (ms : Methods) (k w q : Nat) (x : Value) (c : Ctx) (st : St) (fs : List (String × Value))
    (ys : List Value)
    (hmd : ms.find? (methodKey "Watcher" "deliver") = some dlvM)
    (hw : fieldsGet st.heap w = some fs) (hout : Env.lookup fs "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys) :
    table ms (k + 2) (methodKey "Watcher" "deliver") [.ref "Watcher" w, x] c st =
      (.ok (.ref "Array" q), { st with heap := dlvHeap st.heap q fs ys x }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref "Watcher" w), ("item", x)]
  let S0 : St := { st with env := E0 }
  let H1 : Heap := st.heap ++ [.arr [Env.lookup fs "@name", .sym "deliver", x]]
  let S1 : St := { S0 with heap := H1 }
  have hrd : ∀ y, ivar y c S0 = (.ok (Env.lookup fs y), S0) := by
    intro y; simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hw]
  have hvi : var "item" c S0 = (.ok x, S0) := by simp [var_run, S0, E0, selfKey, Env.lookup, List.lookup]
  have hal : arrLit [Env.lookup fs "@name", .sym "deliver", x] c S0 = (.ok (.ref "Array" L), S1) := by
    simp [arrLit, allocO, S0, S1, H1, L]
  have hpush : dispatch (table ms (k + 1)) (.ref "Array" q) "<<" [.ref "Array" L] c S1 =
      (.ok (.ref "Array" q), S1.setHeap q (.arr (ys ++ [.ref "Array" L]))) := by
    rw [dispatch_array, arr_shovel_run rfl (arrGet_append_list hq _)]
  have hb : denote (table ms (k + 1)) dlvM.body c { st with env := dlvM.params.zip [.ref "Watcher" w, x] } =
      (.ok (.ref "Array" q), S1.setHeap q (.arr (ys ++ [.ref "Array" L]))) := by
    rw [show dlvM.body = Observable.Watcher.«deliver».body from rfl, Observable.Code.Watcher.«deliver_eq»]
    show Observable.Code.Watcher.«deliver» (table ms (k + 1)) c S0 = _
    simp -implicitDefEqProofs only [Observable.Code.Watcher.«deliver», RubyM.bind_run, hrd, hout, bindO_ok, symLit_run, hvi, hal, hpush]
  rw [table_call hmd rfl hb (by rfl)]
  simp [St.setHeap, S1, S0, H1, dlvHeap, L]

/-- `Switcher#update` のメソッド表の項目。 -/
def swM : MethodDef :=
  { name := methodKey "Switcher" "update", params := [selfKey], body := Observable.Switcher.«update».body, rest := some "args" }

theorem swM_eq : ClassMember.toMethod "Switcher" (.defn Observable.Switcher.«update») = swM := by
  simp [ClassMember.toMethod, swM, Observable.Switcher.«update»]

/-- `Switcher#update(*args)` の前半を実行した後のヒープ: 引数の配列（番地 `h.length`）と組 `[:switch, args]`（番地 `h.length + 1`）を
末尾に足し、`@calls` を1つ増やし、`@out`（番地 `q`、中身 `ys`）の末尾に組を足す。 -/
def swHeap (h : Heap) (w q : Nat) (fs : List (String × Value)) (n : Int) (ys xs : List Value) : Heap :=
  (((h ++ [HeapObj.arr xs]).set w (.fields (Env.put fs "@calls" (.int (n + 1))))) ++
    [HeapObj.arr [.sym "switch", .ref "Array" h.length]]).set q (.arr (ys ++ [.ref "Array" (h.length + 1)]))

theorem swHeap_get {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value} {i : Nat}
    (hi : i < h.length) (hw : i ≠ w) (hq : i ≠ q) : (swHeap h w q fs n ys xs)[i]? = h[i]? := by
  simp -implicitDefEqProofs only [swHeap]
  rw [List.getElem?_set_ne (Ne.symm hq), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hw),
    List.getElem?_append_left hi]

/-- **`Switcher#update(*args)`**: `@calls`（整数 `n`）を1つ増やし、`@out` の配列の末尾に `[:switch, args]` を足してから、
`@subject`（`include Observable` したクラス `T` のオブジェクト `o`）の `add_observer(@target, :deliver)` を呼ぶ。`@target`
（クラス `C` のオブジェクト `t`）が `deliver` を持つなら、`@observer_peers[@target] = :deliver` をして（`hashInsert`）`:deliver` を
返す。通知の途中（Hash の `each` の数 `nn` が 0 でない）では、`@target` が登録済みのときだけ（呼ぶメソッドを書き換える）。 -/
theorem switcher_update (ms : Methods) (T C : String) (o k w q t : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fso : List (String × Value)) (n : Int) (ys : List Value) (p : Nat) (es : List (Value × Value)) (dd : Value)
    (nn : Nat) (d : MethodDef)
    (hms : ms.find? (methodKey "Switcher" "update") = some swM)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hfd : ms.find? (methodKey C "deliver") = some d)
    (hw : fieldsGet st.heap w = some fs) (hcn : Env.lookup fs "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hout : Env.lookup fs "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys)
    (hsb : Env.lookup fs "@subject" = .ref T o) (htg : Env.lookup fs "@target" = .ref C t) (how : o ≠ w)
    (hk : hashObjKeyOk st.heap T = true) (hkc : plainKeyOk st.heap C = true)
    (hfo : fieldsGet st.heap o = some fso) (hpe : Env.lookup fso "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd nn)) (hok : nn = 0 ∨ (hashLookup es (.ref C t)).isSome = true) :
    table ms (k + 3) (methodKey "Switcher" "update") (.ref "Switcher" w :: xs) c st =
      (.ok (.sym "deliver"),
        { st with heap := (swHeap st.heap w q fs n ys xs).set p (.hash (hashInsert es (.ref C t) (.sym "deliver")) dd nn) }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref "Switcher" w), ("args", .ref "Array" L)]
  let H0 : Heap := st.heap ++ [.arr xs]
  let S0 : St := { env := E0, out := st.out, heap := H0, frames := st.frames }
  let fs1 := Env.put fs "@calls" (.int (n + 1))
  let H1 : Heap := H0.set w (.fields fs1)
  let S1 : St := { S0 with heap := H1 }
  let H2 : Heap := H1 ++ [.arr [.sym "switch", .ref "Array" L]]
  let S2 : St := { S0 with heap := H2 }
  let H3 : Heap := H2.set q (.arr (ys ++ [.ref "Array" (L + 1)]))
  let S3 : St := { S0 with heap := H3 }
  have hwl : w < L := fieldsGet_lt hw
  have hgw : st.heap[w]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hw; split at hw <;> simp_all
  have hgq : st.heap[q]? = some (.arr ys) := by simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
  have hgo : st.heap[o]? = some (.fields fso) := by simp -implicitDefEqProofs only [fieldsGet] at hfo; split at hfo <;> simp_all
  have hql : q < L := (List.getElem?_eq_some_iff.1 hgq).1
  have hol : o < L := (List.getElem?_eq_some_iff.1 hgo).1
  have hpl : p < L := (List.getElem?_eq_some_iff.1 hp).1
  have hqw : q ≠ w := by rintro rfl; rw [hgw] at hgq; cases hgq
  have hqo : q ≠ o := by rintro rfl; rw [hgo] at hgq; cases hgq
  have hpw : p ≠ w := by rintro rfl; rw [hgw] at hp; cases hp
  have hpq : p ≠ q := by rintro rfl; rw [hgq] at hp; cases hp
  have hf0 : fieldsGet H0 w = some fs := fieldsGet_append_list hw _
  have hrc : ivar "@calls" c S0 = (.ok (.int n), S0) := by
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, hcn]
  have hl1 : lit 1 c S0 = (.ok (.int 1), S0) := lit_run (fits_of_nonneg (by decide) (by decide))
  have had : binop .add (.int n) (.int 1) c S0 = (.ok (.int (n + 1)), S0) := by
    rw [binop_int, evalBinOp_add hfit, liftE_ok]
  have hs1 : ivarSet "@calls" (.int (n + 1)) c S0 = (.ok (.int (n + 1)), S1) := by
    simp [ivarSet, ivarSetO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, St.setHeap, S1, H1, fs1]
  have hf1 : fieldsGet H1 w = some fs1 := by
    simp -implicitDefEqProofs only [H1, fieldsGet]; rw [List.getElem?_set_self (by simp [H0]; omega)]
  have hf3 : fieldsGet H3 w = some fs1 := by
    simp -implicitDefEqProofs only [H3, fieldsGet]; rw [List.getElem?_set_ne hqw, List.getElem?_append_left (by simp [H1, H0]; omega)]
    simpa [fieldsGet] using hf1
  have hrd1 : ivar "@out" c S1 = (.ok (.ref "Array" q), S1) := by
    simp [ivar, ivarO, curRef, S1, S0, E0, selfKey, ctorKey, List.lookup, hf1, fs1, Env.lookup_put_of_ne _ _ (by decide : "@out" ≠ "@calls"), hout]
  have hva : var "args" c S1 = (.ok (.ref "Array" L), S1) := by
    simp [var_run, S1, S0, E0, selfKey, Env.lookup, List.lookup]
  have hal : arrLit [.sym "switch", .ref "Array" L] c S1 = (.ok (.ref "Array" (L + 1)), S2) := by
    simp [arrLit, allocO, S1, S2, H2, H1, H0, L]
  have hq2 : arrGet H2 q = some ys := by
    have : arrGet H1 q = some ys := by
      simp -implicitDefEqProofs only [H1, arrGet]; rw [List.getElem?_set_ne (Ne.symm hqw)]
      simpa [arrGet, H0] using arrGet_append_list hq [HeapObj.arr xs]
    exact arrGet_append_list this _
  have hpush : dispatch (table ms (k + 2)) (.ref "Array" q) "<<" [.ref "Array" (L + 1)] c S2 =
      (.ok (.ref "Array" q), S3) := by
    rw [dispatch_array, arr_shovel_run rfl hq2]; rfl
  have hrd3 : ∀ y, y ≠ "@calls" → ivar y c S3 = (.ok (Env.lookup fs y), S3) := by
    intro y hy
    simp [ivar, ivarO, curRef, S3, S0, E0, selfKey, ctorKey, List.lookup, hf3, fs1, Env.lookup_put_of_ne _ _ hy]
  -- `add_observer(@target, :deliver)` を呼ぶときのヒープ
  have hg3 : ∀ i, i < L → i ≠ w → i ≠ q → H3[i]? = st.heap[i]? := by
    intro i hi h1 h2
    simp -implicitDefEqProofs only [H3, H2, H1, H0]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm h1),
      List.getElem?_append_left hi]
  have hi3 : ∀ C', keyInfo H3 C' = keyInfo st.heap C' := by
    intro C'
    simp -implicitDefEqProofs only [H3, H2, H1, H0]
    rw [keyInfo_set (o := .arr ys) (by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hqw), List.getElem?_append_left hql, hgq])
        (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark]),
      keyInfo_set (o := .fields fs) (by rw [List.getElem?_append_left hwl, hgw]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark])]
  have hk3 : ∀ C', hashObjKeyOk H3 C' = hashObjKeyOk st.heap C' := fun C' => congrArg Prod.fst (hi3 C')
  have hadd := add_observer_ins ms T o k C "deliver" t c S3 fso p es dd nn d hma hiv hrt (by rw [hk3]; exact hk)
    (by simp -implicitDefEqProofs only [fieldsGet, S3]; rw [hg3 o hol how hqo.symm, hgo]) hpe (by simp -implicitDefEqProofs only [S3]; rw [hg3 p hpl hpw hpq, hp])
    (by rw [plainKeyOk, hi3]; exact hkc) (by decide) (by decide) hfd hok
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hdsp : dispatch (table ms (k + 2)) (.ref T o) "add_observer" [.ref C t, .sym "deliver"] c S3 =
      (.ok (.sym "deliver"), { S3 with heap := H3.set p (.hash (hashInsert es (.ref C t) (.sym "deliver")) dd nn) }) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4]; exact hadd
  have hb : denote (table ms (k + 2)) swM.body c S0 =
      (.ok (.sym "deliver"), { S3 with heap := H3.set p (.hash (hashInsert es (.ref C t) (.sym "deliver")) dd nn) }) := by
    rw [show swM.body = Observable.Switcher.«update».body from rfl, Observable.Code.Switcher.«update_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Switcher.«update», RubyM.bind_run, hrc, hl1, bindO_ok, had, hs1, hrd1, symLit_run, hva, hal,
      hpush, hrd3 "@subject" (by decide), hsb, hrd3 "@target" (by decide), htg, hdsp]
  have h := table_call_rest (k := k + 2) (r := "args") (vs := .ref "Switcher" w :: xs) hms rfl (by simp [swM]) hb
    (by rfl)
  rw [h]
  simp [S3, S0, H3, H2, H1, H0, swHeap, L, fs1]

theorem swHeap_length {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value} :
    (swHeap h w q fs n ys xs).length = h.length + 2 := by
  simp [swHeap]

theorem dlvHeap_get {h : Heap} {q : Nat} {fs : List (String × Value)} {ys : List Value} {x : Value} {i : Nat}
    (hi : i < h.length) (hq : i ≠ q) : (dlvHeap h q fs ys x)[i]? = h[i]? := by
  simp -implicitDefEqProofs only [dlvHeap]
  rw [List.getElem?_set_ne (Ne.symm hq), List.getElem?_append_left hi]

/-- **通知の途中で、後ろの観測する側の呼ぶメソッドが変わる**: changed で、`@observer_peers` の組が、先頭の `Switcher`（番地 `w`、
`@target` は番地 `v` の `Watcher`）と、その `Watcher` の2つ（どちらも `:update`）なら、`notify_observers(x)` は、まず
`Switcher` に通知し（`Switcher` は `add_observer(@target, :deliver)` で `Watcher` の組の値を `:deliver` に書き換える）、
次の `Watcher` には書き換えた後の `deliver(x)` を送って、false を返す。`Switcher` と `Watcher` の `@out` が同じ配列（番地 `q`）なら、
その配列の末尾に `[:switch, [x]]`（番地 `L + 2`。`[x]` は番地 `L + 1`）、`[@name, :deliver, x]`（番地 `L + 3`）がこの順に
足され、`@observer_peers` には `Switcher` と `:update`、`Watcher` と `:deliver` の組が残る（`L` は呼ぶ前のヒープの長さ）。
CRuby・Spinel とも同じ（tests/programs/observable.rb の最後）。 -/
theorem notify_switcher_watcher (ms : Methods) (T : String) (o k : Nat) (x : Value) (c : Ctx) (st : St)
    (fs fw fv : List (String × Value)) (p w v q : Nat) (n : Int) (ys : List Value) (dd : Value) (m : Nat)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hsw : ms.find? (methodKey "Switcher" "update") = some swM)
    (hss : notTaken ms (methodKey "Switcher" "%splat") = true)
    (hmd : ms.find? (methodKey "Watcher" "deliver") = some dlvM)
    (hsv : notTaken ms (methodKey "Watcher" "%splat") = true)
    (hrt : notTaken ms (methodKey "Watcher" "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hks : hashObjKeyOk st.heap "Switcher" = true)
    (hkw : plainKeyOk st.heap "Watcher" = true)
    (hfs : fieldsGet st.heap o = some fs) (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash [(.ref "Switcher" w, .sym "update"), (.ref "Watcher" v, .sym "update")] dd m))
    (hfuel : 2 < c.fuel)
    (hw : fieldsGet st.heap w = some fw) (hcn : Env.lookup fw "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hout : Env.lookup fw "@out" = .ref "Array" q) (hq : arrGet st.heap q = some ys)
    (hsb : Env.lookup fw "@subject" = .ref T o) (htg : Env.lookup fw "@target" = .ref "Watcher" v) (how : o ≠ w)
    (hv : fieldsGet st.heap v = some fv) (hvo : Env.lookup fv "@out" = .ref "Array" q) (hvw : v ≠ w) :
    ∃ H, table ms (k + 4) (methodKey T "notify_observers") [.ref T o, x] c st = (.ok (.bool false), { st with heap := H }) ∧
      hashGet H p = some ([(.ref "Switcher" w, .sym "update"), (.ref "Watcher" v, .sym "deliver")], dd, m) ∧
      arrGet H q = some (ys ++ [.ref "Array" (st.heap.length + 2), .ref "Array" (st.heap.length + 3)]) ∧
      arrGet H (st.heap.length + 1) = some [x] ∧
      arrGet H (st.heap.length + 2) = some [.sym "switch", .ref "Array" (st.heap.length + 1)] ∧
      arrGet H (st.heap.length + 3) = some [Env.lookup fv "@name", .sym "deliver", x] := by
  let L := st.heap.length
  let es : List (Value × Value) := [(.ref "Switcher" w, .sym "update"), (.ref "Watcher" v, .sym "update")]
  let es1 : List (Value × Value) := [(.ref "Switcher" w, .sym "update"), (.ref "Watcher" v, .sym "deliver")]
  let h0 : Heap := (st.heap ++ [HeapObj.arr [x]]).set p (.hash es dd (m + 1))
  let h1 : Heap := (swHeap h0 w q fw n ys [x]).set p (.hash es1 dd (m + 1))
  let h2 : Heap := dlvHeap h1 q fv (ys ++ [.ref "Array" (L + 2)]) x
  have hgw : st.heap[w]? = some (.fields fw) := by simp -implicitDefEqProofs only [fieldsGet] at hw; split at hw <;> simp_all
  have hgv : st.heap[v]? = some (.fields fv) := by simp -implicitDefEqProofs only [fieldsGet] at hv; split at hv <;> simp_all
  have hgq : st.heap[q]? = some (.arr ys) := by simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
  have hgo : st.heap[o]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hfs; split at hfs <;> simp_all
  have hpl : p < L := (List.getElem?_eq_some_iff.1 hp).1
  have hwl : w < L := (List.getElem?_eq_some_iff.1 hgw).1
  have hvl : v < L := (List.getElem?_eq_some_iff.1 hgv).1
  have hql : q < L := (List.getElem?_eq_some_iff.1 hgq).1
  have hol : o < L := (List.getElem?_eq_some_iff.1 hgo).1
  have hpw : p ≠ w := by rintro rfl; rw [hgw] at hp; cases hp
  have hpv : p ≠ v := by rintro rfl; rw [hgv] at hp; cases hp
  have hpq : p ≠ q := by rintro rfl; rw [hgq] at hp; cases hp
  have hpo : p ≠ o := by rintro rfl; rw [hgo] at hp; cases hp
  have hqw : q ≠ w := by rintro rfl; rw [hgw] at hgq; cases hgq
  have hqv : q ≠ v := by rintro rfl; rw [hgv] at hgq; cases hgq
  have hqo : q ≠ o := by rintro rfl; rw [hgo] at hgq; cases hgq
  have hl0 : h0.length = L + 1 := by simp [h0, L]
  have hl1 : h1.length = L + 3 := by simp -implicitDefEqProofs only [h1, List.length_set, swHeap_length, hl0]
  have hg0 : ∀ i, i < L → i ≠ p → h0[i]? = st.heap[i]? := by
    intro i hi hip; simp -implicitDefEqProofs only [h0]; rw [List.getElem?_set_ne (Ne.symm hip), List.getElem?_append_left hi]
  have hg1 : ∀ i, i < L → i ≠ p → i ≠ w → i ≠ q → h1[i]? = st.heap[i]? := by
    intro i hi hip hiw hiq; simp -implicitDefEqProofs only [h1]
    rw [List.getElem?_set_ne (Ne.symm hip), swHeap_get (by omega) hiw hiq, hg0 i hi hip]
  have hp0 : h0[p]? = some (.hash es dd (m + 1)) := by simp -implicitDefEqProofs only [h0]; rw [List.getElem?_set_self (by simp; omega)]
  have hp1 : h1[p]? = some (.hash es1 dd (m + 1)) := by
    simp -implicitDefEqProofs only [h1]; rw [List.getElem?_set_self (by rw [swHeap_length, hl0]; omega)]
  have hp2 : h2[p]? = some (.hash es1 dd (m + 1)) := by simp -implicitDefEqProofs only [h2]; rw [dlvHeap_get (by omega) hpq, hp1]
  have hi0 : ∀ C, keyInfo h0 C = keyInfo st.heap C := by
    intro C; simp -implicitDefEqProofs only [h0]
    rw [keyInfo_set (o := .hash es dd m) (by rw [List.getElem?_append_left hpl, hp]) (by simp [HeapObj.noMark])
      (by simp [HeapObj.noMark]), keyInfo_append (by simp [HeapObj.noMark])]
  have hk0 : ∀ C, hashObjKeyOk h0 C = hashObjKeyOk st.heap C := fun C => congrArg Prod.fst (hi0 C)
  -- `Switcher` の後の `@out` の配列
  have hq1 : arrGet h1 q = some (ys ++ [.ref "Array" (L + 2)]) := by
    simp -implicitDefEqProofs only [arrGet, h1, swHeap]
    rw [List.getElem?_set_ne hpq, List.getElem?_set_self (by simp [hl0]; omega)]
    simp [hl0, L]
  have hfv1 : fieldsGet h1 v = some fv := by simp -implicitDefEqProofs only [fieldsGet]; rw [hg1 v hvl hpv.symm hvw hqv.symm, hgv]
  have hi1 : ∀ C, keyInfo h1 C = keyInfo st.heap C := by
    intro C; simp -implicitDefEqProofs only [h1, swHeap]
    have hgq0 : h0[q]? = some (.arr ys) := by rw [hg0 q hql hpq.symm, hgq]
    have hgw0 : h0[w]? = some (.fields fw) := by rw [hg0 w hwl hpw.symm, hgw]
    rw [keyInfo_set (o := .hash es dd (m + 1)) (by
        rw [List.getElem?_set_ne (Ne.symm hpq), List.getElem?_append_left (by simp [hl0]; omega),
          List.getElem?_set_ne (Ne.symm hpw), List.getElem?_append_left (by omega), hp0])
        (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
      keyInfo_set (o := .arr ys) (by
        rw [List.getElem?_append_left (by simp [hl0]; omega), List.getElem?_set_ne hqw.symm,
          List.getElem?_append_left (by omega), hgq0]) (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark]),
      keyInfo_set (o := .fields fw) (by rw [List.getElem?_append_left (by omega), hgw0]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark]), hi0]
  have hk1 : ∀ C, hashObjKeyOk h1 C = hashObjKeyOk st.heap C := fun C => congrArg Prod.fst (hi1 C)
  have hga0 : arrGet h0 L = some [x] := by
    simp -implicitDefEqProofs only [arrGet, h0]; rw [List.getElem?_set_ne (by omega)]; simp [L]
  have hga1 : arrGet h1 L = arrGet h0 L := by
    simp -implicitDefEqProofs only [arrGet, h1]; rw [List.getElem?_set_ne (by omega), swHeap_get (by omega) (by omega) (by omega)]
  have hga2 : arrGet h2 L = arrGet h1 L := by
    simp -implicitDefEqProofs only [arrGet, h2]; rw [dlvHeap_get (by omega) (by omega)]
  have hins : hashInsert es (.ref "Watcher" v) (.sym "deliver") = es1 := by
    simp [es, es1, hashInsert, hashLookup, keyNorm]
  have hkeys : es1.map Prod.fst = es.map Prod.fst := by simp [es, es1]
  -- 通知
  have hN : NotifiedM ms (k + 3) c p L [x] dd (m + 1) (es.map Prod.fst) (h0, st.out) (h2, st.out) := by
    refine .cons (v := .sym "deliver") (es := es) (es' := es1) (h1 := (h1, st.out)) (by simp [hashGet, hp0])
      (by simp [es]) (by rw [hk0]; exact hks) hss (by decide) (by decide) hsw (fun s hsh hso => ?_)
      (by simp [hashGet, hp1]) (by rw [hkeys]; exact List.Sublist.refl _) (by rw [hga1]) ?_
    · have h := switcher_update ms T "Watcher" o k w q v [x] c s fw fs n ys p es dd (m + 1) dlvM hsw hma hiv hrt hmd
        (by simp -implicitDefEqProofs only [fieldsGet, hsh]; rw [hg0 w hwl hpw.symm, hgw]) hcn hfit hout
        (by simp -implicitDefEqProofs only [arrGet, hsh]; rw [hg0 q hql hpq.symm, hgq]) hsb htg how
        (by rw [hsh, hk0]; exact hk) (by rw [plainKeyOk, hsh, hi0]; exact hkw) (by simp -implicitDefEqProofs only [fieldsGet, hsh]; rw [hg0 o hol hpo.symm, hgo])
        hpe (by rw [hsh]; exact hp0) (Or.inr (by simp [es, hashLookup, keyNorm]))
      rw [h, hins, hsh, ← hso]
    · refine .cons (v := .ref "Array" q) (es := es1) (es' := es1) (h1 := (h2, st.out)) (by simp [hashGet, hp1])
        (by simp [es1]) (by rw [hk1]; exact keyOk_of_plain hkw) hsv (by decide) (by decide) hmd (fun s hsh hso => ?_)
        (by simp [hashGet, hp2]) (List.Sublist.refl _) (by rw [hga2]) (.nil _)
      have h := watcher_deliver ms (k + 1) v q x c s fv (ys ++ [.ref "Array" (L + 2)]) hmd (hsh ▸ hfv1) hvo (hsh ▸ hq1)
      rw [h]; cases s; simp only at hsh hso; subst hsh hso; rfl
  have hfo : fieldsGet h2 o = some fs := by
    simp -implicitDefEqProofs only [fieldsGet, h2]; rw [dlvHeap_get (by omega) hqo.symm, hg1 o hol hpo.symm how hqo.symm, hgo]
  have hnd : (es.map Prod.fst).Nodup := by simp [es]
  have h := notify_changed_mut ms T o (k + 2) [x] c st fs fs p es es1 dd m h2 st.out hms hiv hk hfs hst hpe hp hnd
    (by simpa [es] using hfuel) hN hp2 hfo
  refine ⟨(h2.set p (.hash es1 dd m)).set o (.fields (Env.put fs "@observer_state" (.bool false))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show k + 4 = k + 2 + 2 by omega, h]
  · simp -implicitDefEqProofs only [hashGet]; rw [List.getElem?_set_ne hpo.symm, List.getElem?_set_self (by simp [h2, dlvHeap, hl1]; omega)]
  · simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne hqo.symm, List.getElem?_set_ne hpq]
    simp -implicitDefEqProofs only [h2, dlvHeap]; rw [List.getElem?_set_self (by simp [hl1]; omega)]; simp [hl1, L]
  · simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp -implicitDefEqProofs only [h2]; rw [dlvHeap_get (by omega) (by omega)]
    simp -implicitDefEqProofs only [h1, swHeap]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by simp; omega), List.getElem?_append_left (by simp [hl0]; omega),
      List.getElem?_set_ne (by omega)]
    rw [List.getElem?_append_right (by simp -implicitDefEqProofs only [hl0, L]; omega)]; simp [hl0, L]
  · simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp -implicitDefEqProofs only [h2]; rw [dlvHeap_get (by omega) (by omega)]
    simp -implicitDefEqProofs only [h1, swHeap]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by simp; omega)]
    simp [hl0, L]
  · simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp -implicitDefEqProofs only [h2, dlvHeap]; rw [List.getElem?_set_ne (by simp; omega)]
    simp [hl1, L]

/-! ### 通知の途中で新しい観測する側を足す `Recruiter`（docs/decisions/2026-12-18-observer-recruit.md） -/

/-- **通知の途中の新しい登録は RuntimeError**: `add_observer` の本体は、`@observer_peers` が Hash（組 `es`）で繰り返しの途中
（`each` の数 `n` が 0 でない）、`o'` がまだ登録されていなければ、`@observer_peers[o'] = :f` で RuntimeError（can't add a new key
into hash during iteration）になり、状態を変えない。 -/
theorem add_body_err (ms : Methods) (T : String) (o k : Nat) (C f : String) (a : Nat) (c : Ctx) (S : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (n : Nat) (d : MethodDef)
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hself : List.lookup selfKey S.env = some (.ref T o)) (hctor : List.lookup ctorKey S.env = none)
    (hobs : List.lookup "observer" S.env = some (.ref C a)) (hfun : List.lookup "func" S.env = some (.sym f))
    (hk : hashObjKeyOk S.heap T = true) (hfs : fieldsGet S.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : S.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk S.heap C = true) (hpc : '%' ∉ f.toList) (hin : f ≠ "initialize")
    (hfd : ms.find? (methodKey C f) = some d) (hn : n ≠ 0) (hnew : hashLookup es (.ref C a) = none) :
    Observable.Code.Observable.«add_observer» (table ms (k + 1)) c S = (.error hashIterAddError, S) := by
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  obtain ⟨c1, c2, c3, c4⟩ := objKey_ne (keyOk_of_plain hkc)
  have hd2 : (fs.any fun p => p.1 == "@observer_peers") = true := lookup_truthy_any (by simp [hpe, Value.truthy])
  have hsf : selfVal c S = (.ok (.ref T o), S) := by simp [selfVal, evalSelf, hself, liftE]
  have hsl2 : strLit "@observer_peers" c S = (.ok (.str "@observer_peers"), S) := strLit_run (by decide)
  have hid0 : dispatch (table ms (k + 1)) (.ref T o) "%ivar_defined" [.str "@observer_peers"] c S =
      (.ok (.str "instance-variable"), S) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4, table_ivar_defined (st := S) hiv hk hfs]
    simp [hd2]
  have hrs : dispatch (table ms (k + 1)) (.ref C a) "respond_to?" [.sym f] c S = (.ok (.bool true), S) := by
    rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]
    exact table_respond_to (st := S) hrt (keyOk_of_plain hkc) hpc hin hfd
  have hrd : ivar "@observer_peers" c S = (.ok (.ref "Hash" p), S) := by
    simp [ivar, ivarO, curRef, hctor, hself, hfs, hpe]
  have hvo : var "observer" c S = (.ok (.ref C a), S) := by simp [var_run, Env.lookup, hobs]
  have hvf : var "func" c S = (.ok (.sym f), S) := by simp [var_run, Env.lookup, hfun]
  have hst : dispatch (table ms (k + 1)) (.ref "Hash" p) "[]=" [.ref C a, .sym f] c S = (.error hashIterAddError, S) := by
    simp [dispatch, dispatchO, -ownKeyArg, ownKeyArg_plain hkc, hashSendO, hashRefKeyO_obj (st := S) (keyOk_of_plain hkc), hashObjKeyO, hashGet, hp, hashKeyIn,
      hashKeyLike, hashKeyOk, hn, hnew]
  have htr1 : (Value.str "instance-variable").truthy = true := rfl
  have htr2 : (Value.bool true).truthy = true := rfl
  simp -implicitDefEqProofs only [Observable.Code.Observable.«add_observer», RubyM.bind_run, hsf, hsl2, bindO_ok, hid0]
  simp -implicitDefEqProofs only [htr1, ite_true, RubyM.bind_run, RubyM.pure_run, bindO_ok, hvo, hvf, hrs, htr2, hrd, hst]

/-- **既定引数の `add_observer(o')` を通知の途中に呼ぶ**: `add_body_err` の、`func` を省いた（`:update`）呼び出しの形。
RuntimeError で止まり、状態を変えない。 -/
theorem add_observer_default_err (ms : Methods) (T : String) (o k : Nat) (C : String) (a : Nat) (c : Ctx) (st : St)
    (fs : List (String × Value)) (p : Nat) (es : List (Value × Value)) (dd : Value) (n : Nat) (d : MethodDef)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p) (hp : st.heap[p]? = some (.hash es dd n))
    (hkc : plainKeyOk st.heap C = true)
    (hfd : ms.find? (methodKey C "update") = some d) (hn : n ≠ 0) (hnew : hashLookup es (.ref C a) = none) :
    table ms (k + 2) (methodKey T "add_observer") [.ref T o, .ref C a] c st = (.error hashIterAddError, st) := by
  let S : St := { st with env := [("func", .sym "update"), (selfKey, .ref T o), ("observer", .ref C a)] }
  have hb := add_body_err ms T o k C "update" a c S fs p es dd n d hiv hrt (by simp [S, selfKey, List.lookup])
    (by simp [S, selfKey, ctorKey, List.lookup]) (by simp [S, selfKey, List.lookup]) (by simp [S, List.lookup]) hk hfs hpe hp
    hkc (by decide) (by decide) hfd hn hnew
  have hb' : denote (table ms (k + 1)) ((addM T).withDefaults 2).body c
      { st with env := (addM T).params.zip [.ref T o, .ref C a] } = (.error hashIterAddError, S) := by
    rw [addM_defaults, denote_seq, denote_assign, denote_sym]
    simp -implicitDefEqProofs only [bindO_ok, Observable.Code.Observable.«add_observer_eq»]
    exact hb
  rw [table_call_opt_error hma (by simp [addM]) (by simp [addM, MethodDef.optOk]) hb'
    (by show ((addM T).withDefaults 2).body.hasProcRet = false; rw [addM_defaults]; decide)]
  simp [hashIterAddError, excFix, S]

/-- `Recruiter#update` のメソッド表の項目。 -/
def recM : MethodDef :=
  { name := methodKey "Recruiter" "update", params := [selfKey], body := Observable.Recruiter.«update».body, rest := some "args" }

theorem recM_eq : ClassMember.toMethod "Recruiter" (.defn Observable.Recruiter.«update») = recM := by
  simp [ClassMember.toMethod, recM, Observable.Recruiter.«update»]

/-- **`Recruiter#update(*args)`**: `@calls`（整数 `n`）を1つ増やしてから、`@subject`（`include Observable` したクラス `T` の
オブジェクト `o`）の `add_observer(@recruit)` を呼ぶ。通知の途中（Hash の `each` の数 `nn` が 0 でない）で `@recruit`（クラス `C` の
オブジェクト `b`、`update` を持つ）がまだ登録されていなければ、RuntimeError で止まる。止まった状態のヒープは、引数の配列を末尾に
足し、`@calls` を増やしたもの。 -/
theorem recruiter_update (ms : Methods) (T C : String) (o k w b : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fso : List (String × Value)) (n : Int) (p : Nat) (es : List (Value × Value)) (dd : Value) (nn : Nat) (d : MethodDef)
    (hms : ms.find? (methodKey "Recruiter" "update") = some recM)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true)
    (hfd : ms.find? (methodKey C "update") = some d)
    (hw : fieldsGet st.heap w = some fs) (hcn : Env.lookup fs "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hsb : Env.lookup fs "@subject" = .ref T o) (hrc : Env.lookup fs "@recruit" = .ref C b) (how : o ≠ w)
    (hk : hashObjKeyOk st.heap T = true) (hkc : plainKeyOk st.heap C = true)
    (hfo : fieldsGet st.heap o = some fso) (hpe : Env.lookup fso "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash es dd nn)) (hn : nn ≠ 0) (hnew : hashLookup es (.ref C b) = none) :
    table ms (k + 3) (methodKey "Recruiter" "update") (.ref "Recruiter" w :: xs) c st =
      (.error hashIterAddError,
        { st with heap := (st.heap ++ [HeapObj.arr xs]).set w (.fields (Env.put fs "@calls" (.int (n + 1)))) }) := by
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref "Recruiter" w), ("args", .ref "Array" L)]
  let H0 : Heap := st.heap ++ [.arr xs]
  let S0 : St := { env := E0, out := st.out, heap := H0, frames := st.frames }
  let fs1 := Env.put fs "@calls" (.int (n + 1))
  let H1 : Heap := H0.set w (.fields fs1)
  let S1 : St := { S0 with heap := H1 }
  have hwl : w < L := fieldsGet_lt hw
  have hgw : st.heap[w]? = some (.fields fs) := by simp -implicitDefEqProofs only [fieldsGet] at hw; split at hw <;> simp_all
  have hgo : st.heap[o]? = some (.fields fso) := by simp -implicitDefEqProofs only [fieldsGet] at hfo; split at hfo <;> simp_all
  have hol : o < L := (List.getElem?_eq_some_iff.1 hgo).1
  have hpl : p < L := (List.getElem?_eq_some_iff.1 hp).1
  have hpw : p ≠ w := by rintro rfl; rw [hgw] at hp; cases hp
  have hf0 : fieldsGet H0 w = some fs := fieldsGet_append_list hw _
  have hrc0 : ivar "@calls" c S0 = (.ok (.int n), S0) := by
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, hcn]
  have hl1 : lit 1 c S0 = (.ok (.int 1), S0) := lit_run (fits_of_nonneg (by decide) (by decide))
  have had : binop .add (.int n) (.int 1) c S0 = (.ok (.int (n + 1)), S0) := by
    rw [binop_int, evalBinOp_add hfit, liftE_ok]
  have hs1 : ivarSet "@calls" (.int (n + 1)) c S0 = (.ok (.int (n + 1)), S1) := by
    simp [ivarSet, ivarSetO, curRef, S0, E0, selfKey, ctorKey, List.lookup, hf0, St.setHeap, S1, H1, fs1]
  have hf1 : fieldsGet H1 w = some fs1 := by
    simp -implicitDefEqProofs only [H1, fieldsGet]; rw [List.getElem?_set_self (by simp [H0]; omega)]
  have hrd1 : ∀ y, y ≠ "@calls" → ivar y c S1 = (.ok (Env.lookup fs y), S1) := by
    intro y hy
    simp [ivar, ivarO, curRef, S1, S0, E0, selfKey, ctorKey, List.lookup, hf1, fs1, Env.lookup_put_of_ne _ _ hy]
  have hg1 : ∀ i, i < L → i ≠ w → H1[i]? = st.heap[i]? := by
    intro i hi h1
    simp -implicitDefEqProofs only [H1, H0]
    rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_append_left hi]
  have hi1 : ∀ C', keyInfo H1 C' = keyInfo st.heap C' := by
    intro C'
    simp -implicitDefEqProofs only [H1, H0]
    rw [keyInfo_set (o := .fields fs) (by rw [List.getElem?_append_left hwl, hgw]) (by simp [HeapObj.noMark])
        (by simp [HeapObj.noMark]),
      keyInfo_append (by simp [HeapObj.noMark])]
  have hk1 : ∀ C', hashObjKeyOk H1 C' = hashObjKeyOk st.heap C' := fun C' => congrArg Prod.fst (hi1 C')
  have hadd := add_observer_default_err ms T o k C b c S1 fso p es dd nn d hma hiv hrt (by rw [hk1]; exact hk)
    (by simp -implicitDefEqProofs only [fieldsGet, S1]; rw [hg1 o hol how, hgo]) hpe (by simp -implicitDefEqProofs only [S1]; rw [hg1 p hpl hpw, hp])
    (by rw [plainKeyOk, hi1]; exact hkc) hfd hn hnew
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hdsp : dispatch (table ms (k + 2)) (.ref T o) "add_observer" [.ref C b] c S1 = (.error hashIterAddError, S1) := by
    rw [dispatch_ref _ o h1 h2 (by simp) _ h3 (by simp [allocName]) h4]; exact hadd
  have hb : denote (table ms (k + 2)) recM.body c S0 = (.error hashIterAddError, S1) := by
    rw [show recM.body = Observable.Recruiter.«update».body from rfl, Observable.Code.Recruiter.«update_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Recruiter.«update», RubyM.bind_run, hrc0, hl1, bindO_ok, had, hs1,
      hrd1 "@subject" (by decide), hsb, hrd1 "@recruit" (by decide), hrc, hdsp]
  have h := table_call_rest_error (k := k + 2) (r := "args") (vs := .ref "Recruiter" w :: xs) hms rfl (by simp [recM]) hb
    (by intro _ h; cases h) (by rfl)
  rw [h]
  simp [S1, S0, H1, H0, hashIterAddError, excFix, fs1]

/-- **通知の途中で新しい観測する側を足すと RuntimeError で抜ける**: changed で、`@observer_peers` の組が `pre`、`Recruiter`（番地 `r`、
`:update`）、`post` の順のとき、`notify_observers(*xs)` は `pre` の観測する側に順に1回ずつ通知し（`Notified`。ヒープと出力は `H1`・`O1`
になる）、次の `Recruiter` が `add_observer(@recruit)` でまだ登録されていない観測する側を足そうとしたところで RuntimeError で止まる。
`post` の観測する側には通知せず、`@observer_state` を false に戻さない（`changed?` は真のまま）。Hash の組と `each` の数は元に戻り、
`Recruiter` の `@calls` は1つ増える。CRuby・Spinel とも RuntimeError で抜ける（tests/programs/observable.rb の最後。Spinel は
抜けた後もキーを残す。reports/2026-12-02-hash-each-add-key-kept.md）。 -/
theorem notify_recruit (ms : Methods) (T C : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fr fso : List (String × Value)) (p r b : Nat) (pre post : List (Value × Value)) (dd : Value) (m : Nat)
    (H1 : Heap) (O1 : List String) (n : Int) (d : MethodDef)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hmr : ms.find? (methodKey "Recruiter" "update") = some recM)
    (hsr : notTaken ms (methodKey "Recruiter" "%splat") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true) (hfd : ms.find? (methodKey C "update") = some d)
    (hk : hashObjKeyOk st.heap T = true) (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash (pre ++ (.ref "Recruiter" r, .sym "update") :: post) dd m))
    (hfuel : (pre ++ (.ref "Recruiter" r, .sym "update") :: post).length < c.fuel)
    (hN : Notified ms (k + 3) c p st.heap.length xs pre
      (((st.heap ++ [HeapObj.arr xs]).set p (.hash (pre ++ (.ref "Recruiter" r, .sym "update") :: post) dd (m + 1))), st.out)
      (H1, O1))
    (hw : fieldsGet H1 r = some fr) (hcn : Env.lookup fr "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hsb : Env.lookup fr "@subject" = .ref T o) (hrc : Env.lookup fr "@recruit" = .ref C b) (hor : o ≠ r)
    (hkT : hashObjKeyOk H1 T = true) (hkr : hashObjKeyOk H1 "Recruiter" = true) (hkc : plainKeyOk H1 C = true)
    (hfo : fieldsGet H1 o = some fso) (hpe1 : Env.lookup fso "@observer_peers" = .ref "Hash" p)
    (hnew : hashLookup (pre ++ (.ref "Recruiter" r, .sym "update") :: post) (.ref C b) = none) :
    table ms (k + 4) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.error hashIterAddError,
        { st with heap := ((H1 ++ [HeapObj.arr xs]).set r (.fields (Env.put fr "@calls" (.int (n + 1))))).set p
                    (.hash (pre ++ (.ref "Recruiter" r, .sym "update") :: post) dd m)
                  out := O1 }) := by
  let es := pre ++ (Value.ref "Recruiter" r, Value.sym "update") :: post
  let j := pre.length
  let L := st.heap.length
  let E0 : Env := [(selfKey, .ref T o), ("arg", .ref "Array" L)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.arr xs], frames := st.frames }
  let HR : Heap := (H1 ++ [HeapObj.arr xs]).set r (.fields (Env.put fr "@calls" (.int (n + 1))))
  have hk0 : hashObjKeyOk (st.heap ++ [.arr xs]) T = true := by
    rw [hashObjKeyOk_append (by simp [HeapObj.noMark])]; exact hk
  obtain ⟨h1, h2, h3, h4⟩ := objKey_ne hk
  have hf0 : fieldsGet (st.heap ++ [.arr xs]) o = some fs := fieldsGet_append_list hfs _
  have hdp : ∀ (f : String) (vs : List Value) (s : St), (f = "initialize") = False → (f = allocName) = False →
      dispatch (table ms (k + 3)) (.ref T o) f vs c s = table ms (k + 3) (methodKey T f) (.ref T o :: vs) c s :=
    fun f vs s hf ha => dispatch_ref (st := s) _ o h1 h2 hf vs h3 ha h4
  have hrd : ∀ (x : String), ivar x c S0 = (.ok (Env.lookup fs x), S0) := by
    intro x
    simp [ivar, ivarO, curRef, S0, E0, selfKey, ctorKey, hf0, List.lookup]
  have hsf : selfVal c S0 = (.ok (.ref T o), S0) := by
    simp [selfVal, evalSelf, S0, E0, selfKey, liftE, List.lookup]
  have hid0 : ∀ x, dispatch (table ms (k + 3)) (.ref T o) "%ivar_defined" [.str x] c S0 =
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
    simp [S0, List.getElem?_append_left hpl, hp, es]
  have hjl : j < es.length := by simp [es, j]
  have hej : es[j] = (.ref "Recruiter" r, .sym "update") := by simp [es, j]
  have hH1p : hashGet H1 p = some (es, dd, m + 1) := by
    rw [show H1 = (H1, O1).1 from rfl, hN.hashGet_eq]
    simp -implicitDefEqProofs only [hashGet]
    rw [List.getElem?_set_self (by simp; omega)]
  let blk : Block := blockM ["k", "v"] ["k", "v"] (do
    dispatch (table ms (k + 3)) (← var "k") "%splat" [← var "v", ← var "arg"])
  let I : Nat → St → Prop := fun i s => s.env = E0 ∧ s.frames = st.frames ∧
    Notified ms (k + 3) c p L xs (pre.drop i) (s.heap, s.out) (H1, O1) ∧
    hashGet s.heap p = some (es, dd, m + 1) ∧ arrGet s.heap L = some xs
  let P : St → Prop := fun s => s.env = E0 ∧ s.frames = st.frames ∧ s.heap = HR ∧ s.out = O1
  have hstep : ∀ i (hi : i < j) s, I i s → ∃ v s', blk.run [(es[i]'(Nat.lt_trans hi hjl)).1,
      (es[i]'(Nat.lt_trans hi hjl)).2] c s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s hI
    obtain ⟨hse, hsfr, hsN, hsg, hsa⟩ := hI
    rw [List.drop_eq_getElem_cons hi] at hsN
    have hei : es[i]'(Nat.lt_trans hi hjl) = pre[i] := by simp [es, List.getElem_append_left hi]
    rw [hei]
    generalize pre[i] = e at hsN ⊢
    generalize hhs : (s.heap, s.out) = hs at hsN
    cases hsN with
    | @cons C' f a d' v ps h h1' h2' hko hnt hpc hin hfd' hcall hgp hga hrest =>
    subst hhs
    obtain ⟨c1, c2, c3, c4⟩ := objKey_ne hko
    let s1 : St := { s with env := ("v", .sym f) :: ("k", .ref C' a) :: E0 }
    have hsp : table ms (k + 3) (methodKey C' "%splat") [.ref C' a, .sym f, .ref "Array" L] c s1 =
        (.ok v, { s1 with heap := h1'.1, out := h1'.2 }) := by
      rw [table_splat' (st := s1) hnt hko hpc hin hfd' hsa]
      exact hcall s1 rfl rfl
    have hdsp : dispatch (table ms (k + 3)) (.ref C' a) "%splat" [.sym f, .ref "Array" L] c s1 =
        (.ok v, { s1 with heap := h1'.1, out := h1'.2 }) := by
      rw [dispatch_ref _ a c1 c2 (by simp) _ c3 (by simp [allocName]) c4]; exact hsp
    refine ⟨v, { s with heap := h1'.1, out := h1'.2 }, ?_, ?_⟩
    · simp -implicitDefEqProofs only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, Env.put, hse, E0, selfKey, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp -implicitDefEqProofs only [s1, E0, selfKey] at hdsp
      rw [hdsp]
      simp [handleO, excO, restoreVars, List.lookup]
    · refine ⟨hse, hsfr, hrest, ?_, ?_⟩
      · simpa [hgp] using hsg
      · simpa [hga] using hsa
  have herr : ∀ s, I j s → ∃ s', blk.run [es[j].1, es[j].2] c s = (.error hashIterAddError, s') ∧ P s' := by
    intro s hI
    obtain ⟨hse, hsfr, hsN, hsg, hsa⟩ := hI
    rw [List.drop_length] at hsN
    have hHO : (s.heap, s.out) = (H1, O1) := by cases hsN; rfl
    simp -implicitDefEqProofs only [Prod.mk.injEq] at hHO
    obtain ⟨hsh, hso⟩ := hHO
    rw [hej]
    obtain ⟨c1, c2, c3, c4⟩ := objKey_ne hkr
    let s1 : St := { s with env := ("v", .sym "update") :: ("k", .ref "Recruiter" r) :: E0 }
    have hpH : H1[p]? = some (.hash es dd (m + 1)) := by
      simp -implicitDefEqProofs only [hashGet] at hH1p; split at hH1p <;> simp_all
    have hru := recruiter_update ms T C o k r b xs c s1 fr fso n p es dd (m + 1) d hmr hma hiv hrt hfd
      (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hw) hcn hfit hsb hrc hor (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hkT)
      (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hkc) (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hfo) hpe1
      (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hpH) (by omega) hnew
    have hsp : table ms (k + 3) (methodKey "Recruiter" "%splat") [.ref "Recruiter" r, .sym "update", .ref "Array" L] c s1 =
        (.error hashIterAddError, { s1 with heap := HR }) := by
      rw [table_splat' (st := s1) hsr (by simp -implicitDefEqProofs only [s1]; rw [hsh]; exact hkr) (by decide) (by decide) (by simpa [recM] using hmr) hsa]
      rw [hru]; simp -implicitDefEqProofs only [s1, hsh, HR]
    have hdsp : dispatch (table ms (k + 3)) (.ref "Recruiter" r) "%splat" [.sym "update", .ref "Array" L] c s1 =
        (.error hashIterAddError, { s1 with heap := HR }) := by
      rw [dispatch_ref _ r c1 c2 (by simp) _ c3 (by simp [allocName]) c4]; exact hsp
    refine ⟨{ s with heap := HR }, ?_, hse, hsfr, rfl, hso⟩
    simp -implicitDefEqProofs only [blk, Block.run, blockM, blockO]
    simp [bindParams, Env.set, Env.put, hse, E0, selfKey, RubyM.bind_run, var_run, List.lookup, Env.lookup]
    simp -implicitDefEqProofs only [s1, E0, selfKey] at hdsp
    rw [hdsp]
    simp [handleO, excO, excFix, hashIterAddError, restoreVars, List.lookup, hse, E0, selfKey]
  have hE := each_hash_err (mode := c.mode) (blk := fun ws s => blk.run ws c s) (bound := c.fuel) (st := S0) (j := j) I
    (hashGet_of_eq hp0) (fun i s _ hs => hs.2.2.2.1) hjl hstep herr (by intro v h; cases h) hfuel (by
      have hpl' : p < (st.heap ++ [HeapObj.arr xs]).length := by simp; omega
      have hset : (hashIterSet (· + 1) p S0).heap = (st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1)) := by
        simp [hashIterSet, hp0, St.setHeap, S0]
      refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0], ?_, ?_, ?_⟩
      · rw [hset]; simpa [hashIterSet, hp0, St.setHeap, S0] using hN
      · rw [hset, hashGet, List.getElem?_set_self hpl']
      · rw [hset]; simp [arrGet, L, show p ≠ st.heap.length by omega])
  obtain ⟨s', hE1, hse', hfr', hsh', hso'⟩ := hE
  have hsend : sendBlock (table ms (k + 3)) (.ref "Hash" p) "each" [] blk c S0 =
      (.error hashIterAddError, hashIterSet (· - 1) p s') := by
    rw [sendBlock_hash]; exact hE1
  simp -implicitDefEqProofs only [blk] at hsend
  have hb : denote (table ms (k + 3)) (notifyM T).body c S0 = (.error hashIterAddError, hashIterSet (· - 1) p s') := by
    rw [show (notifyM T).body = Observable.Observable.«notify_observers».body from rfl,
      Observable.Code.Observable.«notify_observers_eq»]
    simp -implicitDefEqProofs only [Observable.Code.Observable.«notify_observers», RubyM.bind_run, andM_run, hsf, hsl1, bindO_ok, hid0,
      hd1, ite_true, hrd, htr1]
    simp -implicitDefEqProofs only [hst, ite_true, RubyM.bind_run, hsf, hsl2, bindO_ok, hid0, hd2, htr1, hrd, hpe, hsend]
    rfl
  have h := table_call_rest_error (k := k + 3) (r := "arg") (vs := .ref T o :: xs) hms rfl (by simp [notifyM]) hb
    (by intro _ h; cases h) (by rfl)
  rw [h]
  -- 最後の状態: Hash の `each` の数を戻す
  have hrl : r < H1.length := fieldsGet_lt hw
  have hpH1 : H1[p]? = some (.hash es dd (m + 1)) := by
    simp -implicitDefEqProofs only [hashGet] at hH1p; split at hH1p <;> simp_all
  have hpr : p ≠ r := by
    rintro rfl; simp [fieldsGet, hpH1] at hw
  have hq : s'.heap[p]? = some (.hash es dd (m + 1)) := by
    rw [hsh']; simp -implicitDefEqProofs only [HR]
    rw [List.getElem?_set_ne (Ne.symm hpr), List.getElem?_append_left (List.getElem?_eq_some_iff.1 hpH1).1, hpH1]
  simp -implicitDefEqProofs only [hashIterSet, hq, St.setHeap, hashIterAddError, excFix]
  cases st; simp [hsh', hso', HR, es]

/-! ### `Recruiter` の前を `Watcher` にした例 -/

/-- `watcherStep` が成功するなら、`Watcher` の番地 `w` はインスタンス変数の表、`@out` の番地 `q` は配列で、ヒープは `updHeap`。 -/
theorem watcherStep_some {A : Nat} {xs : List Value} {h h1 : Heap} {w : Nat} (hs : watcherStep A xs h w = some h1) :
    ∃ fs n q ys, h[w]? = some (.fields fs) ∧ h[q]? = some (.arr ys) ∧ h1 = updHeap h w q fs n ys xs := by
  unfold watcherStep at hs
  split at hs
  · rename_i fs hfs
    split at hs
    · rename_i n q _ _
      split at hs
      · rename_i ys hq
        split at hs
        · simp -implicitDefEqProofs only [Option.some.injEq] at hs
          refine ⟨fs, n, q, ys, ?_, ?_, hs.symm⟩
          · simp -implicitDefEqProofs only [fieldsGet] at hfs; split at hfs <;> simp_all
          · simp -implicitDefEqProofs only [arrGet] at hq; split at hq <;> simp_all
        · simp at hs
      · simp at hs
    · simp at hs
  · simp at hs

/-- `updHeap` は、どのクラスの名前でも Hash のキーにできるかと `hash`・`eql?` を定義しているか（`keyInfo`）を変えない。 -/
theorem updHeap_keyInfo {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value}
    (hgw : h[w]? = some (.fields fs)) (hgq : h[q]? = some (.arr ys)) (C : String) :
    keyInfo (updHeap h w q fs n ys xs) C = keyInfo h C := by
  have hwl : w < h.length := (List.getElem?_eq_some_iff.1 hgw).1
  have hql : q < h.length := (List.getElem?_eq_some_iff.1 hgq).1
  have hqw : w ≠ q := by rintro rfl; rw [hgw] at hgq; cases hgq
  simp -implicitDefEqProofs only [updHeap]
  rw [keyInfo_set (o := .arr ys) (by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne hqw,
        List.getElem?_append_left hql, hgq]) (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]),
    keyInfo_append (by simp [HeapObj.noMark]),
    keyInfo_set (o := .fields fs) (by rw [List.getElem?_append_left hwl, hgw]) (by simp [HeapObj.noMark])
      (by simp [HeapObj.noMark]),
    keyInfo_append (by simp [HeapObj.noMark])]

theorem updHeap_keyOk {h : Heap} {w q : Nat} {fs : List (String × Value)} {n : Int} {ys xs : List Value}
    (hgw : h[w]? = some (.fields fs)) (hgq : h[q]? = some (.arr ys)) (C : String) :
    hashObjKeyOk (updHeap h w q fs n ys xs) C = hashObjKeyOk h C :=
  congrArg Prod.fst (updHeap_keyInfo hgw hgq C)

/-- `Watcher` の並びに通知しても、どのクラスの名前でも Hash のキーにできるか（`keyInfo`）は変わらない。 -/
theorem watchersRun_keyInfo {A : Nat} {xs : List Value} (C : String) :
    ∀ (ws : List Nat) (h H' : Heap), watchersRun A xs h ws = some H' → keyInfo H' C = keyInfo h C := by
  intro ws
  induction ws with
  | nil => intro h H' hr; simp -implicitDefEqProofs only [watchersRun, Option.some.injEq] at hr; subst hr; rfl
  | cons w ws ih =>
    intro h H' hr
    simp -implicitDefEqProofs only [watchersRun] at hr
    cases hs : watcherStep A xs h w with
    | none => simp [hs] at hr
    | some h1 =>
      simp -implicitDefEqProofs only [hs, Option.bind_some] at hr
      obtain ⟨fs, n, q, ys, hgw, hgq, rfl⟩ := watcherStep_some hs
      rw [ih _ _ hr, updHeap_keyInfo hgw hgq]

theorem watchersRun_keyOk {A : Nat} {xs : List Value} (C : String) (ws : List Nat) (h H' : Heap)
    (hr : watchersRun A xs h ws = some H') : hashObjKeyOk H' C = hashObjKeyOk h C :=
  congrArg Prod.fst (watchersRun_keyInfo C ws h H' hr)

/-- `Watcher` の並び `ws` に通知しても、`ws` にない番地のインスタンス変数の表は変わらない。 -/
theorem watchersRun_fields {A : Nat} {xs : List Value} :
    ∀ (ws : List Nat) (h H' : Heap), watchersRun A xs h ws = some H' →
      ∀ (r : Nat) (fr : List (String × Value)), r ∉ ws → fieldsGet h r = some fr → fieldsGet H' r = some fr := by
  intro ws
  induction ws with
  | nil => intro h H' hr r fr _ hf; simp -implicitDefEqProofs only [watchersRun, Option.some.injEq] at hr; subst hr; exact hf
  | cons w ws ih =>
    intro h H' hr r fr hr' hf
    simp -implicitDefEqProofs only [List.mem_cons, not_or] at hr'
    simp -implicitDefEqProofs only [watchersRun] at hr
    cases hs : watcherStep A xs h w with
    | none => simp [hs] at hr
    | some h1 =>
      simp -implicitDefEqProofs only [hs, Option.bind_some] at hr
      obtain ⟨fs, n, q, ys, hgw, hgq, rfl⟩ := watcherStep_some hs
      refine ih _ _ hr r fr hr'.2 ?_
      have hrl : r < h.length := fieldsGet_lt hf
      have hrq : r ≠ q := by rintro rfl; simp -implicitDefEqProofs only [fieldsGet, hgq] at hf; cases hf
      simp -implicitDefEqProofs only [fieldsGet] at hf ⊢
      rw [updHeap_get hrl hr'.1 hrq]
      exact hf

/-- **`Watcher` の後ろの `Recruiter` で RuntimeError**: `notify_recruit` の `pre` を `Watcher` の並び `ws`（`:update`）にしたもの。
`ws` の `Watcher` に前から順に `update(*xs)` を1回ずつ送り（`watchersRun`）、次の `Recruiter` で RuntimeError で止まる。前提はすべて
通知の前のヒープについて書く（`Recruiter` と通知する側の番地は `ws` にない）。tests/programs/observable.rb の最後（`w5`・`Recruiter`・`w6`）の形。 -/
theorem notify_recruit_watchers (ms : Methods) (T C : String) (o k : Nat) (xs : List Value) (c : Ctx) (st : St)
    (fs fr : List (String × Value)) (p r b : Nat) (ws : List Nat) (post : List (Value × Value)) (dd : Value) (m : Nat)
    (H1 : Heap) (n : Int) (d : MethodDef)
    (hms : ms.find? (methodKey T "notify_observers") = some (notifyM T))
    (hiv : notTaken ms (methodKey T "%ivar_defined") = true)
    (hma : ms.find? (methodKey T "add_observer") = some (addM T))
    (hmr : ms.find? (methodKey "Recruiter" "update") = some recM)
    (hsr : notTaken ms (methodKey "Recruiter" "%splat") = true)
    (hmu : ms.find? (methodKey "Watcher" "update") = some updM)
    (hsw : notTaken ms (methodKey "Watcher" "%splat") = true)
    (hrt : notTaken ms (methodKey C "respond_to?") = true) (hfd : ms.find? (methodKey C "update") = some d)
    (hk : hashObjKeyOk st.heap T = true) (hkw : hashObjKeyOk st.heap "Watcher" = true)
    (hkr : hashObjKeyOk st.heap "Recruiter" = true) (hkc : plainKeyOk st.heap C = true)
    (hfs : fieldsGet st.heap o = some fs)
    (hst : (Env.lookup fs "@observer_state").truthy = true)
    (hpe : Env.lookup fs "@observer_peers" = .ref "Hash" p)
    (hp : st.heap[p]? = some (.hash (ws.map (fun w => (.ref "Watcher" w, .sym "update")) ++
      (.ref "Recruiter" r, .sym "update") :: post) dd m))
    (hfuel : (ws.map (fun w => ((.ref "Watcher" w : Value), (.sym "update" : Value))) ++
      (.ref "Recruiter" r, .sym "update") :: post).length < c.fuel)
    (hrun : watchersRun st.heap.length xs ((st.heap ++ [HeapObj.arr xs]).set p
      (.hash (ws.map (fun w => (.ref "Watcher" w, .sym "update")) ++ (.ref "Recruiter" r, .sym "update") :: post) dd (m + 1)))
      ws = some H1)
    (hw : fieldsGet st.heap r = some fr) (hrw : r ∉ ws) (how : o ∉ ws)
    (hcn : Env.lookup fr "@calls" = .int n) (hfit : Fits c.mode (n + 1))
    (hsb : Env.lookup fr "@subject" = .ref T o) (hrc : Env.lookup fr "@recruit" = .ref C b) (hor : o ≠ r)
    (hnew : hashLookup (ws.map (fun w => (.ref "Watcher" w, .sym "update")) ++ (.ref "Recruiter" r, .sym "update") :: post)
      (.ref C b) = none) :
    table ms (k + 4) (methodKey T "notify_observers") (.ref T o :: xs) c st =
      (.error hashIterAddError,
        { st with heap := ((H1 ++ [HeapObj.arr xs]).set r (.fields (Env.put fr "@calls" (.int (n + 1))))).set p
                    (.hash (ws.map (fun w => (.ref "Watcher" w, .sym "update")) ++ (.ref "Recruiter" r, .sym "update") :: post) dd m) }) := by
  let es : List (Value × Value) := ws.map (fun w => (.ref "Watcher" w, .sym "update")) ++ (.ref "Recruiter" r, .sym "update") :: post
  let H0 : Heap := (st.heap ++ [HeapObj.arr xs]).set p (.hash es dd (m + 1))
  have hpl : p < st.heap.length := (List.getElem?_eq_some_iff.1 hp).1
  have hp1 : (st.heap ++ [HeapObj.arr xs])[p]? = some (.hash es dd m) := by
    rw [List.getElem?_append_left hpl, hp]
  have hikey : ∀ C', keyInfo H1 C' = keyInfo st.heap C' := by
    intro C'
    rw [watchersRun_keyInfo C' ws H0 H1 hrun]
    simp -implicitDefEqProofs only [H0]
    rw [keyInfo_set hp1 (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]), keyInfo_append (by simp [HeapObj.noMark])]
  have hkey : ∀ C', hashObjKeyOk H1 C' = hashObjKeyOk st.heap C' := fun C' => congrArg Prod.fst (hikey C')
  have hfld : ∀ x fx, x ∉ ws → fieldsGet st.heap x = some fx → fieldsGet H1 x = some fx := by
    intro x fx hx hf
    refine watchersRun_fields ws H0 H1 hrun x fx hx ?_
    have hpx : x ≠ p := by rintro rfl; simp [fieldsGet, hp] at hf
    have hxl : x < st.heap.length := fieldsGet_lt hf
    simp -implicitDefEqProofs only [H0, fieldsGet] at hf ⊢
    rw [List.getElem?_set_ne (Ne.symm hpx), List.getElem?_append_left hxl]
    exact hf
  have hN := notified_watchers ms (k + 1) c p st.heap.length xs hmu hsw ws H0 H1 st.out (by
      simp -implicitDefEqProofs only [H0]
      rw [hashObjKeyOk_set hp1 (by simp [HeapObj.noMark]) (by simp [HeapObj.noMark]), hashObjKeyOk_append (by simp [HeapObj.noMark])]
      exact hkw)
    ⟨_, by simp -implicitDefEqProofs only [H0, hashGet]; rw [List.getElem?_set_self (by simp; omega)]⟩
    ⟨xs, by simp -implicitDefEqProofs only [H0, arrGet]; rw [List.getElem?_set_ne (by omega)]; simp⟩ hrun
  exact notify_recruit ms T C o k xs c st fs fr fs p r b (ws.map (fun w => (.ref "Watcher" w, .sym "update"))) post dd m
    H1 st.out n d hms hiv hma hmr hsr hrt hfd hk hfs hst hpe hp hfuel (by rw [show k + 3 = k + 1 + 2 by omega]; exact hN)
    (hfld r fr hrw hw) hcn hfit hsb hrc hor (by rw [hkey]; exact hk) (by rw [hkey]; exact hkr) (by rw [plainKeyOk, hikey]; exact hkc)
    (hfld o fs how hfs) hpe hnew

/-- このファイルのプログラムが作るメソッド表（`runTop` がクラスの定義ごとに先頭に足すのと同じ順）。 -/
def progMs : Methods :=
  [Observable.«Observable», Observable.«Ticker», Observable.«Watcher», Observable.«Stock», Observable.«Quitter», Observable.«Switcher», Observable.«Recruiter», Observable.«Log»].foldl
    (fun ms cd => cd.methodsIn ms ++ ms) []

/-- このファイルのクラスは、上の定理のメソッド表の前提（内部の名前を横取りしない）を満たす。 -/
theorem prog_tables :
    notTaken progMs (methodKey "Ticker" "%ivar_defined") = true ∧ notTaken progMs (methodKey "Stock" "%ivar_defined") = true ∧
    notTaken progMs (methodKey "Watcher" "%splat") = true ∧ notTaken progMs (methodKey "Log" "%splat") = true ∧
    notTaken progMs (methodKey "Quitter" "%splat") = true ∧ notTaken progMs (methodKey "Switcher" "%splat") = true ∧
    notTaken progMs (methodKey "Recruiter" "%splat") = true ∧
    notTaken progMs (methodKey "Watcher" "respond_to?") = true ∧ notTaken progMs (methodKey "Log" "respond_to?") = true := by
  decide +kernel


end SpinelSem.Specs.Observable
