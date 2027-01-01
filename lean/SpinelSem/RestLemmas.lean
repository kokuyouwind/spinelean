import SpinelSem.ArrayEqLemmas
import SpinelSem.ObjectIntrospectLemmas

/-!
# 可変長引数のあるメソッドの呼び出しと `*xs` の呼び出し

docs/decisions/2026-12-16-rest-setter.md。Spinel の packages/observer（Observable）の `notify_observers(*arg)` と
`k.__send__(v, *arg)` を読むための補題。

- `table_call_rest`: `def m(a, *r)` の呼び出しは、入りきらない引数を新しい配列（ヒープの末尾）にまとめて `r` に入れ、本体を実行する
- `notTaken`: メソッド表が内部の名前（`C#%splat`・`C#%ivar_defined`）を横取りしない（具体的な表なら `decide` で決まる）
- `table_splat`・`table_splat'`: `o.%splat(:m, xs)`（`o.__send__(m, *xs)`）は、配列 `xs` の要素を並べて `o.m(...)` を呼ぶのと同じ
- `table_ivar_defined`: `defined?(@x)` は、ヒープのオブジェクトのインスタンス変数の表に `@x` があれば `"instance-variable"`、なければ nil
- `hashObjKeyOk_append`・`hashObjKeyOk_set`: クラスの印でないものをヒープの末尾に足しても、置き換えても、Hash のキーにできるクラスは変わらない
- `table_respond_to`: `o.respond_to?(:m)` は、`o` のクラスの表に `m` があれば true
- `hashRefKeyO_obj`: Hash のメソッドにユーザーのクラスのオブジェクトのキーを渡すと、同一性で比べる `hashObjKeyO` になる
- `objKey_ne`: Hash のキーにできるユーザーのクラスは、Array・Proc・Hash・String ではない
- `table_call_opt`: 既定引数を省いた呼び出しは、省いた引数に既定値を代入してから本体を実行する（`MethodDef.withDefaults`）
-/

namespace SpinelSem

theorem table_call_rest {ms : Methods} {k : Nat} {f r : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hrs : m.rest = some r) (hl : m.params.length ≤ vs.length)
    (hb : denote (table ms k) m.body c
      { st with heap := (st.heap ++ [.arr (vs.drop m.params.length)])
                env := ((m.params ++ [r]).zip (vs.take m.params.length ++ [.ref "Array" st.heap.length])) } = (.ok v, st2))
    (hp : m.body.hasProcRet = false := by no_proc_ret) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  have hl' : (m.params ++ [r]).length = (vs.take m.params.length ++ [Value.ref "Array" st.heap.length]).length := by
    simp [Nat.min_eq_left hl]
  simp [invokeO, invokeDefO, invokeDefN, hf, hrs, hl, MethodDef.restDef, hl', hb, hp, withHomeO]

/-- 既定引数を省いた呼び出しを本体の実行に書き換える: 省いた引数に既定値を代入する本体（`m.withDefaults`）が値 `v` を返すなら、
呼び出しも `v` を返し、ローカル変数は元に戻る。 -/
theorem table_call_opt {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length ≠ vs.length) (ho : m.optOk vs.length = true)
    (hb : denote (table ms k) (m.withDefaults vs.length).body c { st with env := m.params.zip vs } = (.ok v, st2))
    (hp : (m.withDefaults vs.length).body.hasProcRet = false) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, invokeDefO, hf, hl, ho, hb, hp, hr, withHomeO, catchRetO]

theorem table_splat {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c h : String} {a A : Nat} {d : MethodDef}
    {xs : List Value} (hk : hashObjKeyOk st.heap c = true) (hp : '%' ∉ h.toList)
    (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = some d) (hs : ms.find? (methodKey c "%splat") = none)
    (hb : blockTarget? ms (methodKey c "%splat") = none) (ha : procArgTarget? ms (methodKey c "%splat") = none)
    (he : builtinEnumTarget? (methodKey c "%splat") = none) (hA : arrGet st.heap A = some xs) :
    table ms (k + 1) (methodKey c "%splat") [.ref c a, .sym h, .ref "Array" A] cx st =
      table ms (k + 1) (methodKey c h) (.ref c a :: xs) cx st := by
  have hc : methodKey c "%splat" ≠ procCallName := fun h => by
    have := congrArg (fun s => s.toList.length) h; simp [methodKey, procCallName] at this
  have h1 : methodKey c "%splat" ≠ methodKey c "respond_to?" := by simp [methodKey]
  have h2 : methodKey c "%splat" ≠ methodKey c "__send__" := by simp [methodKey]
  have h3 : methodKey c "%splat" ≠ methodKey c "send" := by simp [methodKey]
  have h4 : methodKey c "%splat" ≠ methodKey c digOn := by simp [methodKey, digOn]
  have h5 : methodKey c "%splat" ≠ methodKey c "public_send" := by simp [methodKey]
  rw [table_succ, table_succ]
  simp [invokeO, hs, hb, ha, hc, he, objIntrospect, sendNameArgs, Value.className, hk, h1, h2, h3, h4, h5, hA, hp, hi, hf, worldHook?_none_of_def hf]


/-- メソッド表が名前 `f`（`C#%splat`・`C#%ivar_defined` などの内部の名前）を横取りしない: 表にもそのブロック版・`&proc` 版にも、
組み込みの Enumerable の本体にもない。具体的な表なら `decide` で決まる。 -/
def notTaken (ms : Methods) (f : String) : Bool :=
  (ms.find? f).isNone && (blockTarget? ms f).isNone && (procArgTarget? ms f).isNone && (builtinEnumTarget? f).isNone

theorem hashObjKeyOk_append {h ys : Heap} (hys : ∀ o ∈ ys, o.noMark) (c : String) :
    hashObjKeyOk (h ++ ys) c = hashObjKeyOk h c := by
  simp [hashObjKeyOk, structMembersH_append_noMark hys]

theorem hashObjKeyOk_set {h : Heap} {a : Nat} {o o' : HeapObj} (ha : h[a]? = some o) (ho : o.noMark) (ho' : o'.noMark)
    (c : String) : hashObjKeyOk (h.set a o') c = hashObjKeyOk h c := by
  simp [hashObjKeyOk, structMembersH_set_noMark ho ho' ha]

theorem objKey_ne {h : Heap} {c : String} (hk : hashObjKeyOk h c = true) :
    (c = "Array") = False ∧ (c = "Proc") = False ∧ (c = "Hash") = False ∧ (c = "String") = False := by
  simp only [hashObjKeyOk, builtinClassNames, Bool.and_eq_true, Bool.not_eq_true'] at hk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [eq_iff_iff, iff_false]; rintro rfl; simp at hk)

theorem hashRefKeyO_obj {st : St} {a b : Nat} {c f : String} {r : List Value} (hk : hashObjKeyOk st.heap c = true) :
    hashRefKeyO a f (.ref c b :: r) st = hashObjKeyO a (.ref c b) f r st := by
  have hs : c ≠ "String" ∧ c ≠ "Array" ∧ c ≠ "Hash" ∧ c ≠ "Set" := by
    simp only [hashObjKeyOk, builtinClassNames, Bool.and_eq_true, Bool.not_eq_true'] at hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at hk)
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold hashRefKeyO
  split
  · rename_i heq; simp only [List.cons.injEq, Value.ref.injEq] at heq; exact absurd heq.1.1 h1
  · rename_i heq; simp only [List.cons.injEq, Value.ref.injEq] at heq; exact absurd heq.1.1 h2
  · rename_i heq; simp only [List.cons.injEq, Value.ref.injEq] at heq; exact absurd heq.1.1 h3
  · rename_i heq; simp only [List.cons.injEq, Value.ref.injEq] at heq; exact absurd heq.1.1 h4
  · rename_i heq; simp only [List.cons.injEq, Value.ref.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; simp [hk]
  · rename_i hne heq; simp only [List.cons.injEq] at heq
    exact absurd heq.1.symm (hne c b)
  · rename_i heq; cases heq

theorem table_ivar_defined {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c x : String} {a : Nat}
    {fs : List (String × Value)} (hn : notTaken ms (methodKey c "%ivar_defined") = true)
    (hk : hashObjKeyOk st.heap c = true) (hfs : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey c "%ivar_defined") [.ref c a, .str x] cx st =
      (.ok (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil), st) := by
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  have hc : methodKey c "%ivar_defined" ≠ procCallName := fun h => by
    have := congrArg (fun s => s.toList.length) h; simp [methodKey, procCallName] at this
  rw [table_succ]
  simp only [invokeO, hs, hb, ha, hc, ↓reduceIte, he, worldHook?_none_ivar, ivar_defined_heap hk hfs]

theorem table_respond_to {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c h : String} {a : Nat} {d : MethodDef}
    (hn : notTaken ms (methodKey c "respond_to?") = true) (hk : hashObjKeyOk st.heap c = true)
    (hp : '%' ∉ h.toList) (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = some d) :
    table ms (k + 1) (methodKey c "respond_to?") [.ref c a, .sym h] cx st = (.ok (.bool true), st) := by
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  have hc : methodKey c "respond_to?" ≠ procCallName := fun h => by
    have := congrArg (fun s => s.toList.length) h; simp [methodKey, procCallName] at this
  rw [table_succ]
  simp only [invokeO, hs, hb, ha, hc, ↓reduceIte, he, worldHook?_none_of_def hf, respond_to_defined hk hp hi hf]

theorem table_splat' {ms : Methods} {k : Nat} {cx : Ctx} {st : St} {c h : String} {a A : Nat} {d : MethodDef}
    {xs : List Value} (hn : notTaken ms (methodKey c "%splat") = true) (hk : hashObjKeyOk st.heap c = true)
    (hp : '%' ∉ h.toList) (hi : h ≠ "initialize") (hf : ms.find? (methodKey c h) = some d)
    (hA : arrGet st.heap A = some xs) :
    table ms (k + 1) (methodKey c "%splat") [.ref c a, .sym h, .ref "Array" A] cx st =
      table ms (k + 1) (methodKey c h) (.ref c a :: xs) cx st := by
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  exact table_splat hk hp hi hf hs hb ha he hA

end SpinelSem
