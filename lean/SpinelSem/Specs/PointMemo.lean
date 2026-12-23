import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PointMemo
import SpinelSem.OwnKeyLemmas
import SpinelSem.SortBlockLemmas
import SpinelSem.ObjectLemmas

/-!
# tests/programs/point_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PointMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`PointMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PointMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PointMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/point_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PointMemo.program =
      { stdout := "a\nb\nc\n2\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- このファイルの `Point`（initialize・`x`・`y`・`eql?`・`hash`）がメソッド表にある。 -/
structure PointClass (ms : Methods) : Prop where
  init : ms.find? "Point#initialize" =
    some (MethodDef.allocFirst "Point" (ClassMember.toMethod "Point" (.defn PointMemo.Point.«initialize»)))
  x : ms.find? "Point#x" = some (ClassMember.toMethod "Point" (.reader "x"))
  y : ms.find? "Point#y" = some (ClassMember.toMethod "Point" (.reader "y"))
  eql : ms.find? "Point#eql?" = some (ClassMember.toMethod "Point" (.defn PointMemo.Point.«eql?»))
  hash : ms.find? "Point#hash" = some (ClassMember.toMethod "Point" (.defn PointMemo.Point.«hash»))

/-- ファイルの `class Point` を定義したメソッド表は `PointClass` を満たす。 -/
theorem pointClass_program : PointClass (PointMemo.«Point».methodsIn []) := by
  constructor <;> rfl

/-- 座標 `(x, y)` の `Point` の中身（後に代入したものが先頭）。 -/
def point (p : Int × Int) : HeapObj := .fields [("@y", .int p.2), ("@x", .int p.1)]

/-- 座標 `(x, y)` の `Point` の `hash` の形（`[@x, @y].hash`）。 -/
def pointHash (p : Int × Int) : List Value := [arrKeyTag 2, .int p.1, .int p.2]

theorem pointHash_inj (p q : Int × Int) (h : pointHash p = pointHash q) : p = q := by
  simpa [pointHash, Prod.ext_iff] using h

theorem pointHash_plain (p : Int × Int) : hashOpaque (pointHash p) = false := by
  simp [pointHash, hashOpaque, arrKeyTag]

/-- `Point.new(x, y)` は、ヒープの末尾に座標 `(x, y)` のオブジェクトを置く。 -/
theorem point_new {ms : Methods} (hP : PointClass ms) (x y : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table ms (k + 1)) "Point" [.int x, .int y] c st =
      (.ok (.ref "Point" st.heap.length), { st with heap := st.heap ++ [point (x, y)] }) := by
  unfold newObj
  refine (table_call (st2 := St.mk [(ctorKey, .ref "Point" st.heap.length), ("x", .int x), ("y", .int y)] st.out
    (st.heap ++ [point (x, y)]) st.frames) hP.init rfl ?_).trans rfl
  simp [MethodDef.allocFirst, ClassMember.toMethod, PointMemo.Point.«initialize», ctorName, methodKey, denote, rubym,
    ctorKey, denoteArgs_nil, dispatch, dispatchO, allocName, allocO, Env.set, Env.put, Env.lookup, List.lookup, var, ivarSet, ivarSetO, curRef,
    fieldsGet, St.setHeap, Env.ivarUpd, point]

/-- `@x`・`@y` を読むメソッドの本体。 -/
theorem point_ivar {st : St} {b : Nat} {p : Int × Int} (hb : st.heap[b]? = some (point p)) (env : Env)
    (he : curRef env = some b) (c : Ctx) :
    ivar "@x" c { st with env := env } = (.ok (.int p.1), { st with env := env }) ∧
    ivar "@y" c { st with env := env } = (.ok (.int p.2), { st with env := env }) := by
  constructor <;> simp [ivar, ivarO, he, fieldsGetF, fieldsGet, hb, point, Env.lookup, List.lookup]

/-- `p.x`・`p.y` は座標。 -/
theorem point_read {ms : Methods} (hP : PointClass ms) {st : St} {b : Nat} {p : Int × Int}
    (hb : st.heap[b]? = some (point p)) (k : Nat) (c : Ctx) :
    dispatch (table ms (k + 1)) (.ref "Point" b) "x" [] c st = (.ok (.int p.1), st) ∧
    dispatch (table ms (k + 1)) (.ref "Point" b) "y" [] c st = (.ok (.int p.2), st) := by
  have h := point_ivar hb [(selfKey, .ref "Point" b)] rfl c
  constructor
  · rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
    exact (table_call (st2 := { st with env := [(selfKey, .ref "Point" b)] }) hP.x rfl (by
      simpa [ClassMember.toMethod, denote] using h.1)).trans rfl
  · rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
    exact (table_call (st2 := { st with env := [(selfKey, .ref "Point" b)] }) hP.y rfl (by
      simpa [ClassMember.toMethod, denote] using h.2)).trans rfl

/-- `p.hash` は座標から作った形。 -/
theorem point_hash {ms : Methods} (hP : PointClass ms) {st : St} {b : Nat} {p : Int × Int}
    (hb : st.heap[b]? = some (point p)) (k : Nat) (c : Ctx) :
    table ms (k + 1) "Point#hash" [.ref "Point" b] c st =
      (.ok (hashValue (pointHash p)), { st with heap := st.heap ++ [.arr [.int p.1, .int p.2]] }) := by
  have h := point_ivar hb [(selfKey, .ref "Point" b)] rfl c
  refine (table_call (st2 := St.mk [(selfKey, .ref "Point" b)] st.out
    (st.heap ++ [.arr [.int p.1, .int p.2]]) st.frames) hP.hash rfl ?_).trans rfl
  show denote (table ms k) PointMemo.Point.«hash».body c _ = _
  rw [PointMemo.Code.Point.«hash_eq»]
  have hform : ∀ inv, hashFormO inv (St.mk [(selfKey, .ref "Point" b)] st.out
      (st.heap ++ [.arr [.int p.1, .int p.2]]) st.frames) (st.heap.length + 1 + 1) (.ref "Array" st.heap.length) =
      .ok (pointHash p) := by
    intro inv
    simp [hashFormO, strDeref, hashKeyIn, hashKeyLike, hashKeyOk, keyForm, arrGetF, arrGet, pointHash]
  show PointMemo.Code.Point.«hash» (table ms k) c { st with env := [(selfKey, .ref "Point" b)] } = _
  simp [PointMemo.Code.Point.«hash», rubym, h, strLit, arrLit, allocO, dispatch, dispatchO, convO, convKind, convUserObj, convToARecv,
    hashConvO, hform, liftE, evalStr]

/-- `p.eql?(q)` は、座標が同じなら真。 -/
theorem point_eql {ms : Methods} (hP : PointClass ms) {st : St} {a b : Nat} {p : Int × Int}
    (ha : st.heap[a]? = some (point p)) (hb : st.heap[b]? = some (point p)) (k : Nat) (c : Ctx) :
    table ms (k + 2) "Point#eql?" [.ref "Point" a, .ref "Point" b] c st = (.ok (.bool true), st) := by
  let env : Env := [(selfKey, .ref "Point" a), ("other", .ref "Point" b)]
  have h := point_ivar ha env rfl c
  have hr := point_read hP (st := { st with env := env }) hb k c
  refine (table_call (st2 := { st with env := env }) hP.eql rfl ?_).trans rfl
  show denote (table ms (k + 1)) PointMemo.Point.«eql?».body c { st with env := env } = _
  rw [PointMemo.Code.Point.«eql?_eq»]
  have ho : env.lookup "other" = .ref "Point" b := by simp [env, Env.lookup, List.lookup, selfKey]
  simp [PointMemo.Code.Point.«eql?», rubym, h, hr, ho, andM]

/-- 座標 `p` の `Point` は、キーとして `p` を表す。 -/
theorem point_keyed {ms : Methods} (hP : PointClass ms) {st : St} {b : Nat} {p : Int × Int}
    (hb : st.heap[b]? = some (point p)) (hd : definesH st.heap "Point" "hash" = true) (he : definesH st.heap "Point" "eql?" = true)
    (hs : structMembersH st.heap "Point" = none) (k : Nat) (c : Ctx) :
    OwnKeyed (fun g ws s => table ms (k + 2) g ws c s) st "Point" point pointHash b p := by
  constructor
  · have hk : keyForm st.heap (st.heap.length + 1) (.ref "Point" b) = none := by
      simp [keyForm, strDeref, hashKeyOk, structKey, hs]
    have hp : pureCallO (fun g ws s => table ms (k + 2) g ws c s) (methodKey "Point" "hash") [.ref "Point" b] st =
        .ok (hashValue (pointHash p)) := by
      have := point_hash hP hb (k + 1) c
      simp [pureCallO, methodKey, this, heapSame_refl]
    simp [hashFormO, strDeref, hashKeyIn, hashKeyLike, hashKeyOk, hk, hd, hp, hashResult, hashValue, pointHash, arrKeyTag]
  · intro b' hb'
    have := point_eql hP hb hb' k c
    simp [ownEql, he, pureCallO, methodKey, this, heapSame_refl, Except.map, Value.truthy]

/-- **`remember(memo, x, y, v)`**: `memo` が座標から値への表 `m`（`Point` のオブジェクトをキーにした Hash）なら、`v` を返し、`memo` は
座標 `(x, y)` の値を `v` にした表になる（あれば置き換え、なければ末尾に足す）。`Point.new(x, y)` で入れた値が、別に作った
`Point.new(x, y)` で引ける。出力とローカル変数は変わらない。 -/
theorem remember_call {ms : Methods} (hP : PointClass ms) (hf : ms.find? "remember" = some PointMemo.«remember») (a : Nat)
    (m : List ((Int × Int) × Value)) (x y : Int) (v : Value) (k : Nat) (c : Ctx) (st : St)
    (hm : OwnMemo st.heap a "Point" point pointHash m) :
    ∃ h', table ms (k + 3) "remember" [.ref "Hash" a, .int x, .int y, v] c st = (.ok v, { st with heap := h' }) ∧
      OwnMemo h' a "Point" point pointHash (memoSet m (x, y) v) := by
  let env : Env := [("memo", .ref "Hash" a), ("x", .int x), ("y", .int y), ("v", v)]
  have hset : ("Point" : String) ≠ "Set" := by decide
  have hcls : ("Point" : String) ∉ ["Array", "Hash", "Set", "String"] := by decide
  have hsnap : ∀ p b, akeySnaps [point p] b = [] := fun _ _ => rfl
  -- `Point.new(x, y)` を作って `store`
  let h1 := st.heap ++ [point (x, y)]
  have hm1 : OwnMemo h1 a "Point" point pointHash m := hm.append _ (hsnap _) rfl
  have hb1 : h1[st.heap.length]? = some (point (x, y)) := List.getElem?_concat_length ..
  obtain ⟨h2, hstore, hm2⟩ := OwnMemo.store (st := { st with env := env, heap := h1 }) v hset pointHash_inj pointHash_plain
    (by intro _ _ _ _ h; simp [point] at h) hm1 (point_keyed hP hb1 hm1.hash hm1.eql hm1.plain k c) hb1
    (by simp [h1, akeySnaps_append, hsnap, hm.fresh])
  -- `Point.new(x, y)` をもう1つ作って `[]`
  let h3 := h2 ++ [point (x, y)]
  have hm3 : OwnMemo h3 a "Point" point pointHash (memoSet m (x, y) v) := hm2.append _ (hsnap _) rfl
  have hb2 : h3[h2.length]? = some (point (x, y)) := List.getElem?_concat_length ..
  have hget := OwnMemo.get (st := { st with env := env, heap := h3 }) hset pointHash_inj pointHash_plain hm3
    (point_keyed hP hb2 hm3.hash hm3.eql hm3.plain k c)
  rw [lookup_memoSet] at hget
  refine ⟨h3, ?_, hm3⟩
  have hn1 := point_new hP x y (k + 1) c { st with env := env }
  have hn2 := point_new hP x y (k + 1) c { st with env := env, heap := h2 }
  have hd1 := dispatch_ownKey (table ms (k + 2)) a st.heap.length (f := "store") [v] (ctx := c)
    (st := { st with env := env, heap := h1 }) hm1.hash hcls
  have hd3 := dispatch_ownKey (table ms (k + 2)) a h2.length (f := "[]") [] (ctx := c)
    (st := { st with env := env, heap := h3 }) hm3.hash hcls
  refine (table_call (st2 := { st with env := env, heap := h3 }) (v := v) hf rfl ?_).trans rfl
  rw [PointMemo.Code.«remember_eq»]
  have e1 : env.lookup "memo" = .ref "Hash" a := by simp [env, Env.lookup, List.lookup]
  have e2 : env.lookup "x" = .int x := by simp [env, Env.lookup, List.lookup]
  have e3 : env.lookup "y" = .int y := by simp [env, Env.lookup, List.lookup]
  have e4 : env.lookup "v" = v := by simp [env, Env.lookup, List.lookup]
  show PointMemo.Code.«remember» (table ms (k + 2)) c { st with env := env } = _
  simp only [PointMemo.Code.«remember», RubyM.bind_run, var_run, bindO_ok, e1, e2, e3, e4, hn1]
  rw [show ({ st with env := env } : St).heap ++ [point (x, y)] = h1 from rfl, hd1, hstore]
  simp only [bindO_ok, e1, e2, e3, hn2]
  exact hd3.trans hget

end SpinelSem.Specs.PointMemo
