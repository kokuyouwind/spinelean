import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ShapeRegistry
import SpinelSem.ClassValueLemmas

/-!
# tests/programs/shape_registry.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShapeRegistry.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShapeRegistry.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShapeRegistry.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShapeRegistry

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shape_registry.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShapeRegistry.program =
      { stdout := "[Square, Bar]\n36\n12\nBar\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open ShapeRegistry in
/-- `Shape` と同じ initialize を持つ、このファイルのクラス `C`（`Shape` 自身と、initialize を定義し直さない下のクラス）。 -/
structure ShapeClass (ms : Methods) (h : Heap) (C : String) : Prop where
  init : ms.find? (ctorName C) = some (ClassMember.toMethod C (.defn Shape.«initialize»))
  newable : newableClass h C = true

/-- 大きさ `n` の `C` のオブジェクト。 -/
def shape (C : String) (n : Int) : Value := .obj C [("@size", .int n)]

/-- `C` のクラスの値の `new(n)` は、`@size` が `n` の `C` のオブジェクトを返す（状態は変えない）。 -/
theorem class_new_call {ms : Methods} {C : String} (n : Int) (i : Nat) (c : Ctx) (st : St) (hC : ShapeClass ms st.heap C) :
    dispatch (table ms (i + 1)) .nil "%conv" [.str "%class_new", classVal C, .int n] c st = (.ok (shape C n), st) := by
  refine (dispatchO_class_new c.mode _ st hC.newable [.int n]).trans ?_
  show newObj (table ms (i + 1)) C [.int n] c st = _
  refine newObj_of_body' (m := ShapeRegistry.Shape.«initialize») hC.init rfl rfl ?_
  rw [ShapeRegistry.Code.Shape.«initialize_eq»]
  simp [ShapeRegistry.Code.Shape.«initialize», ShapeRegistry.Shape.«initialize», rubym, ctorKey, ivarSet, ivarSetO,
    curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **inherited の仕様**: `class C < Shape` のたびに Ruby が呼ぶフックは、`KINDS` の末尾に `C` を足す。前に登録したクラスは変えない。 -/
theorem inherited_call {ms : Methods} (hf : ms.find? "Shape.inherited" = some
      { name := "Shape.inherited", params := ["k"], body := ShapeRegistry.Shape.«self.inherited».body })
    (C : String) (i a : Nat) (ks : List Value) (c : Ctx) (st : St)
    (hK : constGet st.heap "Shape::KINDS" = some (.ref "Array" a)) (ha : arrGet st.heap a = some ks) :
    table ms (i + 1) "Shape.inherited" [classVal C] c st =
      (.ok (.ref "Array" a), st.setHeap a (.arr (ks ++ [classVal C]))) := by
  let S : St := { st with env := [("k", classVal C)] }
  rw [table_call (st2 := S.setHeap a (.arr (ks ++ [classVal C]))) hf rfl ?_]
  · rfl
  rw [ShapeRegistry.Code.Shape.«self.inherited_eq»]
  simp [ShapeRegistry.Code.Shape.«self.inherited», S, rubym, constM, constO, hK, Env.lookup_cons, dispatch_array, arraySendO, ha,
    St.setHeap]

/-- **build の仕様**: `Shape.build(i, n)` は、`i` 番目に登録したクラスの、大きさ `n` のオブジェクトを返す。 -/
theorem build_call {ms : Methods} (hf : ms.find? "Shape.build" = some
      { name := "Shape.build", params := ["i", "n"], body := ShapeRegistry.Shape.«self.build».body })
    (C : String) (i a : Nat) (ks : List Value) (j n : Int) (c : Ctx) (st : St)
    (hK : constGet st.heap "Shape::KINDS" = some (.ref "Array" a)) (ha : arrGet st.heap a = some ks)
    (hj : arrIndex ks j = classVal C) (hC : ShapeClass ms st.heap C) :
    table ms (i + 2) "Shape.build" [.int j, .int n] c st = (.ok (shape C n), st) := by
  let S : St := { st with env := [("i", .int j), ("n", .int n)] }
  rw [table_call (st2 := S) hf rfl ?_ rfl]
  rw [ShapeRegistry.Code.Shape.«self.build_eq»]
  have hn := class_new_call n i c S hC
  simp [ShapeRegistry.Code.Shape.«self.build», S, rubym, constM, constO, hK, Env.lookup_cons, dispatch_array, arraySendO, ha, hj] at hn ⊢
  exact hn

/-- **scale の仕様**: どのクラス `C` のオブジェクトでも、`scale(k)` は大きさが `k` 倍の、同じクラス `C` のオブジェクトを返す
（`Shape` のオブジェクトにならない）。前提: Spinel モードでは積が int64 に収まること。 -/
theorem scale_call {ms : Methods} {f C : String} (hf : ms.find? f = some
      { name := f, params := [selfKey, "k"], body := ShapeRegistry.Shape.«scale».body })
    (i : Nat) (n k : Int) (c : Ctx) (st : St) (hC : ShapeClass ms st.heap C) (hu : userObjClass st.heap C = true)
    (hm : Fits c.mode (n * k)) :
    table ms (i + 2) f [shape C n, .int k] c st = (.ok (shape C (n * k)), st) := by
  let S : St := { st with env := [(selfKey, shape C n), ("k", .int k)] }
  rw [table_call (st2 := S) hf rfl ?_ rfl]
  rw [ShapeRegistry.Code.Shape.«scale_eq»]
  have hn := class_new_call (n * k) i c S hC
  have hc : dispatch (table ms (i + 1)) .nil "%conv" [.str "%class", shape C n] c S = (.ok (classVal C), S) :=
    dispatchO_class c.mode _ S (by simp [shape, valueClass?, valueClass?.plain, S, hu])
  have hs : ivar "@size" c S = (.ok (.int n), S) := by
    refine (ivar_run_of "@size" (fs := [("@size", .int n)]) ?_).trans ?_
    · simp [S, shape, curFields, ctorKey, selfKey, List.lookup]
    · simp [Env.lookup, List.lookup]
  have he : evalSelf S.env = .ok (shape C n) := by simp [S, evalSelf, selfKey, List.lookup]
  have hk : S.env.lookup "k" = .int k := by simp [S, Env.lookup, List.lookup, selfKey]
  show ShapeRegistry.Code.Shape.«scale» (table ms (i + 1)) c S = _
  simp [ShapeRegistry.Code.Shape.«scale», rubym, selfVal, liftE, he, hc, hs, hk, evalBinOp_mul hm, hn]

/-- 配列の中身を書き換えても、定数の値は変わらない。 -/
theorem constGet_set_arr (zs : List Value) (x : String) : ∀ (h : Heap) (a : Nat) (ks : List Value), arrGet h a = some ks →
    constGet (h.set a (.arr zs)) x = constGet h x
  | [], _, _, _ => rfl
  | o :: h, 0, ks, ha => by cases o <;> simp_all [arrGet, constGet]
  | o :: h, a + 1, ks, ha => by
    have ih := constGet_set_arr zs x h a ks (by simpa [arrGet] using ha)
    cases o <;> simp [constGet, ih]

/-- **登録したクラスは作れる**: `C` が `Shape` を継承したときのフックの後では、`Shape.build` に登録の順番（前に登録した数）を渡すと
`C` のオブジェクトができる。 -/
theorem inherited_then_build {ms : Methods} (hf : ms.find? "Shape.inherited" = some
      { name := "Shape.inherited", params := ["k"], body := ShapeRegistry.Shape.«self.inherited».body })
    (hb : ms.find? "Shape.build" = some
      { name := "Shape.build", params := ["i", "n"], body := ShapeRegistry.Shape.«self.build».body })
    (C : String) (i a : Nat) (ks : List Value) (n : Int) (c : Ctx) (st : St)
    (hK : constGet st.heap "Shape::KINDS" = some (.ref "Array" a)) (ha : arrGet st.heap a = some ks)
    (hC : ShapeClass ms (st.setHeap a (.arr (ks ++ [classVal C]))).heap C) :
    ∃ st', table ms (i + 1) "Shape.inherited" [classVal C] c st = (.ok (.ref "Array" a), st') ∧
      table ms (i + 2) "Shape.build" [.int ks.length, .int n] c st' = (.ok (shape C n), st') := by
  refine ⟨_, inherited_call hf C i a ks c st hK ha, build_call hb C i a (ks ++ [classVal C]) ks.length n c _ ?_ ?_ ?_ hC⟩
  · exact (constGet_set_arr _ _ _ _ _ ha).trans hK
  · refine arrGet_set_self (Nat.lt_of_not_le fun hl => ?_) _
    simp [arrGet, List.getElem?_eq_none hl] at ha
  · have hn : normIndex (ks.length + 1) (ks.length : Int) = ks.length := by simp [normIndex]; omega
    simp [arrIndex, hn]
    omega

end SpinelSem.Specs.ShapeRegistry
