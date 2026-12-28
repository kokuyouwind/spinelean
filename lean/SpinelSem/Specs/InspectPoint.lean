import SpinelSem.FromRuby.InspectPoint
import SpinelSem.InspectLemmas
import SpinelSem.SpecSupport
import SpinelSem.StrMiscLemmas

/-!
# tests/programs/inspect_point.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InspectPoint.Code.<メソッド名>`）と、
それが評価器と一致すること（`InspectPoint.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InspectPoint.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InspectPoint

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inspect_point.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InspectPoint.program =
      { stdout := "(1, 2)\n(-3, 40)\n#<Cell:0x0000000000000000 @v=5, @next=nil>\n[(0, 7), #<Cell:0x0000000000000000 @v=:a, @next=nil>]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- inspect_point.rb のメソッド表。 -/
def ipMs : Methods := InspectPoint.«Point».toMethods ++ InspectPoint.«Cell».toMethods ++
  [InspectPoint.«show», InspectPoint.«show_cell»]

theorem isAscii_toString_int (x : Int) : isAscii (toString x) = true := by
  cases x with
  | ofNat n => exact isAscii_toString_nat n
  | negSucc n =>
    show isAscii ("-" ++ toString ((n + 1 : Nat) : Int)) = true
    rw [isAscii_append, isAscii_toString_nat]; rfl

/-- `Point.new(x, y)` の値（`@x` を先に代入したので、表では `@y` が先頭）。 -/
def pointVal (x y : Int) : Value := .obj "Point" [("@y", .int y), ("@x", .int x)]

/-- `Point#inspect` が返す文字列 `(x, y)`。 -/
def pointShow (x y : Int) : String := "(" ++ toString x ++ ", " ++ toString y ++ ")"

/-- `Cell.new(v)` の値。 -/
def cellVal (v : Value) : Value := .obj "Cell" [("@next", .nil), ("@v", v)]

/-- `Struct` でない名前のクラス（ヒープに Struct の定義がない）。 -/
def NoStruct (h : Heap) : Prop := structMembersH h "Point" = none ∧ structMembersH h "Cell" = none

theorem point_new (k : Nat) (x y : Int) (c : Ctx) (st : St) :
    newObj (table ipMs (k + 1)) "Point" [.int x, .int y] c st = (.ok (pointVal x y), st) := by
  refine newObj_of_body (m := InspectPoint.Point.«initialize») (v := .int y)
    { env := [(ctorKey, pointVal x y), ("x", .int x), ("y", .int y)], out := st.out, heap := st.heap, frames := st.frames }
    rfl rfl rfl ?_ ?_ rfl rfl
  · rw [InspectPoint.Code.Point.«initialize_eq»]
    simp [InspectPoint.Code.Point.«initialize», rubym, ivarSet, ivarSetO, curRef, setIvar, List.lookup, ctorKey, Env.set,
      Env.put, pointVal, InspectPoint.Point.«initialize»]
  · simp [Env.lookup, List.lookup, pointVal]

theorem cell_new (k : Nat) (v : Value) (c : Ctx) (st : St) :
    newObj (table ipMs (k + 1)) "Cell" [v] c st = (.ok (cellVal v), st) := by
  refine newObj_of_body (m := InspectPoint.Cell.«initialize») (v := .nil)
    { env := [(ctorKey, cellVal v), ("v", v)], out := st.out, heap := st.heap, frames := st.frames }
    rfl rfl rfl ?_ ?_ rfl rfl
  · rw [InspectPoint.Code.Cell.«initialize_eq»]
    simp [InspectPoint.Code.Cell.«initialize», rubym, ivarSet, ivarSetO, curRef, setIvar, List.lookup, ctorKey, Env.set,
      Env.put, cellVal, InspectPoint.Cell.«initialize»]
  · simp [Env.lookup, List.lookup, cellVal]

/-- **`Point#inspect` の仕様**: `(x, y)` を返し、状態を変えない。 -/
theorem point_inspect (k : Nat) (x y : Int) (c : Ctx) (st : St) :
    table ipMs (k + 1) (methodKey "Point" "inspect") [pointVal x y] c st = (.ok (.str (pointShow x y)), st) := by
  refine table_call_pure { st with env := [("%bt2v", .int y), ("%bt1v", .int x), (selfKey, pointVal x y)] }
    (m := ClassMember.toMethod "Point" (.defn InspectPoint.Point.«inspect»)) rfl rfl ?_ rfl rfl
  show denote (table ipMs k) InspectPoint.Point.«inspect».body c { st with env := [(selfKey, pointVal x y)] } = _
  rw [InspectPoint.Code.Point.«inspect_eq»]
  have hx := ivar_run_of (st := { st with env := [(selfKey, pointVal x y)] }) (c := c) "@x" (fs := [("@y", .int y), ("@x", .int x)]) rfl
  have hy := ivar_run_of (st := { st with env := [("%bt1v", .int x), (selfKey, pointVal x y)] }) (c := c) "@y"
    (fs := [("@y", .int y), ("@x", .int x)]) rfl
  simp [Env.lookup, List.lookup, selfKey] at hx hy
  simp [InspectPoint.Code.Point.«inspect», RubyM.bind_run, strLit_run, hx, hy, assign_run, var_run, orM_run, isAM_run, interp_run, interpStr,
    Value.toS, pointShow, isAscii, String.append_assoc, Env.set, Env.lookup, List.lookup, selfKey, show isAVH st.heap (.int x) "Array" = false from by unfold isAVH; rfl,
    show isAVH st.heap (.int x) "Hash" = false from by unfold isAVH; rfl, show isAVH st.heap (.int y) "Array" = false from by unfold isAVH; rfl,
    show isAVH st.heap (.int y) "Hash" = false from by unfold isAVH; rfl, Value.truthy]

theorem point_class {h : Heap} (hs : NoStruct h) :
    hashObjKeyOk h "Point" = true ∧ userObjClass h "Point" = true := by
  simp [hashObjKeyOk, userObjClass, hs.1]; decide

theorem cell_class {h : Heap} (hs : NoStruct h) :
    hashObjKeyOk h "Cell" = true ∧ userObjClass h "Cell" = true := by
  simp [hashObjKeyOk, userObjClass, hs.2]; decide

theorem inspectTop_obj (h : Heap) {cls : String} (fs : List (String × Value)) (hc : cls = "Point" ∨ cls = "Cell") :
    inspectTop? h (.obj cls fs) = none := by
  rcases hc with rfl | rfl <;>
    simp [inspectTop?, inspectV?, valInspect?, reObjInspect?, regexpOf?, encodingOf?, timeOf?, classValOf?, mdOf?]

/-- **`show(x, y)` の仕様**: `Point#inspect` の `(x, y)` を1行書き、作った Point を返す（ほかの状態は変えない）。 -/
theorem show_call (k : Nat) (x y : Int) (c : Ctx) (st : St) (hs : NoStruct st.heap) :
    table ipMs (k + 1 + 1 + 1) "show" [.int x, .int y] c st =
      (.ok (pointVal x y), { st with out := (pointShow x y ++ "\n") :: st.out }) := by
  obtain ⟨hk, hu⟩ := point_class hs
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [("x", .int x), ("y", .int y)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hinv : table ipMs (k + 1 + 1) (methodKey "Point" "%inspect") [.obj "Point" [("@y", .int y), ("@x", .int x)]] c S =
      (.ok (.str (pointShow x y)), S) := by
    rw [table_inspect_obj (by decide +kernel) (hSh ▸ hk) (hSh ▸ hu) rfl]
    exact point_inspect (k + 1) x y c S
  have hasc : isAscii (pointShow x y) = true := by
    simp only [pointShow, isAscii_append, isAscii_toString_int]; decide
  have hb : denote (table ipMs (k + 1 + 1)) InspectPoint.«show».body c S =
      (.ok (pointVal x y), { S with out := (pointShow x y ++ "\n") :: S.out }) := by
    rw [InspectPoint.Code.«show_eq»]
    have hx : var "x" c S = (.ok (.int x), S) := by rw [var_run, hS]; rfl
    have hy : var "y" c S = (.ok (.int y), S) := by rw [var_run, hS]; rfl
    rw [InspectPoint.Code.«show», RubyM.bind_run_ok hx, RubyM.bind_run_ok hy, RubyM.bind_run_ok (point_new (k + 1) x y c S)]
    exact pD_obj_inspect (hSh ▸ hu) (inspectTop_obj _ _ (.inl rfl)) hinv hasc
  subst hS
  rw [table_call rfl rfl hb]

/-- `Cell` の既定の `inspect` の文字列。 -/
def cellShow (v : Int) : String := "#<Cell:0x0000000000000000 @v=" ++ toString v ++ ", @next=nil>"

/-- **`show_cell(v)` の仕様**: 既定の `Object#inspect` の `#<Cell:0x0000000000000000 @v=v, @next=nil>`（アドレスは意味論の
決まった文字列）を1行書き、作った Cell を返す。 -/
theorem show_cell_call (k : Nat) (v : Int) (c : Ctx) (st : St) (hs : NoStruct st.heap) :
    table ipMs (k + 1 + 1 + 1) "show_cell" [.int v] c st =
      (.ok (cellVal (.int v)), { st with out := (cellShow v ++ "\n") :: st.out }) := by
  obtain ⟨hk, hu⟩ := cell_class hs
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [("v", .int v)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hinv : table ipMs (k + 1 + 1) (methodKey "Cell" "%inspect") [.obj "Cell" [("@next", .nil), ("@v", .int v)]] c S =
      (.ok inspectDefaultMark, S) :=
    table_inspect_obj_default (by decide +kernel) (hSh ▸ hk) (hSh ▸ hu) rfl (by decide +kernel) rfl (by decide +kernel)
  have hp := pD_obj_default (inv := fun g ws s => table ipMs (k + 1 + 1) g ws c s) (fun w => (valInspect? w).getD "")
    (hSh ▸ hu) (inspectTop_obj _ _ (.inr rfl)) hinv (by
      intro p hp
      simp [ivarsShown] at hp
      rcases hp with rfl | rfl <;> simp [Value.plainShow, inspectV?, valInspect?])
  have hb : denote (table ipMs (k + 1 + 1)) InspectPoint.«show_cell».body c S =
      (.ok (cellVal (.int v)), { S with out := (cellShow v ++ "\n") :: S.out }) := by
    rw [InspectPoint.Code.«show_cell_eq»]
    have hv : var "v" c S = (.ok (.int v), S) := by rw [var_run, hS]; rfl
    rw [InspectPoint.Code.«show_cell», RubyM.bind_run_ok hv, RubyM.bind_run_ok (cell_new (k + 1) (.int v) c S)]
    show pD (fun g ws s => table ipMs (k + 1 + 1) g ws c s) [.obj "Cell" [("@next", .nil), ("@v", .int v)]] S = _
    rw [hp]
    have hi : ivarsShown [("@next", .nil), ("@v", .int v)] = [("@v", .int v), ("@next", .nil)] := by
      simp [ivarsShown, show isMadeName "@next" = false from by decide +kernel, show isMadeName "@v" = false from by decide +kernel]
    have hn : shownName "Cell" = "Cell" := by decide +kernel
    simp [hi, objInspectShown, objInspectAt, hn, cellVal, cellShow, valInspect?, objAddrShown, String.append_assoc, String.intercalate_cons_cons]
    rw [← String.append_assoc, ← String.append_assoc, ← String.append_assoc]; rfl
  subst hS
  rw [table_call rfl rfl hb]

end SpinelSem.Specs.InspectPoint
