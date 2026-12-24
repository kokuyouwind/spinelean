import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DefaultHeight
import SpinelSem.HeapLemmas
import SpinelSem.ObjectLemmas
import SpinelSem.RestLemmas

/-!
# tests/programs/default_height.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DefaultHeight.Code.<メソッド名>`）と、
それが評価器と一致すること（`DefaultHeight.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DefaultHeight.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DefaultHeight

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/default_height.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DefaultHeight.program =
      { stdout := "18\n12\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- このファイルの `Rect` のメソッドがメソッド表にある。 -/
structure RectClass (ms : Methods) : Prop where
  init : ms.find? "Rect#initialize" =
    some (MethodDef.allocFirst "Rect" (ClassMember.toMethod "Rect" (.defn DefaultHeight.Rect.«initialize»)))
  double : ms.find? "Rect#double" = some (ClassMember.toMethod "Rect" (.defn DefaultHeight.Rect.«double»))
  area : ms.find? "Rect#area" = some (ClassMember.toMethod "Rect" (.defn DefaultHeight.Rect.«area»))

/-- ファイルの `class Rect` を定義したメソッド表は `RectClass` を満たす。 -/
theorem rectClass_program : RectClass (DefaultHeight.«Rect».methodsIn []) := by
  constructor <;> rfl

/-- `double(n)` は `n * 2`。作りかけの `Rect` に呼んでも、状態を変えない。 -/
theorem double_call {ms : Methods} (hR : RectClass ms) (o : Nat) (n : Int) (k : Nat) (c : Ctx) (st : St)
    (hr : Fits c.mode (n * 2)) :
    dispatch (table ms (k + 1)) (.ref "Rect" o) "double" [.int n] c st = (.ok (.int (n * 2)), st) := by
  rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
  refine table_call_pure { st with env := [(selfKey, .ref "Rect" o), ("n", .int n)] } hR.double rfl ?_ rfl
  show denote (table ms k) DefaultHeight.Rect.«double».body c _ = _
  rw [DefaultHeight.Code.Rect.«double_eq»]
  simp [DefaultHeight.Code.Rect.«double», ClassMember.toMethod, DefaultHeight.Rect.«double», Env.lookup, List.lookup, rubym, selfKey, hr]

/-- `Rect.new` が置くオブジェクトの中身。 -/
def rectFields (w h : Int) : HeapObj := .fields [("@h", .int h), ("@w", .int w)]

/-- **`Rect.new(w)`**: 高さを省くと、`initialize` が作りかけの自分の `double` を呼び、高さ `w * 2` のオブジェクトをヒープの末尾に置く。 -/
theorem rect_new_default {ms : Methods} (hR : RectClass ms) (w : Int) (k : Nat) (c : Ctx) (st : St)
    (hr : Fits c.mode (w * 2)) :
    newObj (table ms (k + 2)) "Rect" [.int w] c st =
      (.ok (.ref "Rect" st.heap.length), { st with heap := st.heap ++ [rectFields w (w * 2)] }) := by
  unfold newObj
  have hd := double_call hR st.heap.length w k c (St.mk [(ctorKey, .ref "Rect" st.heap.length), ("h", .sym "%unset"), ("w", .int w)] st.out
    (st.heap ++ [.fields []]) st.frames) hr
  refine (table_call_opt (st2 := St.mk [("h", .int (w * 2)), (ctorKey, .ref "Rect" st.heap.length), ("w", .int w)] st.out
    (st.heap ++ [rectFields w (w * 2)]) st.frames) hR.init (by simp; decide) rfl ?_ rfl).trans rfl
  have ha : dispatch (table ms (k + 1)) (.obj "Rect" []) "%alloc" [] c
      { st with env := [("h", .sym "%unset"), (ctorKey, .obj "Rect" []), ("w", .int w)] } =
      (.ok (.ref "Rect" st.heap.length), { st with
        env := [("h", .sym "%unset"), (ctorKey, .obj "Rect" []), ("w", .int w)], heap := st.heap ++ [.fields []] }) := by
    simp [dispatch, dispatchO, allocName, allocO]
  have hs : ∀ h, isAVH h (.sym "%unset") "Symbol" = true := fun _ => rfl
  simp only [ctorKey] at ha hd
  simp [MethodDef.withDefaults, defaultsPrefix, MethodDef.allocFirst, ClassMember.toMethod, DefaultHeight.Rect.«initialize», ctorName, methodKey, denote, rubym,
    ctorKey, selfKey, denoteArgs_nil, allocName, ha, hd, Env.set, Env.put, Env.lookup, List.lookup, var, ivarSet, ivarSetO, curRef,
    fieldsGet, St.setHeap, Env.ivarUpd, selfVal, evalSelf, liftE, rectFields, isAM_run, hs, symLit_run, denoteArgs_cons]

/-- **`Rect.new(w, h)`**: 高さを渡すと `double` は呼ばれず、その高さのオブジェクトをヒープの末尾に置く。 -/
theorem rect_new {ms : Methods} (hR : RectClass ms) (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Rect" [.int w, .int h] c st =
      (.ok (.ref "Rect" st.heap.length), { st with heap := st.heap ++ [rectFields w h] }) := by
  unfold newObj
  refine (table_call (st2 := St.mk [(ctorKey, .ref "Rect" st.heap.length), ("w", .int w), ("h", .int h)] st.out
    (st.heap ++ [rectFields w h]) st.frames) hR.init rfl ?_).trans rfl
  have ha : dispatch (table ms (k + 1)) (.obj "Rect" []) "%alloc" [] c
      { st with env := [(ctorKey, .obj "Rect" []), ("w", .int w), ("h", .int h)] } =
      (.ok (.ref "Rect" st.heap.length), { st with
        env := [(ctorKey, .obj "Rect" []), ("w", .int w), ("h", .int h)], heap := st.heap ++ [.fields []] }) := by
    simp [dispatch, dispatchO, allocName, allocO]
  have hs : ∀ h', isAVH h' (.int h) "Symbol" = false := fun _ => rfl
  simp only [ctorKey] at ha
  simp [MethodDef.allocFirst, ClassMember.toMethod, DefaultHeight.Rect.«initialize», ctorName, methodKey, denote, rubym,
    ctorKey, selfKey, denoteArgs_nil, allocName, ha, Env.set, Env.put, Env.lookup, List.lookup, var, ivarSet, ivarSetO, curRef,
    fieldsGet, St.setHeap, Env.ivarUpd, selfVal, evalSelf, liftE, rectFields, isAM_run, hs, symLit_run]

/-- `area` は幅と高さの積。 -/
theorem area_call {ms : Methods} (hR : RectClass ms) {st : St} {o : Nat} {w h : Int} (ho : st.heap[o]? = some (rectFields w h))
    (k : Nat) (c : Ctx) (hr : Fits c.mode (w * h)) :
    dispatch (table ms (k + 1)) (.ref "Rect" o) "area" [] c st = (.ok (.int (w * h)), st) := by
  have hi : ∀ x v, Env.lookup [("@h", Value.int h), ("@w", Value.int w)] x = v →
      ivar x c { st with env := [(selfKey, .ref "Rect" o)] } = (.ok v, { st with env := [(selfKey, .ref "Rect" o)] }) := by
    intro x v hv
    simp [ivar, ivarO_ref (st := { st with env := [(selfKey, .ref "Rect" o)] }) rfl
      (show _ = some [("@h", .int h), ("@w", .int w)] by simp [fieldsGet, ho, rectFields]), hv]
  rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
  refine table_call_pure { st with env := [(selfKey, .ref "Rect" o)] } hR.area rfl ?_ rfl
  show denote (table ms k) DefaultHeight.Rect.«area».body c { st with env := [(selfKey, .ref "Rect" o)] } = _
  rw [DefaultHeight.Code.Rect.«area_eq»]
  simp [DefaultHeight.Code.Rect.«area», rubym, hi "@w" (.int w) rfl, hi "@h" (.int h) rfl, hr]

/-- **`square_pair(w)`** は、幅 `w`・高さ `w * 2` の面積 `w * (w * 2)` を返す（オブジェクトを1つヒープに残す）。
Spinel モードでは、高さと面積が 64 ビットに収まるときの話。 -/
theorem square_pair_call {ms : Methods} (hms : ms.find? "square_pair" = some DefaultHeight.«square_pair») (hR : RectClass ms)
    (w : Int) (k : Nat) (c : Ctx) (st : St) (h1 : Fits c.mode (w * 2)) (h2 : Fits c.mode (w * (w * 2))) :
    table ms (k + 3) "square_pair" [.int w] c st =
      (.ok (.int (w * (w * 2))), { st with heap := st.heap ++ [rectFields w (w * 2)] }) := by
  refine (table_call (st2 := { st with env := [("w", .int w)], heap := st.heap ++ [rectFields w (w * 2)] }) hms rfl ?_).trans rfl
  rw [DefaultHeight.Code.«square_pair_eq»]
  have hn := rect_new_default hR w k c { st with env := [("w", .int w)] } h1
  have ha := area_call hR (st := { st with env := [("w", .int w)], heap := st.heap ++ [rectFields w (w * 2)] })
    (o := st.heap.length) (by simp) (k + 1) c h2
  simp [DefaultHeight.Code.«square_pair», DefaultHeight.«square_pair», Env.lookup, List.lookup, rubym, hn, ha]

/-- **`plain_area(w, h)`** は、渡した幅と高さの積を返す。 -/
theorem plain_area_call {ms : Methods} (hms : ms.find? "plain_area" = some DefaultHeight.«plain_area») (hR : RectClass ms)
    (w h : Int) (k : Nat) (c : Ctx) (st : St) (h2 : Fits c.mode (w * h)) :
    table ms (k + 3) "plain_area" [.int w, .int h] c st =
      (.ok (.int (w * h)), { st with heap := st.heap ++ [rectFields w h] }) := by
  refine (table_call (st2 := { st with env := [("w", .int w), ("h", .int h)], heap := st.heap ++ [rectFields w h] }) hms rfl ?_).trans rfl
  rw [DefaultHeight.Code.«plain_area_eq»]
  have hn := rect_new hR w h k c { st with env := [("w", .int w), ("h", .int h)] }
  have ha := area_call hR (st := { st with env := [("w", .int w), ("h", .int h)], heap := st.heap ++ [rectFields w h] })
    (o := st.heap.length) (by simp) (k + 1) c h2
  simp [DefaultHeight.Code.«plain_area», DefaultHeight.«plain_area», Env.lookup, List.lookup, rubym, hn, ha]

end SpinelSem.Specs.DefaultHeight
