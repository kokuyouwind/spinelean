import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TextLimit
import SpinelSem.ComparableLemmas
import SpinelSem.KernelRfl

/-!
# tests/programs/text_limit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output_cruby`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TextLimit.Code.<メソッド名>`）と、
それが評価器と一致すること（`TextLimit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TextLimit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TextLimit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/text_limit.rb 全体の出力**（CRuby モード） -/
theorem program_output_cruby :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel TextLimit.program =
      { stdout := "true\nfalse\nfalse\n", error := none } :=
  program_output_of_run (F := 100) (by run_output) (by simp)

-- Spinel モードでは意味論の対象外なので、全体の出力の定理は CRuby モードだけ（String#<=> with an object that defines <=> but not to_str (Spinel mode)）

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `Limit.new(n)` の値。 -/
def limitVal (n : Int) : Value := .obj "Limit" [("@size", .int n)]

abbrev methods : Methods := TextLimit.«over?» :: TextLimit.«Limit».toMethods

theorem size_call (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "Limit#size" [limitVal n] c st = (.ok (.int n), st) := by
  refine table_call_pure { st with env := [(selfKey, limitVal n)] } (m := ClassMember.toMethod "Limit" (.reader "size")) rfl rfl ?_ rfl
  simp [ClassMember.toMethod, denote, rubym, ivar, ivarO, curRef, curFields, limitVal, List.lookup, selfKey, ctorKey, evalIvar, liftE, Env.lookup]

/-- `limit <=> text` は、上限と文字の数を比べる。 -/
theorem cmp_call (n : Int) (s : String) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "Limit#<=>" [limitVal n, .str s] c st = (.ok (.int (cmpI n s.length)), st) := by
  refine table_call_pure { st with env := [(selfKey, limitVal n), ("other", .str s)] }
    (m := ClassMember.toMethod "Limit" (.defn TextLimit.Limit.«<=>»)) rfl rfl ?_ rfl
  show denote (table methods (k + 1)) TextLimit.Limit.«<=>».body c { st with env := [(selfKey, limitVal n), ("other", .str s)] } = _
  rw [TextLimit.Code.Limit.«<=>_eq»]
  have hs : ∀ S : St, dispatch (table methods (k + 1)) (limitVal n) "size" [] c S = (.ok (.int n), S) := fun S => by
    rw [limitVal, dispatch_obj _ _ _ (by simp) _]; exact size_call n k c S
  have ht : ∀ S : St, dispatch (table methods (k + 1)) (.str s) "size" [] c S = (.ok (.int s.length), S) := fun S => by
    simp [dispatch, dispatchO, primSendO, Value.className, isBuiltinMethod, builtinMethodNames, evalSend, liftE, strArrNames,
      show evalSendMore c.mode (.str s) "size" [] = .ok (.int s.length) from rfl]
  simp [TextLimit.Code.Limit.«<=>», rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, hs, ht,
    dispatch_cmp_prim _ (.int n) (.int _) rfl, spaceship_int]

/-- `Limit` は `to_str` を持たない。 -/
theorem no_to_str (n : Int) (k : Nat) (c : Ctx) (m : IntMode) (st : St) :
    convCallO m (fun g ws s => table methods (k + 1) g ws c s) "Limit" "to_str" (limitVal n) st = none := by
  have hc : classValOf? (limitVal n) = none := rfl
  have h2 : objIntrospect methods "Limit#to_str" [limitVal n] st = none := by
    simp [objIntrospect, limitVal, Value.className, methodKey, digOn, classValOf?, respondsCall?, objEqual?]
  have h3 : missingCall c.mode methods "Limit#to_str" [limitVal n] st.heap = missingMethod c.mode "Limit#to_str" := by
    have hd : ("Limit#to_str".drop ("Limit".length + 1)).toString = "to_str" := by decide
    have e1 : "to_str".endsWith "&proc" = false := String.Slice.endsWith_string_eq_false_iff.mpr (by rw [String.copy_toSlice]; decide)
    have e2 : "to_str".endsWith "&" = false := String.Slice.endsWith_string_eq_false_iff.mpr (by rw [String.copy_toSlice]; decide)
    have ht : topReservedNames.contains "to_str" = true := by decide
    simp only [missingCall, limitVal, Value.className, hd, e1, e2, absentErr?, ht, absentMatchErr?, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · simp
    · rfl
  have h4 : classCallPlan c.mode methods "Limit#to_str" [limitVal n] st = .done (.error (missingMethod c.mode "Limit#to_str"), st) := by
    unfold classCallPlan
    simp only [h3, show (!"Class#".toList.isPrefixOf "Limit#to_str".toList) = true from by decide, ite_true]
    simp [limitVal, Value.className]
  have h : table methods (k + 1) "Limit#to_str" [limitVal n] c st = (.error (missingMethod c.mode "Limit#to_str"), st) := by
    rw [table_succ]
    have h1 : methods.find? "Limit#to_str" = none := by decide
    simp only [invokeO, h1, show blockTarget? methods "Limit#to_str" = none from by with_unfolding_all rfl, show procArgTarget? methods "Limit#to_str" = none from by with_unfolding_all rfl,
      show builtinEnumTarget? "Limit#to_str" = none from by kernel_rfl, show ¬ ("Limit#to_str" = procCallName) from by decide, ite_false, h2, classCallO, h4]
  simp only [convCallO, show methodKey "Limit" "to_str" = "Limit#to_str" from rfl, h]
  have hm : ∃ w, ∀ m, missingMethod m "Limit#to_str" = .outOfModel w := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ := hm
  simp [hw]

/-- **`over?(text, limit)` は、文字の数が上限を超えるときだけ真**（CRuby モード。どの文字列と上限でも。状態は変えない）。
中の `text <=> limit` は `limit <=> text` を呼び、符号を逆にする。Spinel は、`text` と `limit` の型が文面から決まらないと呼ばずに nil を
返すので、Spinel モードでは対象外になる。 -/
theorem over_call (s : String) (n : Int) (k : Nat) (c : Ctx) (st : St) (hm : c.mode = .cruby) :
    table methods (k + 3) "over?" [.str s, limitVal n] c st = (.ok (.bool (decide (n < s.length))), st) := by
  refine table_call_pure { st with env := [("text", .str s), ("limit", limitVal n)] } (m := TextLimit.«over?») rfl rfl ?_ rfl
  show denote (table methods (k + 2)) TextLimit.«over?».body c { st with env := [("text", .str s), ("limit", limitVal n)] } = _
  rw [TextLimit.Code.«over?_eq»]
  have hd : ∀ S : St, dispatch (table methods (k + 2)) (.str s) "<=>" [limitVal n] c S =
      (.ok (.int (if cmpI n s.length < 0 then 1 else if cmpI n s.length = 0 then 0 else -1)), S) := fun S => by
    rw [dispatch_cmp _ (.str s) (limitVal n) rfl (by simp [strArgRefs, limitVal])]
    have hu : convUserObj (limitVal n) = some "Limit" := by simp [convUserObj, limitVal]; decide
    simp only [hu, strCmpO, no_to_str, hm, strCmpRevO, Bool.false_eq_true, false_and, ite_false, show methodKey "Limit" "<=>" = "Limit#<=>" from rfl, cmp_call]
  simp [TextLimit.Code.«over?», rubym, var, Env.lookup, List.lookup, hd]
  unfold cmpI
  by_cases h1 : n < s.length <;> by_cases h2 : n = s.length <;> simp [h1, h2]

end SpinelSem.Specs.TextLimit
