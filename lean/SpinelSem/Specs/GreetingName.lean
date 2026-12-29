import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GreetingName

/-!
# tests/programs/greeting_name.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GreetingName.Code.<メソッド名>`）と、
それが評価器と一致すること（`GreetingName.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GreetingName.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GreetingName

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/greeting_name.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GreetingName.program =
      { stdout := "Hello, Ruby\nHello, Spinel\nHello, Lean!\nno implicit conversion of Blank into String\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- greeting_name.rb のメソッド表。 -/
def gnMs : Methods := GreetingName.«greet» :: (GreetingName.«Blank».toMethods ++ GreetingName.«Name».toMethods)

/-- `Name.new(s)` の値。 -/
def nameVal (s : String) : Value := .obj "Name" [("@text", .str s)]

/-- `Name#to_str` は `@text` を返す。 -/
theorem name_to_str (s : String) (k : Nat) (c : Ctx) (st : St) :
    table gnMs (k + 1) "Name#to_str" [nameVal s] c st = (.ok (.str s), st) := by
  rfl

/-- String どうしの `+`。 -/
theorem im_plus (a b : String) (k : Nat) (c : Ctx) (st : St) :
    invokeDefO (fun m => denote (table gnMs k) m.body c) (implicitM 2 (implicitSendE "+" 1)) [.str a, .str b] st = (.ok (.str (a ++ b)), st) := by
  rfl

/-- `%im` の呼び出しは `implicitO`。 -/
theorem im_eq (v : Value) (k : Nat) (c : Ctx) (st : St) :
    table gnMs (k + 1) "%im" [.sym "send", .sym "+", .str "Hello, ", v] c st =
      implicitO c.mode gnMs (fun m s => denote (table gnMs k) m.body c s) [.sym "send", .sym "+", .str "Hello, ", v] st := by
  have h1 : ∀ x, ("%im" = methodKey "Symbol" x) = False := fun x => by
    simp only [eq_iff_iff, iff_false]
    intro h
    have := congrArg (fun s => s.toList.head?) h
    simp [methodKey] at this
  simp only [table_succ]
  unfold invokeO
  simp only [show gnMs.find? "%im" = none from rfl, show blockTarget? gnMs "%im" = none from rfl, show procArgTarget? gnMs "%im" = none from rfl,
    show ("%im" = procCallName) = False by decide, show builtinEnumTarget? "%im" = none by decide, ite_false]
  rw [show objIntrospect gnMs "%im" [.sym "send", .sym "+", .str "Hello, ", v] st = none by simp [objIntrospect, Value.className, h1]]
  unfold classCallO classCallPlan
  rw [show runtimePlan? gnMs "%im" [.sym "send", .sym "+", .str "Hello, ", v] st = none by rfl,
    show objectPlan? c.mode gnMs "%im" [.sym "send", .sym "+", .str "Hello, ", v] st = none by
      simp [objectPlan?, Value.className, List.isPrefixOf]]
  rfl

/-- 受け手が組み込みの値なら、`implicitO` は `implicitCoreO`。 -/
theorem im_core (v : Value) (k : Nat) (c : Ctx) (st : St) (h : structMembersH st.heap "String" = none) :
    implicitO c.mode gnMs (fun m s => denote (table gnMs k) m.body c s) [.sym "send", .sym "+", .str "Hello, ", v] st =
      implicitCoreO gnMs (fun m => denote (table gnMs k) m.body c) "+" (.str "Hello, ") [v] st := by
  simp [implicitO, Value.className, h, Value.userObj]

/-- 引数が String なら、何も尋ねずにつなぐ。 -/
theorem core_str (s : String) (k : Nat) (c : Ctx) (st : St) (h : structMembersH st.heap "String" = none) :
      implicitCoreO gnMs (fun m => denote (table gnMs k) m.body c) "+" (.str "Hello, ") [.str s] st = (.ok (.str ("Hello, " ++ s)), st) := by
  have ha : asksAny gnMs st.heap (.str s) = false := by simp [asksAny, ownsAny, Value.userObj, Value.className, h]
  have hb : asksAny gnMs st.heap (.str "Hello, ") = false := by simp [asksAny, ownsAny, Value.userObj, Value.className, h]
  have hw : asksWithin gnMs st.heap [.str "Hello, ", .str s] = false := by simp [asksWithin, anyWithin, ha, hb]
  unfold implicitCoreO
  simp [ha, hw, Value.userObj, Value.className]
  exact im_plus "Hello, " s k c st

/-- 引数が `Name` のオブジェクトなら、`to_str` を尋ねて、返した String をつなぐ。 -/
theorem core_name (s : String) (k : Nat) (c : Ctx) (st : St) (hs : structMembersH st.heap "Name" = none) :
      implicitCoreO gnMs (fun m => denote (table gnMs (k + 1)) m.body c) "+" (.str "Hello, ") [nameVal s] st = (.ok (.str ("Hello, " ++ s)), st) := by
  have hu : (nameVal s).userObj st.heap = true := by
    simp only [nameVal, Value.userObj, userObjClass, hs]; decide +kernel
  have ha : asksAny gnMs st.heap (nameVal s) = true := by
    unfold asksAny ownsAny; rw [hu]; rfl
  have h1 : asksOne gnMs st.heap "to_str" (nameVal s) = true := by
    unfold asksOne ownsAny; rw [hu]; rfl
  have ht : implicitConvO gnMs (fun m => denote (table gnMs (k + 1)) m.body c) 's' false (nameVal s) st = (.ok (.str s), st) := by
    simp only [implicitConvO, implicitKind, implicitTryO, h1]
    rfl
  unfold implicitCoreO
  simp [ha, Value.className, show implicitKeeps "String" "+" = false by decide +kernel, show respondsTo gnMs st.heap (.str "Hello, ") "+" = some true by rfl, show implicitForm? "String" "+" 1 = some (['s'], false) by decide +kernel, show ("+" ∈ implicitEqual) = False by decide +kernel, implicitArgsO, ht,
    show implicitIdle st.heap "+" (.str "Hello, ") = false from rfl, show implicitMutates "+" = false by decide +kernel,
    show implicitTaken 's' (.str s) = true from rfl, implicitKeptO]
  exact im_plus "Hello, " s (k + 1) c st

/-- `who` が String なら、`greet(who)` は `"Hello, " + who`。 -/
theorem greet_str (s : String) (k : Nat) (c : Ctx) (st : St) (h : structMembersH st.heap "String" = none) :
    table gnMs (k + 2) "greet" [.str s] c st = (.ok (.str ("Hello, " ++ s)), st) := by
  refine table_call_pure { st with env := [("who", .str s)] } (m := GreetingName.«greet») rfl rfl ?_ rfl
  rw [GreetingName.Code.«greet_eq»]
  let st' : St := { st with env := [("who", .str s)] }
  exact (im_eq (.str s) k c st').trans ((im_core (.str s) k c st' h).trans (core_str s k c st' h))

/-- `who` が `Name` のオブジェクトなら、`greet(who)` は `Name#to_str` を呼び、返した String をつなぐ。 -/
theorem greet_name (s : String) (k : Nat) (c : Ctx) (st : St) (h : structMembersH st.heap "String" = none)
    (hs : structMembersH st.heap "Name" = none) :
    table gnMs (k + 3) "greet" [nameVal s] c st = (.ok (.str ("Hello, " ++ s)), st) := by
  refine table_call_pure { st with env := [("who", nameVal s)] } (m := GreetingName.«greet») rfl rfl ?_ rfl
  rw [GreetingName.Code.«greet_eq»]
  let st' : St := { st with env := [("who", nameVal s)] }
  exact (im_eq (nameVal s) (k + 1) c st').trans ((im_core (nameVal s) (k + 1) c st' h).trans (core_name s k c st' hs))

end SpinelSem.Specs.GreetingName
