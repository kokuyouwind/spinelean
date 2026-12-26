import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArgumentErrors
import SpinelSem.ErrinfoLemmas
import SpinelSem.KernelRfl
import SpinelSem.StrEditLemmas

/-!
# tests/programs/argument_errors.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArgumentErrors.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArgumentErrors.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArgumentErrors.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArgumentErrors

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/argument_errors.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArgumentErrors.program =
      { stdout := "5\n0\n0\nTypeError: no implicit conversion of Integer into String\nTypeError: no implicit conversion of nil into String\nTypeError: no implicit conversion of Symbol into Integer\nArgumentError: wrong number of arguments (given 0, expected 1..2)\nTypeError: not an integer\nTypeError: not an integer\nTypeError: no implicit conversion of String into Integer\nArgumentError: invalid range \"c-a\" in string transliteration\n\"unhandled exception\"\n\"StandardError\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 型の合わない引数を rescue で受ける

`letters_in(text, set)` は、`set` が String なら `text.count(set)`、String に変換できない値なら TypeError を受けて 0 を返す。
どちらも `text` のすべての値について示す。TypeError になることは、固定した CRuby から作った表（`ArgErrorData.lean`）を引いて決まる。
-/

/-- プログラムの2つの `def` を順に評価した後のメソッド表。 -/
def methods : Methods := [ArgumentErrors.«report», ArgumentErrors.«letters_in»]

/-- `to_str` を持たない値（数・nil・true・false・Symbol・端が Integer の Range）。 -/
inductive NotText : Value → Prop
  | nil : NotText .nil
  | bool (b : Bool) : NotText (.bool b)
  | int (n : Int) : NotText (.int n)
  | float (x : Float.Model) : NotText (.float x)
  | sym (t : String) : NotText (.sym t)
  | range (a b : Int) (x : Bool) : NotText (.range a b x)

/-- 引数の表では、String に変換できない値を渡した `String#count` は TypeError。 -/
theorem count_argErr {v : Value} (hv : NotText v) : ∃ msg, argErr? "String" "count" [v] = some (.exc "TypeError" msg) := by
  have h1 : argCountErr? "String" "count" 1 = none := by kernel_rfl
  simp only [argErr?, List.length, h1]
  cases hv with
  | nil => exact ⟨"no implicit conversion of nil into String", rfl⟩
  | bool b =>
    cases b
    · exact ⟨"no implicit conversion of false into String", rfl⟩
    · exact ⟨"no implicit conversion of true into String", rfl⟩
  | int n => exact ⟨"no implicit conversion of Integer into String", rfl⟩
  | float x => exact ⟨"no implicit conversion of Float into String", rfl⟩
  | sym t => exact ⟨"no implicit conversion of Symbol into String", rfl⟩
  | range a b x => exact ⟨"no implicit conversion of Range into String", rfl⟩

/-- String に変換できない値を渡した `count` は TypeError。 -/
theorem count_other (m : IntMode) (s : String) {v : Value} (hv : NotText v) :
    ∃ msg, evalSend m (.str s) "count" [v] = .error (.exc "TypeError" msg) := by
  obtain ⟨msg, h⟩ := count_argErr hv
  refine ⟨msg, ?_⟩
  have hl : coreLacks "String" "count" = false := by kernel_rfl
  have hm : strValMut (.str s) "count" = false := rfl
  have ha : absentMatchErr? (.str s) "count" = none := rfl
  cases hv <;> simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, strArgChars?, evalUnary, strIdxE,
    coreEdgeE, coreMissE, strDelArgs, argRecv, Value.className, hl, hm, ha, h]

/-- **`letters_in(text, v)`**（`v` が String に変換できない値）は、TypeError を受けて 0 を返し、状態を変えない。 -/
theorem letters_in_other (s : String) {v : Value} (hv : NotText v) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "letters_in" [.str s, v] c st = (.ok (.int 0), st) := by
  refine table_call_pure { st with env := [("text", .str s), ("set", v)] } (m := ArgumentErrors.«letters_in») rfl rfl ?_ rfl
  rw [ArgumentErrors.Code.«letters_in_eq»]
  obtain ⟨msg, h⟩ := count_other c.mode s hv
  have hr : strArgRefs "count" [v] = false := by cases hv <;> rfl
  simp [rubym, ArgumentErrors.Code.«letters_in», ArgumentErrors.«letters_in», Env.lookup, List.lookup, rescueM, dispatch_str _ _ _ _ (hr := hr), h, liftE]
  have hc := classAncestorsH_reserved st.heap "TypeError" "TypeError" (by decide) (by decide)
  simp only [rescueO, rescueSelect, RescueArm.catches, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.any_cons, hc,
    Bool.true_or, ite_true]
  simp [pickM, lit, evalLit_eq, liftE]

/-- **`letters_in(text, set)`**（`set` が逆斜線のない文字の集合）は、`text` の中で集合に入る文字の数を返し、状態を変えない。 -/
theorem letters_in_text (s t : String) (ss : List (Bool × List Char)) (hb : '\\' ∉ t.toList)
    (hp : parseSels [t.toList] = .ok ss) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "letters_in" [.str s, .str t] c st =
      (.ok (.int (s.toList.filter (selsMem ss)).length), st) := by
  refine table_call_pure { st with env := [("text", .str s), ("set", .str t)] } (m := ArgumentErrors.«letters_in») rfl rfl ?_ rfl
  rw [ArgumentErrors.Code.«letters_in_eq»]
  simp [rubym, ArgumentErrors.Code.«letters_in», ArgumentErrors.«letters_in», Env.lookup, List.lookup, rescueM, evalSend_str_count_utf8 s t ss hb hp, liftE]
  rfl

end SpinelSem.Specs.ArgumentErrors
