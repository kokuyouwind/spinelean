import SpinelSem.SpecSupport
import SpinelSem.ExcLemmas
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.WithdrawShortage

/-!
# tests/programs/withdraw_shortage.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WithdrawShortage.Code.<メソッド名>`）と、
それが評価器と一致すること（`WithdrawShortage.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WithdrawShortage.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WithdrawShortage

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/withdraw_shortage.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WithdrawShortage.program =
      { stdout := "7\n0\n7\nShortage: short by 4\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値を持つ例外クラス

`class Shortage < StandardError` は initialize と `@lack` を持つ。読む前の書き換え（`harness/source_rewrite_errors.rb`、
docs/decisions/2026-12-24-implicit-conversions.md）は、これを本体のない例外クラス `Shortage` と、値を持つクラス
`Shortage__sr_error` に分け、`raise Shortage.new(d)` は `@lack = d` を持つ例外を投げる形にする。
捕まえた側の `e.lack` が、投げたときの不足の額そのものになることを、すべての整数について示す。

- `withdraw_ok`・`withdraw_shortage`: 足りれば残高、足りなければ `Shortage`（メッセージは "short by 不足額"）
- `need_spec`: `need(b, a)` は `max(a - b, 0)`

前提: Spinel モードでは引き算が int64 に収まる（`Fits`）。ヒープは、クラスの定義がすんだ直後の `classes`。
-/

/-- `Shortage__sr_error` を定義する前のメソッド表（後に定義したものが先頭）。 -/
abbrev base : Methods :=
  [WithdrawShortage.«__sr_error_of_lack», WithdrawShortage.«__sr_error_body», WithdrawShortage.«__sr_error_with»] ++
    WithdrawShortage.«Exception__sr_error».toMethods ++ [{ name := excMarker "Shortage", params := [], body := .nil }]

/-- `Shortage__sr_error` のメソッド。後半は `Exception__sr_error` から継承したもの。 -/
abbrev own : Methods :=
  WithdrawShortage.«Shortage__sr_error».toMethods ++ WithdrawShortage.«Exception__sr_error».members.reverse.map (ClassMember.toMethod "Shortage__sr_error")

/-- 定義が全部すんだ後のメソッド表。 -/
def methods : Methods := [WithdrawShortage.«need», WithdrawShortage.«withdraw»] ++ own ++ base

/-- `own` は、意味論がクラスの定義を実行したときに足すメソッドそのもの。 -/
theorem own_eq : WithdrawShortage.«Shortage__sr_error».methodsIn base = own := by kernel_rfl

/-- クラスの定義がすんだ後のヒープ（クラスの継承の印）。 -/
def classes : Heap := [.cls "Shortage" "StandardError", .cls "Shortage__sr_error" "Exception__sr_error"]

/-- 不足が d の例外のメッセージ（`"short by #{d}"`）。 -/
def text (d : Int) : String := interpStr [.str "short by ", .int d]

/-- メッセージの形。 -/
theorem text_eq (d : Int) : text d = "short by " ++ toString d := by
  simp [text, rubym]

/-- 不足が d の例外が持つ値（`Shortage__sr_error` のオブジェクト）。 -/
def state (d : Int) : Value := .obj "Shortage__sr_error" [("@lack", .int d), ("@__sr_error_text", .str (text d))]

/-- `Shortage.new(d)` の持つ値は、`@lack` が d。 -/
theorem new_state (d : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 2)) "Shortage__sr_error" [.int d] c st = (.ok (state d), st) := by
  refine newObj_of_body' (m := WithdrawShortage.Shortage__sr_error.«initialize») rfl rfl rfl ⟨_, _, rfl, ?_, rfl, rfl⟩ rfl
  simp [text, rubym, ctorKey, ClassMember.toMethod, WithdrawShortage.Exception__sr_error.«initialize», WithdrawShortage.Shortage__sr_error.«initialize», Env.put]

/-- 投げる例外。3つ目の成分（Ruby の `cause` の場所）に、持つ値が入る。 -/
def shortage (d : Int) : Value := .exc "Shortage" (text d) (excMark (state d) true .nil)

section
variable (d : Int) (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env)

/-- 持つ値の文面を、例外を作るときの引数（Symbol）にする。 -/
theorem text_sym :
    dispatch (table methods (k + 3)) (state d) "__sr_error_text" [] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.sym (text d)), { env := env, out := out, heap := classes, frames := fr }) := by
  have h : interpStr [.str (text d)] = text d := by simp [rubym]
  refine Eq.trans (b := ((.ok (.sym (interpStr [.str (text d)])), { env := env, out := out, heap := classes, frames := fr }) : Outcome Value)) rfl ?_
  rw [h]

/-- 作った例外に、持つ値を入れる。 -/
theorem error_with :
    table methods (k + 2) "__sr_error_with" [.exc "Shortage" (text d) .nil, state d] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (shortage d), { env := env, out := out, heap := classes, frames := fr }) := rfl

end

/-- 持つ値から、投げる例外を作る。 -/
theorem to_error (d : Int) (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env) :
    dispatch (table methods (k + 4)) (state d) "__sr_error" [] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (shortage d), { env := env, out := out, heap := classes, frames := fr }) := by
  change table methods (k + 4) "Shortage__sr_error#__sr_error" [state d] c { env := env, out := out, heap := classes, frames := fr } = _
  refine table_call_pure { env := [(selfKey, state d)], out := out, heap := classes, frames := fr }
    (m := ClassMember.toMethod "Shortage__sr_error" (.defn WithdrawShortage.Shortage__sr_error.«__sr_error»)) rfl rfl ?_ rfl rfl
  change denote _ WithdrawShortage.Shortage__sr_error.«__sr_error».body c { env := [(selfKey, state d)], out := out, heap := classes, frames := fr } = _
  rw [WithdrawShortage.Code.Shortage__sr_error.«__sr_error_eq»]
  change bindO (bindO (dispatch (table methods (k + 3)) (state d) "__sr_error_text" [] c { env := [(selfKey, state d)], out := out, heap := classes, frames := fr })
    (fun t => dispatch (table methods (k + 3)) .nil "%conv" [.str "%class_new", classVal "Shortage", t] c))
    (fun e => table methods (k + 3) "__sr_error_with" [e, state d] c) = _
  rw [text_sym]
  exact error_with d (k + 1) c _ out fr

/-- 捕まえた例外の `e.lack` は、投げたときの不足。 -/
theorem lack_of (d : Int) (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env) :
    (do dispatch (table methods (k + 4)) (← table methods (k + 4) "__sr_error_of_lack" [shortage d]) "lack" [] : RubyM Value) c
        { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.int d), { env := env, out := out, heap := classes, frames := fr }) := by
  rfl

/-- **足りるとき、`withdraw(b, a)` は残高 b - a**。 -/
theorem withdraw_ok {b a : Int} (h : a ≤ b) (k : Nat) (c : Ctx) (st : St) (hf : Fits c.mode (b - a)) :
    table methods (k + 1) "withdraw" [.int b, .int a] c st = (.ok (.int (b - a)), st) := by
  refine table_call_pure { st with env := [("balance", .int b), ("amount", .int a)] } (m := WithdrawShortage.«withdraw») rfl rfl ?_ rfl rfl
  rw [WithdrawShortage.Code.«withdraw_eq»]
  change WithdrawShortage.Code.«withdraw» _ c { st with env := [("balance", .int b), ("amount", .int a)] } = _
  simp [WithdrawShortage.Code.«withdraw», rubym, evalBinOp_gt, evalBinOp_sub hf, Int.not_lt.mpr h]

/-- **足りないとき、`withdraw(b, a)` は不足 a - b を持つ `Shortage` を投げる**。 -/
theorem withdraw_shortage {b a : Int} (h : b < a) (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env)
    (hf : Fits c.mode (a - b)) :
    table methods (k + 5) "withdraw" [.int b, .int a] c { env := env, out := out, heap := classes, frames := fr } =
      (.error (.exc "Shortage" (text (a - b)) (excMark (state (a - b)) true .nil)),
        { env := env, out := out, heap := classes, frames := fr }) := by
  refine (table_call_error (st2 := { env := [("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr })
    (m := WithdrawShortage.«withdraw») rfl rfl ?_).trans rfl
  rw [WithdrawShortage.Code.«withdraw_eq»]
  change WithdrawShortage.Code.«withdraw» _ c { env := [("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr } = _
  simp [WithdrawShortage.Code.«withdraw», rubym, evalBinOp_gt, evalBinOp_sub hf, h, new_state, to_error]
  rfl

/-- **`need(b, a)` は、足りない額 `max(a - b, 0)`**。例外が運んだ `@lack` をそのまま返す。 -/
theorem need_spec (b a : Int) (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env)
    (hf : Fits c.mode (b - a)) (hf' : Fits c.mode (a - b)) :
    table methods (k + 6) "need" [.int b, .int a] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.int (max (a - b) 0)), { env := env, out := out, heap := classes, frames := fr }) := by
  by_cases h : a ≤ b
  · rw [show max (a - b) 0 = 0 by omega]
    refine table_call_pure { env := [("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr }
      (m := WithdrawShortage.«need») rfl rfl ?_ rfl rfl
    rw [WithdrawShortage.Code.«need_eq»]
    refine rescueM_ok ?_
    change bindO (table methods (k + 5) "withdraw" [.int b, .int a] c _) _ = _
    rw [withdraw_ok h (k + 4) c _ hf]
    simp [rubym]
    rfl
  · rw [show max (a - b) 0 = a - b by omega]
    refine table_call_pure { env := [("e", shortage (a - b)), ("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr }
      (m := WithdrawShortage.«need») rfl rfl ?_ rfl rfl
    rw [WithdrawShortage.Code.«need_eq»]
    refine (rescueM_caught_var (cls := "Shortage") (msg := text (a - b)) (x := "e") (i := 0)
      (rv := excMark (state (a - b)) true .nil)
      (s := { env := [("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr }) ?_ rfl (by simp)).trans ?_
    · change bindO (table methods (k + 5) "withdraw" [.int b, .int a] c _) _ = _
      rw [show ({ env := WithdrawShortage.«need».params.zip [.int b, .int a], out := out, heap := classes, frames := fr } : St) =
        { env := [("balance", .int b), ("amount", .int a)], out := out, heap := classes, frames := fr } from rfl,
        withdraw_shortage (by omega) k c _ _ _ hf']
      rfl
    · change (do dispatch (table methods (k + 5)) (← table methods (k + 5) "__sr_error_of_lack" [← var "e"]) "lack" [] : RubyM Value) c _ = _
      exact lack_of (a - b) (k + 1) c [("e", shortage (a - b)), ("balance", .int b), ("amount", .int a)] out fr

end SpinelSem.Specs.WithdrawShortage
