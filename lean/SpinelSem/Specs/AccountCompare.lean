import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AccountCompare
import SpinelSem.ClassValueLemmas
import SpinelSem.HashEachRaiseLemmas
import SpinelSem.RestLemmas

/-!
# tests/programs/account_compare.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AccountCompare.Code.<メソッド名>`）と、
それが評価器と一致すること（`AccountCompare.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AccountCompare.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AccountCompare

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/account_compare.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AccountCompare.program =
      { stdout := "true\nfalse\nprotected method 'balance' called for an instance of Account\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 同じクラスのオブジェクトにだけ見せる `protected`

`protected` の `balance` は、読む前の書き換え（`harness/source_rewrite_visibility.rb`、docs/decisions/2026-12-24-visibility.md）で
ふつうの読み出しになり、クラスの外からの呼び出しは、受け手が `Account` なら NoMethodError を起こす式になる。

- `richer_call`: `a.richer?(b)` は、残高の大小と同じ
- `richer_irrefl`・`richer_asymm`: 自分より豊かではなく、互いに豊かになることもない
- `peek_call`: `Visitor` は、どの `Account` の残高も読めない。残高の値によらず、同じ NoMethodError になる
-/

/-- 残高 `b` の口座。 -/
abbrev account (b : Int) : Value := .obj "Account" [("@balance", .int b)]
/-- 2つのクラスの後のメソッド表。 -/
abbrev methods : Methods := AccountCompare.«Visitor».methodsIn (AccountCompare.«Account».methodsIn []) ++ AccountCompare.«Account».methodsIn []

/-- 同じ `Account` の中からは `balance` が読める。 -/
theorem balance_call (b : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table methods (k + 1)) (account b) "balance" [] c st = (.ok (.int b), st) :=
  dispatch_reader (by simp) (by kernel_rfl)

/-- **`Account.new(a).richer?(Account.new(b))` は `b < a`**。出力も、前からあるオブジェクトも変えない。 -/
theorem richer_call (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "Account" "richer?") [account a, account b] c st = (.ok (.bool (decide (b < a))), st) := by
  refine table_call_pure { st with env := [(selfKey, account a), ("other", account b)] }
    (m := ClassMember.toMethod "Account" (.defn AccountCompare.Account.«richer?»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) AccountCompare.Account.«richer?».body c { st with env := [(selfKey, account a), ("other", account b)] } = _
  rw [AccountCompare.Code.Account.«richer?_eq»]
  simp [AccountCompare.Code.Account.«richer?», rubym, selfVal, evalSelf, selfKey, Env.lookup, List.lookup, balance_call, evalBinOp, intBinOp, liftE]

/-- **自分より豊かではない**。 -/
theorem richer_irrefl (a : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "Account" "richer?") [account a, account a] c st = (.ok (.bool false), st) := by
  simp [richer_call]

/-- **`a` が `b` より豊かなら、`b` は `a` より豊かではない**。 -/
theorem richer_asymm {a b : Int} {k : Nat} {c : Ctx} {st : St}
    (h : table methods (k + 2) (methodKey "Account" "richer?") [account a, account b] c st = (.ok (.bool true), st)) :
    table methods (k + 2) (methodKey "Account" "richer?") [account b, account a] c st = (.ok (.bool false), st) := by
  simp [richer_call] at h ⊢
  omega

/-- `Account` のオブジェクトの `class` は `Account`。 -/
theorem account_class (H : Heap) (b : Int) : valueClass? H (account b) = some "Account" := by
  have hb : builtinClassNames.contains "Account" = false := by decide +kernel
  have hr : reservedClassNames.contains "Account" = false := by decide +kernel
  have hp : ("Account".startsWith "%") = false := by decide +kernel
  cases hs : structMembersH H "Account" <;> simp_all [valueClass?, valueClass?.plain, userObjClass]

/-- `Account` のオブジェクトの `is_a?(Account)` は true。 -/
theorem account_isA (H : Heap) (b : Int) : isAVH H (account b) "Account" = true := by
  have hr : reservedClassNames.contains "Account" = false := by decide +kernel
  have he : isExcClass "Account" = false := by decide +kernel
  have hc : (classAncestors "Account") = "Account" :: (classAncestors "Account").tail := by decide +kernel
  have h : ∀ n, ∃ r, ancestorsH H n "Account" = "Account" :: r := by
    intro n
    cases n with
    | zero => exact ⟨_, hc⟩
    | succ n =>
      simp only [ancestorsH, hr, he, Bool.or_self, Bool.false_eq_true, ite_false]
      split <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | (rw [hc]; exact ⟨_, rfl⟩)
  obtain ⟨r, h⟩ := h H.length
  simp only [isAVH, classAncestorsH, Value.className, h, hr, Bool.false_and, Bool.false_eq_true, ite_false]
  simp

/-- 何も継承・include していない `Visitor` のオブジェクトの `is_a?(Account)` は false。 -/
theorem visitor_isA (H : Heap) (hp : userParent H "Visitor" = none) (hi : includedH H "Visitor" = []) :
    isAVH H (.obj "Visitor" []) "Account" = false := by
  have ha : reservedClassNames.contains "Account" = false := by decide +kernel
  have hr : reservedClassNames.contains "Visitor" = false := by decide +kernel
  have he : isExcClass "Visitor" = false := by decide +kernel
  have hc : (classAncestors "Visitor").contains "Account" = false := by decide +kernel
  have h : ∀ n, ancestorsH H n "Visitor" = classAncestors "Visitor" := by
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [ancestorsH, hr, he, hp, hi, withIncl_nil, Bool.or_self, Bool.false_eq_true, ite_false]
  simp only [isAVH, ha, classAncestorsH, Value.className, h, hc, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **`Visitor` は、どの `Account` の残高も読めない**。`peek` はいつも同じ NoMethodError で、残高 `b` は結果に現れない。
前提は、このファイルのとおり `Visitor` が何も継承・include していないこと。 -/
theorem peek_call (b : Int) (k : Nat) (c : Ctx) (st : St) 
    (hp : userParent st.heap "Visitor" = none) (hi : includedH st.heap "Visitor" = []) :
    ∃ st', table methods (k + 1) (methodKey "Visitor" "peek") [.obj "Visitor" [], account b] c st =
      (.error (.exc "NoMethodError" "protected method 'balance' called for an instance of Account"), st') ∧ st'.out = st.out := by
  let S : St := { st with env := [(selfKey, .obj "Visitor" []), ("account", account b)] }
  refine ⟨_, table_call_error (st2 := { S with env := S.env.set "__sr_1" (account b) })
    (m := ClassMember.toMethod "Visitor" (.defn AccountCompare.Visitor.«peek»)) (by kernel_rfl) rfl ?_, rfl⟩
  show denote (table methods k) AccountCompare.Visitor.«peek».body c S = _
  rw [AccountCompare.Code.Visitor.«peek_eq»]
  have hc := dispatchO_class c.mode (fun g ws s => table methods k g ws c s) { S with env := S.env.set "__sr_1" (account b) }
    (v := account b) (c := "Account") (account_class _ b)
  simp [S, selfKey, Env.set] at hc
  simp [AccountCompare.Code.Visitor.«peek», S, rubym, isAM_run, selfVal, evalSelf, selfKey, ctorKey, Env.lookup, Env.set, List.lookup, visitor_isA _ hp hi, account_isA, dispatch, hc, liftE]
  rfl

end SpinelSem.Specs.AccountCompare
