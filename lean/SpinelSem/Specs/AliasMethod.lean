import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AliasMethod

/-!
# tests/programs/alias_method.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AliasMethod.Code.<メソッド名>`）と、
それが評価器と一致すること（`AliasMethod.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AliasMethod.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AliasMethod

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/alias_method.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AliasMethod.program =
      { stdout := "120\n6\n6\n6\n42\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-! ### fact と、それを `alias factorial fact` で写した factorial -/

/-- 階乗（仕様）。 -/
def factSpec : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factSpec n

/-- `alias factorial fact` の読み替えは、fact の本体をそのまま写す（名前だけが違う）。 -/
theorem factorial_body : AliasMethod.«factorial».body = AliasMethod.«fact».body := rfl

/-- 本体が `n <= 1 ? 1 : n * fact(n - 1)` のメソッドは、fact がメソッド表で `fact_call` を満たすなら、
CRuby モードで `factSpec n` を返し、状態を変えない。fact 自身と、写した factorial の両方に使う。 -/
theorem fact_body_call (ms : Methods) (name : String) (md : MethodDef) (hf : ms.find? name = some md)
    (hb : md.body = AliasMethod.«fact».body) (hp : md.params = ["n"]) (n : Nat) (k : Nat)
    (c : Ctx) (hc : c.mode = .cruby) (st : St)
    (ih : ∀ j < n, ∀ st' : St, table ms k "fact" [.int j] c st' = (.ok (.int (factSpec j)), st'))
    (hrs : md.rest = none := by no_rest) :
    table ms (k + 1) name [.int n] c st = (.ok (.int (factSpec n)), st) := by
  have hf' : ∀ z : Int, Fits c.mode z := fun z => by rw [hc]; exact fits_cruby z
  refine table_call_pure { st with env := [("n", .int n)] } (m := md) hf (by rw [hp]; rfl) ?_ rfl
    (hp := by rw [hb]; no_proc_ret)
  rw [hb, hp, AliasMethod.Code.«fact_eq»]
  simp only [AliasMethod.Code.«fact», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    bindO_ok, lit_run (hf' 1), binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_le, liftE_ok, truthy_bool, beq_self_eq_true]
  by_cases h1 : n ≤ 1
  · have : factSpec n = 1 := by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    have h1' : (n : Int) ≤ 1 := by omega
    simp [h1', this, lit_run (hf' 1)]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have e1 : ((j + 1 : Nat) : Int) - 1 = ((j : Nat) : Int) := by omega
    simp only [show ¬ ((j + 1 : Nat) : Int) ≤ 1 by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, lit_run (hf' 1),
      binop_int, binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_sub (hf' _), liftE_ok, e1, ih j (by omega), evalBinOp_mul (hf' _)]
    simp [factSpec]

/-- **fact の仕様**（CRuby モード）: `fact(n)` は `factSpec n`（n の階乗）を返し、状態を変えない。 -/
theorem fact_call (ms : Methods) (hf : ms.find? "fact" = some AliasMethod.«fact») (n : Nat) (k : Nat) (hk : n + 1 ≤ k)
    (c : Ctx) (hc : c.mode = .cruby) (st : St) :
    table ms k "fact" [.int n] c st = (.ok (.int (factSpec n)), st) := by
  induction n using Nat.strongRecOn generalizing k st with
  | ind n ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact fact_body_call ms "fact" _ hf rfl rfl n k c hc st fun j hj st' => ih j hj k (by omega) st'

/-- **factorial の仕様**（CRuby モード）: `alias factorial fact` で写した `factorial(n)` も、fact と同じ
`factSpec n` を返し、状態を変えない。本体の中の再帰はメソッド表の fact を呼ぶ。 -/
theorem factorial_call (ms : Methods) (hf : ms.find? "factorial" = some AliasMethod.«factorial»)
    (hf' : ms.find? "fact" = some AliasMethod.«fact») (n : Nat) (k : Nat) (hk : n + 1 ≤ k)
    (c : Ctx) (hc : c.mode = .cruby) (st : St) :
    table ms k "factorial" [.int n] c st = (.ok (.int (factSpec n)), st) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact fact_body_call ms "factorial" _ hf factorial_body rfl n k c hc st
    fun j hj st' => fact_call ms hf' j k (by omega) c hc st'

/-- トップレベルの `factorial(5)` の値（`program_output` の出力の 120）を、仕様から読む。 -/
example (c : Ctx) (hc : c.mode = .cruby) (st : St) (k : Nat) (hk : 6 ≤ k) :
    table [AliasMethod.«factorial», AliasMethod.«fact»] k "factorial" [.int 5] c st = (.ok (.int 120), st) :=
  factorial_call _ rfl rfl 5 k hk c hc st

end SpinelSem.Specs.AliasMethod
