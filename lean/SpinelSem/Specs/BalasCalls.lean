import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BalasCalls

/-!
# tests/balas_add/calls.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BalasCalls.Code.<メソッド名>`）と、
それが評価器と一致すること（`BalasCalls.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BalasCalls.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BalasCalls

open SpinelSem SpinelSem.FromRuby

/-- **tests/balas_add/calls.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BalasCalls.program =
    { stdout := "abab\n20\n", error := none }

/-- トップレベルの呼び出しの時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := [BalasCalls.«big», BalasCalls.«twice»]

/-- **トップレベルの呼び出しの仕様**（CRuby モードと Spinel モードで同じ）: `twice("ab")`・`big(5)` がそれぞれ、状態を変えずに次の値を返すこと
（値は意味論で計算したもの）。メソッドの仕様から示す。`N` は呼び出しの入れ子の深さより大きければよい。 -/
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "twice" [.str "ab"] { mode := m, fuel := k } st =
      (.ok (.str "abab"), st)) ∧
    (∀ st : St, table methods k "big" [.int 5] { mode := m, fuel := k } st =
      (.ok (.int 20), st))

/-- **呼び出しの仕様から tests/balas_add/calls.rb 全体の出力が出る**（自動で証明した。手で書くのは `CallSpecs` の証明だけ）。 -/
theorem program_output_of_calls (h : ∀ m, CallSpecs m) : ProgramOutput := by
  intro m
  obtain ⟨N, hN⟩ := h m
  refine callsProgramE_correct m [BalasCalls.«twice», BalasCalls.«big»]
    [("twice", [.str "ab"]),
      ("big", [.int 5])]
    [.str "abab", .int 20] ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  exact .cons ⟨_, fun _ _ => by cases m <;> rfl, h1⟩ <|
    .cons ⟨_, fun _ _ => by cases m <;> rfl, h2⟩ <|
    .nil

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-- `twice(s)` は `s + s` を返す（どちらのモードでも）。 -/
theorem «twice_call» (s : String) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "twice" [.str s] c st = (.ok (.str (s ++ s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } (m := BalasCalls.«twice») rfl rfl ?_ rfl
  rw [BalasCalls.Code.«twice_eq»]
  simp [rubym, BalasCalls.Code.«twice», BalasCalls.«twice», binop_int]

/-- `big(n)` は `n * 4` を返す（Spinel モードでは `n * 4` が int64 に収まるとき）。 -/
theorem «big_call» (n : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (n * 4)) (st : St) :
    table methods (k + 1) "big" [.int n] c st = (.ok (.int (n * 4)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := BalasCalls.«big») rfl rfl ?_ rfl
  rw [BalasCalls.Code.«big_eq»]
  have h4 : Fits c.mode 4 := fits_of_nonneg (by omega) (by decide)
  simp [rubym, BalasCalls.Code.«big», BalasCalls.«big», binop_int, lit_run h4, evalBinOp_mul h]

theorem call_specs (m : IntMode) : CallSpecs m := by
  refine ⟨1, fun k hk => ⟨fun st => ?_, fun st => ?_⟩⟩ <;> obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  · exact twice_call "ab" k _ st
  · exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st

theorem program_output : ProgramOutput := program_output_of_calls call_specs

end SpinelSem.Specs.BalasCalls
