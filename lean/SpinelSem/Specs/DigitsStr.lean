import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DigitsStr
import SpinelSem.StringLemmas

/-!
# tests/programs/digits_str.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DigitsStr.Code.<メソッド名>`）と、
それが評価器と一致すること（`DigitsStr.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DigitsStr.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DigitsStr

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/digits_str.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DigitsStr.program =
      { stdout := "0\n7\n1203\n9223372036854775807\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階2: String を使う Ruby のプログラムの定理

`tests/programs/fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb` を Ruby のまま書き、仕様をここで証明する。
流れは段階1（`Specs/Fib.lean・Specs/Gcd.lean・Specs/EvenOdd.lean・Specs/Prime.lean・Specs/Collatz.lean`）と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
計算には simp の集合 `rubym`（`SimpAttr.lean`）を使う。
-/

/-! ## digits_str.rb（再帰で10進表記を組み立てる） -/

/-- `digits_str(n)` の呼び出しは `n.to_s` と同じ文字列を返し、状態を変えない（n は 0 以上でモードの範囲に収まる）。 -/
theorem digits_call (n : Nat) (k : Nat) (hk : n + 1 ≤ k) (c : Ctx) (hm : Fits c.mode (n : Int)) (st : St) :
    table [DigitsStr.«digits_str»] k "digits_str" [.int n] c st = (.ok (.str (toString (n : Int))), st) := by
  induction n using Nat.strongRecOn generalizing k st with
  | ind n ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp : DigitsStr.«digits_str».params = ["n"] := rfl
  refine table_call_pure { st with env := [("n", .int n)] } (m := DigitsStr.«digits_str») rfl rfl ?_ rfl
  rw [DigitsStr.Code.«digits_str_eq»]
  by_cases h10 : n < 10
  · have : (n : Int) < 10 := by omega
    simp [rubym, DigitsStr.Code.«digits_str», hp, this]
  · have h10' : ¬ (n : Int) < 10 := by omega
    have hfit : Fits c.mode ((n / 10 : Nat) : Int) := by
      rcases hm with h | ⟨_, h⟩
      · exact .inl h
      · have h' : (n : Int) ≤ 9223372036854775807 := h
        exact fits_of_nonneg (Int.natCast_nonneg _) (by omega)
    have ih' := ih (n / 10) (by omega) k (by omega) hfit { st with env := [("n", .int n)] }
    push_cast at ih'
    simp [rubym, DigitsStr.Code.«digits_str», hp, h10', evalBinOp_div_nat n 10 (by decide) hm, ih']
    rw [show (n : Int) / 10 = ((n / 10 : Nat) : Int) by omega, show (n : Int) % 10 = ((n % 10 : Nat) : Int) by omega,
      repr_natCast, repr_natCast, Nat.repr_eq_repr_append_repr (n := n) (by omega)]

theorem expectedLines_digits (n : Nat) :
    expectedLines [.str (toString (n : Int))] = { stdout := toString (n : Int) ++ "\n", error := none } := by
  simp only [expectedLines, List.map_cons, List.map_nil, putsLine_toString_nat]
  simp

/-- **digits_str.rb の `digits_str(n)` は、0 以上の n に対して `n.to_s`（Integer#to_s）と同じ文字列を出力する**
（CRuby モードではどんな n でも、Spinel モードでは n ≤ int64Max）。 -/
theorem digits_str_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn DigitsStr.«digits_str», .expr (.puts [.call "digits_str" [.int n]])] =
        { stdout := toString (n : Int) ++ "\n", error := none } := by
  have hfit : Fits m (n : Int) := fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  rw [← expectedLines_digits]
  exact callsProgram_correct m [DigitsStr.«digits_str»] [("digits_str", [(n : Int)])] [.str (toString (n : Int))]
    (fun fx hfx x hx => by simp at hfx; subst hfx; simp at hx; subst hx; exact hfit)
    ⟨n + 1, fun k hk => .cons (fun st => digits_call n k hk { mode := m, fuel := k } hfit st) .nil⟩

end SpinelSem.Specs.DigitsStr
