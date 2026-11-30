import SpinelSem.LiftProof
import SpinelSem.GenExamples
import SpinelSem.FromRuby.Fib
import SpinelSem.FromRuby.Gcd

namespace SpinelSem.FromRuby

open SpinelSem (IntMode runProgram)
open SpinelSem.DSL SpinelSem.DSL.Examples

/-!
# Ruby で書いたプログラムの定理（BalasRuby 段階0）

`tests/programs/fib.rb` と `tests/programs/gcd.rb` を Prism で読んだ AST（`FromRuby/Fib.lean`、`FromRuby/Gcd.lean`。
`harness/ruby_to_lean.rb` の生成物で、`make check` が Ruby のファイルと一致するかを確かめる）について述べる。

1. 持ち上げをカーネルで計算する: Ruby のメソッドは、`GenExamples.lean` で仕様を証明した `GenFn` にちょうど持ち上がる
2. `lift_method_correct` で「どんな入力でも、この Ruby のメソッドはモデルどおり」
3. `lift_program_correct` で「この Ruby のファイルを実行すると、この出力になる」
-/

/-! ## fib.rb -/

/-- fib.rb の `def fib(n)` は `Examples.fib` に持ち上がる（生成し直すと元の AST になることも込み）。 -/
theorem fib_lift : liftMethod Fib.fib = some Examples.fib := rfl

theorem fib_lift_program : liftProgram Fib.program = some (Examples.fib, [[20]]) := rfl

/-- 持ち上げの結果を生成し直すと、fib.rb の AST そのもの。 -/
theorem fib_codegen_eq : Examples.fib.codegen = Fib.fib := (liftMethod_sound fib_lift).2

/-- **fib.rb の `fib` は、CRuby モードの意味論で、どんな n でも `fibSpec n` を出力する。** -/
theorem fib_rb_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        expected (fibSpec n : Int) :=
  lift_method_correct Fib.fib Examples.fib [(n : Int)] _ .cruby fib_lift rfl (fib_denotes n) trivial

/-- **fib.rb の `fib` は、Spinel モードの意味論で、n ≤ 92 なら `fibSpec n` を出力する。** -/
theorem fib_rb_spinel (n : Nat) (h : n ≤ 92) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        expected (fibSpec n : Int) :=
  lift_method_correct Fib.fib Examples.fib [(n : Int)] _ .spinel fib_lift rfl (fib_denotes n)
    (fib_inRange n h)

/-- **fib.rb の `fib` は、Spinel モードの意味論で、93 ≤ n（≤ int64 の最大値）なら何も出力せずに RangeError で止まる。** -/
theorem fib_rb_spinel_overflow (n : Nat) (h1 : 93 ≤ n) (h2 : (n : Int) ≤ SpinelSem.int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        { stdout := "", error := some (.exc "RangeError" msg) } := by
  have h := fib_codegen_spinel_overflow n h1 h2
  rw [GenFn.program, fib_codegen_eq] at h
  exact h

theorem fibSpec_20 : fibSpec 20 = 6765 := by
  have := fibIter_eq 20 0
  simp only [Nat.zero_add] at this
  rw [← this]
  decide

/-- **fib.rb をそのまま実行すると、どちらのモードでも `6765` を1行出力して正常終了する。** -/
theorem fib_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Fib.program = { stdout := "6765\n", error := none } := by
  have hd : Examples.fib.Denotes [20] 6765 := by
    have := fib_denotes 20
    rw [fibSpec_20] at this
    exact this
  have hr : Examples.fib.InRangeIn m [20] := by
    cases m
    · trivial
    · exact fib_inRange 20 (by decide)
  exact lift_program_correct _ _ _ [6765] m fib_lift_program (.cons ⟨hd, hr⟩ .nil)

/-! ## gcd.rb -/

/-- gcd.rb の `def gcd(a, b)` は `Examples.gcd` に持ち上がる。 -/
theorem gcd_lift : liftMethod Gcd.gcd = some Examples.gcd := rfl

theorem gcd_lift_program :
    liftProgram Gcd.program = some (Examples.gcd, [[48, 18], [1071, 462]]) := rfl

/-- **gcd.rb の `gcd` は、CRuby モードの意味論で、非負の a, b に対して `Nat.gcd a b` を出力する。** -/
theorem gcd_rb_cruby (a b : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        expected (Nat.gcd a b : Int) :=
  lift_method_correct Gcd.gcd Examples.gcd [(a : Int), (b : Int)] _ .cruby gcd_lift rfl
    (gcd_denotes a b) trivial

/-- **gcd.rb の `gcd` は、Spinel モードの意味論で、int64 に収まる非負の a, b に対して `Nat.gcd a b` を出力する。** -/
theorem gcd_rb_spinel (a b : Nat) (ha : (a : Int) ≤ SpinelSem.int64Max) (hb : (b : Int) ≤ SpinelSem.int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        expected (Nat.gcd a b : Int) :=
  lift_method_correct Gcd.gcd Examples.gcd [(a : Int), (b : Int)] _ .spinel gcd_lift rfl
    (gcd_denotes a b) (gcd_inRange a b ha hb)

/-- **gcd.rb をそのまま実行すると、どちらのモードでも `6` と `21` を1行ずつ出力して正常終了する。** -/
theorem gcd_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Gcd.program = { stdout := "6\n21\n", error := none } := by
  have hmax : SpinelSem.int64Max = 9223372036854775807 := rfl
  have hd1 : Examples.gcd.Denotes [48, 18] 6 := gcd_denotes 48 18
  have hd2 : Examples.gcd.Denotes [1071, 462] 21 := gcd_denotes 1071 462
  have hr1 : Examples.gcd.InRangeIn m [48, 18] := by
    cases m
    · trivial
    · exact gcd_inRange 48 18 (by omega) (by omega)
  have hr2 : Examples.gcd.InRangeIn m [1071, 462] := by
    cases m
    · trivial
    · exact gcd_inRange 1071 462 (by omega) (by omega)
  exact lift_program_correct _ _ _ [6, 21] m gcd_lift_program
    (.cons ⟨hd1, hr1⟩ (.cons ⟨hd2, hr2⟩ .nil))

end SpinelSem.FromRuby
