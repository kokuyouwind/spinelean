import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FizzBuzz
import SpinelSem.StringLemmas

/-!
# tests/programs/fizzbuzz.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FizzBuzz.Code.<メソッド名>`）と、
それが評価器と一致すること（`FizzBuzz.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FizzBuzz.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FizzBuzz

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fizzbuzz.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FizzBuzz.program =
      { stdout := "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\n", error := none } := by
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

/-! ## FizzBuzz -/

/-- FizzBuzz の仕様: i 行目に出すべき文字列。 -/
def fizzSpec (i : Nat) : String :=
  if i % 15 = 0 then "FizzBuzz"
  else if i % 3 = 0 then "Fizz"
  else if i % 5 = 0 then "Buzz"
  else toString i

/-- 1 から n までの FizzBuzz の行。 -/
def fizzLines (n : Nat) : List String := (List.range n).map fun j => fizzSpec (j + 1)

theorem fizzLines_succ (n : Nat) : fizzLines (n + 1) = fizzLines n ++ [fizzSpec (n + 1)] := by
  simp [fizzLines, List.range_succ]

/-- `puts` が書き出す文字列（1行ずつ改行つき。段階49 から stdout は書き出した文字列の列）。 -/
def fizzOut (n : Nat) : List String := (fizzLines n).map (· ++ "\n")

theorem fizzOut_succ (n : Nat) : fizzOut (n + 1) = fizzOut n ++ [fizzSpec (n + 1) ++ "\n"] := by
  simp [fizzOut, fizzLines_succ]

/-- fizzbuzz.rb のメソッド表（後に定義したものが先頭）。 -/
def fizzMethods : Methods := [FizzBuzz.«fizzbuzz_upto», FizzBuzz.«fizzbuzz»]

theorem putsLine_fizzSpec (i : Nat) : (Value.str (fizzSpec i)).putsLine = fizzSpec i := by
  unfold fizzSpec
  by_cases h15 : i % 15 = 0
  · simp [h15, Value.putsLine]
  · by_cases h3 : i % 3 = 0
    · simp [h15, h3, Value.putsLine]
    · by_cases h5 : i % 5 = 0
      · simp [h15, h3, h5, Value.putsLine]
      · simp only [h15, h3, h5, ite_false]
        exact putsLine_toString_nat i

/-- `fizzbuzz(i)` の呼び出しは `fizzSpec i` を返し、状態を変えない（どちらのモードでも、どんな i でも）。 -/
theorem fizzbuzz_call (i k : Nat) (c : Ctx) (st : St) :
    table fizzMethods (k + 1) "fizzbuzz" [.int i] c st = (.ok (.str (fizzSpec i)), st) := by
  refine table_call_pure { st with env := [("i", .int i)] } (m := FizzBuzz.«fizzbuzz») rfl rfl ?_ rfl
  rw [FizzBuzz.Code.«fizzbuzz_eq»]
  unfold fizzSpec
  by_cases h15 : i % 15 = 0
  · have : (i : Int) % 15 = 0 := by omega
    simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, this]
  · have h15' : ¬ (i : Int) % 15 = 0 := by omega
    by_cases h3 : i % 3 = 0
    · have : (i : Int) % 3 = 0 := by omega
      simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, this]
    · have h3' : ¬ (i : Int) % 3 = 0 := by omega
      by_cases h5 : i % 5 = 0
      · have : (i : Int) % 5 = 0 := by omega
        simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, h3', h5, this]
      · have h5' : ¬ (i : Int) % 5 = 0 := by omega
        simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, h3', h5, h5']

/-- `fizzbuzz_upto(n)` の本体は、1 から n までの FizzBuzz の行を出力して nil を返す。
Spinel モードでは `i + 1` が int64 に収まるよう n + 1 ≤ int64Max。while の上限は n より大きいこと。 -/
theorem fizzbuzz_upto_body (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n + 1 ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (st : St) :
    ∃ st', FizzBuzz.Code.«fizzbuzz_upto» (table fizzMethods (k + 1)) c { st with env := [("n", .int n)] } =
      (.ok .nil, st') ∧ (st'.out, st'.heap) = ((fizzOut n).reverse ++ st.out, st.heap) := by
  simp only [FizzBuzz.Code.«fizzbuzz_upto», RubyM.bind_run, bindO_ok, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1), assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ x : Nat, 1 ≤ x ∧ x ≤ n + 1 ∧ s.env.lookup "i" = .int x ∧
      s.env.lookup "n" = .int n ∧ (s.out, s.heap) = ((fizzOut (x - 1)).reverse ++ st.out, st.heap)
  let Q : St → Prop := fun s => (s.out, s.heap) = ((fizzOut n).reverse ++ st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) + 1 - x).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨1, Nat.le_refl _, by omega, by simp [rubym], by simp [rubym], by simp [fizzOut, fizzLines]⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨x, hx1, hxn, hi, hn, hout⟩
    refine ⟨.bool (decide ((x : Int) ≤ n)), s, by simp [rubym, hi, hn], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hxn' : x ≤ n := by exact_mod_cast hc
      have hadd : Fits c.mode ((x : Int) + 1) :=
        fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      refine ⟨.int ((x : Int) + 1),
        { s with env := s.env.set "i" (.int ((x : Int) + 1)), out := (fizzSpec x ++ "\n") :: s.out }, ?_, ?_, ?_⟩
      · simp [rubym, hi, fizzbuzz_call, putsLine_fizzSpec, evalBinOp_add hadd]
      · refine ⟨x + 1, by omega, by omega, by simp [rubym], by simp [rubym, hn], ?_⟩
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        simp only [Prod.mk.injEq] at hout
        simp [hout.1, hout.2, fizzOut_succ]
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_le] at hc
      have : x = n + 1 := by omega
      subst this
      simpa [Q] using hout
  obtain ⟨s', rfl, hq⟩ := hres
  exact ⟨s', rfl, hq⟩

/-- `fizzbuzz_upto(n)` の呼び出しは、1 から n までの FizzBuzz の行を出力して nil を返す（ローカル変数は元に戻る）。 -/
theorem fizzbuzz_upto_call (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n + 1 ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (st : St) :
    table fizzMethods (k + 2) "fizzbuzz_upto" [.int n] c st =
      (.ok .nil, { st with out := (fizzOut n).reverse ++ st.out }) := by
  obtain ⟨st', h, hout⟩ := fizzbuzz_upto_body n k c hm hfuel st
  rw [table_call (m := FizzBuzz.«fizzbuzz_upto») rfl rfl (by rw [FizzBuzz.Code.«fizzbuzz_upto_eq»]; exact h)]
  cases st'; simp_all

/-- 1 から n までの FizzBuzz の出力全体。 -/
def fizzOutput (n : Nat) : String := String.join ((fizzLines n).map (· ++ "\n"))

/-- **fizzbuzz.rb の `fizzbuzz_upto(n)` は、1 から n までの FizzBuzz を1行ずつ出力して正常終了する**
（CRuby モードではどんな n でも、Spinel モードでは n + 1 ≤ int64Max）。 -/
theorem fizzbuzz_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n + 1 ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callProgram [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [n]) =
        { stdout := fizzOutput n, error := none } := by
  have h := callProgram_correct m [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [(n : Int)]
    (fun x hx => by
      simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    (fizzOut n).reverse
    ⟨n + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact ⟨.nil, _, fizzbuzz_upto_call n k' { mode := m, fuel := k' + 2 } hm (by simp; omega) _, by simp⟩⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [outputLines, fizzOutput, fizzOut]

/-- fizzbuzz.rb そのものは `fizzbuzz_upto(20)` を呼ぶ形。 -/
theorem fizzbuzz_program_eq :
    FizzBuzz.program = callProgram [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [20] := rfl

/-- **fizzbuzz.rb をそのまま実行すると、どちらのモードでも 1 から 20 までの FizzBuzz を出力して正常終了する。** -/
theorem fizzbuzz_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel FizzBuzz.program =
        { stdout := "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\n",
          error := none } := by
  have h := fizzbuzz_rb m 20 (.inr (by omega))
  have h20 : fizzOutput 20 =
      "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\n" := by
    decide
  rw [fizzbuzz_program_eq, ← h20]
  exact h

end SpinelSem.Specs.FizzBuzz
