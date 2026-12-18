import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BignumLimbs
import SpinelSem.BignumLemmas

/-!
# tests/programs/bignum_limbs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BignumLimbs.Code.<メソッド名>`）と、
それが評価器と一致すること（`BignumLimbs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BignumLimbs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BignumLimbs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/bignum_limbs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BignumLimbs.program =
      { stdout := "68719476736\n12345\ntrue\n-135696331829137\n16153674065408149543\ntrue\n7\n5\n18446744073709551616\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 2**64 を基数にした上の桁・下の桁

`tests/programs/bignum_limbs.rb` の `hi`・`lo`・`join`。基数の `2 ** 64` は int64 に収まらないので、`harness/ast.rb` がその値の
リテラルとして読み（Spinel も Bignum の型にする）、それを含む演算はどちらのモードでも int64 の検査をしない
（docs/decisions/2026-12-18-bignum.md）。そのため仕様はモードによらず、どの整数でも成り立つ。

- `hi_call`・`lo_call`: `x` を `2**64` で床除算した商と余り（Ruby の `/`・`%`、Lean の `Int.fdiv`・`Int.fmod`）
- `join_call`: `h * 2**64 + l`。`h = 0` なら掛け算の結果は int64 に収まるが、足し算の被演算子 `l` が int64 の外なら検査をせず、
  収まるなら結果 `l` も収まる
- `join_hi_lo`: `join(hi(x), lo(x))` は `x` に戻る（Spinel モードでも int64 の外の `x` で）
-/

/-- 基数 `2 ** 64`。 -/
def base : Int := 18446744073709551616

theorem base_big : inInt64 base = false := by decide
theorem base_ne : base ≠ 0 := by decide

theorem lit_base_run {c : Ctx} {st : St} : lit 18446744073709551616 c st = (.ok (.int base), st) := by
  simp [lit, evalLit_eq, liftE, base]

/-- **`hi(x)` の仕様**: どの整数 `x` でも、どちらのモードでも `x` を `2**64` で床除算した商を返し、状態を変えない。 -/
theorem hi_call (x : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "hi" = some BignumLimbs.«hi») :
    table ms (k + 1) "hi" [.int x] c st = (.ok (.int (x.fdiv base)), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } (m := BignumLimbs.«hi») hms rfl ?_ rfl
  rw [BignumLimbs.Code.«hi_eq»]
  simp [BignumLimbs.Code.«hi», BignumLimbs.«hi», RubyM.bind_run, var_run, lit_base_run, binop_r_int,
    evalBinOp_div_big base_ne (.inr base_big), liftE, Env.lookup, List.lookup]

/-- **`lo(x)` の仕様**: どの整数 `x` でも、どちらのモードでも `x` を `2**64` で床除算した余り（0 以上 `2**64` 未満）を返す。 -/
theorem lo_call (x : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "lo" = some BignumLimbs.«lo») :
    table ms (k + 1) "lo" [.int x] c st = (.ok (.int (x.fmod base)), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } (m := BignumLimbs.«lo») hms rfl ?_ rfl
  rw [BignumLimbs.Code.«lo_eq»]
  simp [BignumLimbs.Code.«lo», BignumLimbs.«lo», RubyM.bind_run, var_run, lit_base_run, binop_r_int,
    evalBinOp_mod_big base_ne (.inr base_big), liftE, Env.lookup, List.lookup]

theorem lo_range (x : Int) : 0 ≤ x.fmod base ∧ x.fmod base < base :=
  ⟨Int.fmod_nonneg_of_pos x (by decide), Int.fmod_lt_of_pos x (by decide)⟩

/-- `h * 2**64 + l` の足し算は、どの `h`・`l` でも値になる（`h ≠ 0` なら左が int64 の外、`h = 0` なら `l` の範囲で分ける）。 -/
theorem add_join_ok {m : IntMode} (h l : Int) :
    evalBinOp m .add (.int (h * base)) (.int l) = .ok (.int (h * base + l)) := by
  apply evalBinOp_add_ok
  by_cases h0 : h = 0
  · subst h0
    cases hl : inInt64 l
    · exact .inr (.inr rfl)
    · exact .inl (by simpa using fits_of_inInt64 (m := m) hl)
  · refine .inr (.inl ?_)
    rw [inInt64_false_iff]
    simp only [base]
    rcases Int.lt_or_gt_of_ne h0 with hn | hp
    · left; have : h ≤ -1 := by omega
      have := Int.mul_le_mul_of_nonneg_right this (show (0 : Int) ≤ 18446744073709551616 by decide)
      omega
    · right; have : 1 ≤ h := by omega
      have := Int.mul_le_mul_of_nonneg_right this (show (0 : Int) ≤ 18446744073709551616 by decide)
      omega

/-- **`join(h, l)` の仕様**: どの整数 `h`・`l` でも、どちらのモードでも `h * 2**64 + l` を返し、状態を変えない。 -/
theorem join_call (h l : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "join" = some BignumLimbs.«join») :
    table ms (k + 1) "join" [.int h, .int l] c st = (.ok (.int (h * base + l)), st) := by
  refine table_call_pure { st with env := [("h", .int h), ("l", .int l)] } (m := BignumLimbs.«join») hms rfl ?_ rfl
  rw [BignumLimbs.Code.«join_eq»]
  simp [BignumLimbs.Code.«join», BignumLimbs.«join», RubyM.bind_run, var_run, lit_base_run, binop_r_int,
    evalBinOp_mul_big (.inr base_big), add_join_ok, liftE, Env.lookup, List.lookup]

/-- **上の桁と下の桁を結合すると元に戻る**: どの整数 `x` でも、どちらのモードでも `join(hi(x), lo(x))` は `x`。 -/
theorem join_hi_lo (x : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "join" = some BignumLimbs.«join») :
    table ms (k + 1) "join" [.int (x.fdiv base), .int (x.fmod base)] c st = (.ok (.int x), st) := by
  rw [join_call _ _ k c st ms hms]
  rw [Int.add_comm, Int.fmod_add_fdiv_mul]

end SpinelSem.Specs.BignumLimbs
