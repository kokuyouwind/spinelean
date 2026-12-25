import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BankersRound
import SpinelSem.BlockReturnLemmas
import SpinelSem.ReturnLemmas
import SpinelSem.LogicLemmas
import SpinelSem.ExcLemmas
import SpinelSem.ChunkPLemmas

/-!
# tests/programs/bankers_round.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BankersRound.Code.<メソッド名>`）と、
それが評価器と一致すること（`BankersRound.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BankersRound.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BankersRound

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/bankers_round.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BankersRound.program =
      { stdout := "200\n400\n300\n-200\n-300\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 銀行型の丸め

`amount.round(-2, half: :even)` は、読む前の書き換え（`harness/source_rewrite_builtin_keywords.rb`、docs/decisions/2026-12-24-builtin-keywords.md）で
`__sr_round_to(amount, -2, :even)` になる。

- `bankersRound_spec`: 値 `bankersRound n` は、n にいちばん近い100の倍数で、ちょうど半分のときは百の位が偶数のもの
- `bankersRound_unique`: そういう値はほかにない
- `settle_run`: `settle(n)` は `bankersRound n` を返し、状態を変えない
-/

/-- n にいちばん近い100の倍数。ちょうど半分のときは、百の位が偶数のほう。 -/
def bankersRound (n : Int) : Int :=
  if n % 200 = 50 then n - 50 else (n + 50) / 100 * 100

/-- `bankersRound n` は100の倍数で、n との差は50以下。差がちょうど50なら、百の位は偶数。 -/
theorem bankersRound_spec (n : Int) :
    bankersRound n % 100 = 0 ∧ (n - bankersRound n).natAbs ≤ 50 ∧ ((n - bankersRound n).natAbs = 50 → bankersRound n / 100 % 2 = 0) := by
  unfold bankersRound; split <;> omega

/-- 上の3つを満たす値は1つしかない。 -/
theorem bankersRound_unique (n r : Int) (h1 : r % 100 = 0) (h2 : (n - r).natAbs ≤ 50) (h3 : (n - r).natAbs = 50 → r / 100 % 2 = 0) :
    r = bankersRound n := by
  unfold bankersRound; split <;> omega

/-- 100の倍数への四捨五入（半分は 0 から遠いほう）。 -/
abbrev up (n : Int) : Int := intRoundTo .round n 2

/-- 100の倍数への 0 に向けた切り捨て。 -/
abbrev low (n : Int) : Int := intRoundTo .trunc n 2

theorem up_eq (n : Int) : up n = if 0 ≤ n then (n + 50) / 100 * 100 else -((-n + 50) / 100 * 100) := by
  simp only [up, intRoundTo, intRoundPow10, fdiv_pow10_two]; rfl

theorem low_eq (n : Int) : low n = if 0 ≤ n then n / 100 * 100 else -(-n / 100 * 100) := by
  simp only [low, intRoundTo, intFloorPow10, intCeilPow10, fdiv_pow10_two]; rfl

abbrev ms : Methods := [BankersRound.«settle», BankersRound.«__sr_round_to», BankersRound.«__sr_round_float», BankersRound.«__sr_round_scaled»,
  BankersRound.«__sr_round_tens», BankersRound.«__sr_round_exact», BankersRound.«__sr_half»]

theorem isNil_int (h : Heap) (n : Int) : isAVH h (.int n) "NilClass" = false := rfl
theorem isNil_sym (h : Heap) (x : String) : isAVH h (.sym x) "NilClass" = false := rfl
theorem isSym_sym (h : Heap) (x : String) : isAVH h (.sym x) "Symbol" = true := rfl

theorem int_to_i (m : IntMode) (n : Int) : evalSend m (.int n) "to_i" [] = .ok (.int n) := rfl
theorem int_even (m : IntMode) (n : Int) : evalSend m (.int n) "even?" [] = .ok (.bool (n % 2 == 0)) := rfl
theorem int_round (m : IntMode) (n k : Int) : evalSend m (.int n) "round" [.int k] = intRoundN m .round n k := rfl
theorem int_truncate (m : IntMode) (n k : Int) : evalSend m (.int n) "truncate" [.int k] = intRoundN m .trunc n k := rfl
theorem sym_eq (m : IntMode) (a b : String) : evalBinOp m .eq (.sym a) (.sym b) = .ok (.bool (decide (Value.sym a = Value.sym b))) := rfl

/-- 丸め方 `:even` はそのまま。 -/
theorem half_run (k : Nat) (c : Ctx) (st : St) : table ms (k + 1) "__sr_half" [.sym "even"] c st = (.ok (.sym "even"), st) := by
  refine table_call_ret_pure (m := BankersRound.«__sr_half») rfl rfl ⟨{ st with env := [("s", .str "even"), ("h", .sym "even")] }, .inr ?_, rfl, rfl⟩
  rw [BankersRound.Code.«__sr_half_eq»]
  simp [BankersRound.Code.«__sr_half», BankersRound.«__sr_half», rubym, isNil_sym, isSym_sym, symLit, dispatch_sym_to_s, binop_str, strDeref, evalBinOp, Env.set, Env.lookup_cons]

/-- 半分でなければ、いちばん近いのは四捨五入した値。 -/
theorem bankersRound_of_not_tie {n : Int} (h : up n = low n ∨ n - low n ≠ up n - n) : bankersRound n = up n := by
  rw [up_eq, low_eq] at h
  rw [up_eq]
  unfold bankersRound
  split at h <;> split <;> omega

/-- 切り捨てた値の百の位（絶対値で数える）。 -/
theorem low_div {n : Int} (h : up n ≠ low n) : (low n).fdiv (up n - low n) = if 0 ≤ n then n / 100 else -n / 100 := by
  have hd : up n - low n = if 0 ≤ n then 100 else -100 := by
    rw [up_eq, low_eq] at *
    split at h <;> omega
  rw [hd, low_eq]
  split
  · exact Int.mul_fdiv_cancel _ (by decide)
  · rw [show -(-n / 100 * 100) = -n / 100 * (-100) by omega]; exact Int.mul_fdiv_cancel _ (by decide)

/-- ちょうど半分なら、切り捨てた値の百の位が偶数かどうかで決まる。 -/
theorem bankersRound_of_tie {n : Int} (h1 : up n ≠ low n) (h2 : n - low n = up n - n) :
    bankersRound n = if (low n).fdiv (up n - low n) % 2 = 0 then low n else up n := by
  rw [low_div h1]
  rw [up_eq, low_eq] at *
  unfold bankersRound
  split at h1 <;> split <;> split <;> omega

/-- Integer を100の倍数に丸める補助のメソッドは、`bankersRound` を返す。四捨五入した値が Integer の範囲に収まること。 -/
theorem exact_run (k : Nat) (c : Ctx) (st : St) (n : Int) (hf : Fits c.mode (up n)) :
    table ms (k + 1) "__sr_round_exact" [.int n, .int (-2), .sym "even"] c st = (.ok (.int (bankersRound n)), st) := by
  have hu := up_eq n
  have hl := low_eq n
  have hlow : Fits c.mode (low n) := by
    rcases hf with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨?_, ?_⟩ <;> simp only [int64Min, int64Max] at * <;> split at hu <;> split at hl <;> omega
  have small : ∀ z : Int, z.natAbs ≤ 100 → Fits c.mode z := fun z hz => fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)
  have s1 : Fits c.mode (n - low n) := small _ (by split at hl <;> omega)
  have s2 : Fits c.mode (up n - n) := small _ (by split at hu <;> omega)
  have s3 : Fits c.mode (up n - low n) := small _ (by split at hl <;> split at hu <;> omega)
  have r1 : intRoundN c.mode .round n (-2) = .ok (.int (up n)) := intRoundN_neg (r := .round) (k := 2) (by decide) (by decide) hf
  have r2 : intRoundN c.mode .trunc n (-2) = .ok (.int (low n)) := intRoundN_neg (r := .trunc) (k := 2) (by decide) (by decide) hlow
  refine table_call_ret_pure (m := BankersRound.«__sr_round_exact») rfl rfl
    ⟨{ st with env := [("low", .int (low n)), ("up", .int (up n)), ("x", .int n), ("digits", .int (-2)), ("mode", .sym "even")] }, ?_, rfl, rfl⟩
  rw [BankersRound.Code.«__sr_round_exact_eq»]
  by_cases h : up n = low n ∨ n - low n ≠ up n - n
  · right
    rw [bankersRound_of_not_tie h]
    have h2 : ¬up n = low n → ¬n - low n = up n - n := h.resolve_left
    by_cases h1 : up n = low n <;> simp [BankersRound.Code.«__sr_round_exact», BankersRound.«__sr_round_exact», rubym, symLit, dispatch_int, int_round, int_truncate, r1, r2, liftE, binop_int, binop_sym,
      sym_eq, evalBinOp_eq, evalBinOp_ne, evalBinOp_sub s1, evalBinOp_sub s2, Env.set, Env.lookup_cons, h1, h2]
  · left
    have h1 : up n ≠ low n := fun e => h (.inl e)
    have h2 : n - low n = up n - n := Decidable.byContradiction fun e => h (.inr e)
    have hne : up n - low n ≠ 0 := by omega
    have hq : Fits c.mode ((low n).fdiv (up n - low n)) := by
      rw [low_div h1]
      rcases hlow with h | ⟨h3, h4⟩
      · exact .inl h
      · refine .inr ⟨?_, ?_⟩ <;> simp only [int64Min, int64Max] at * <;> split at hl <;> split <;> omega
    rw [bankersRound_of_tie h1 h2]
    simp [BankersRound.Code.«__sr_round_exact», BankersRound.«__sr_round_exact», rubym, symLit, dispatch_int, int_to_i, int_even, int_round, int_truncate, r1, r2, liftE, binop_int, binop_sym,
      sym_eq, evalBinOp_eq, evalBinOp_ne, evalBinOp_sub s1, evalBinOp_sub s2, evalBinOp_sub s3, evalBinOp_div hne hq, Env.set, Env.lookup_cons, h1, h2]
    split <;> rfl

/-- **`settle(amount)` は、amount にいちばん近い100の倍数（ちょうど半分なら百の位が偶数のほう）を返し、状態を変えない**（両モード）。
amount は任意の Integer。Spinel モードでは、四捨五入した値が int64 に収まること。 -/
theorem settle_run (k : Nat) (c : Ctx) (st : St) (n : Int) (hf : Fits c.mode (up n)) :
    table ms (k + 3) "settle" [.int n] c st = (.ok (.int (bankersRound n)), st) := by
  have hm2 : Fits c.mode (-2) := fits_of_le (by decide) (by decide)
  have hto : table ms (k + 2) "__sr_round_to" [.int n, .int (-2), .sym "even"] c { st with env := [("amount", .int n)] } =
      (.ok (.int (bankersRound n)), { st with env := [("amount", .int n)] }) := by
    refine table_call_ret_pure (m := BankersRound.«__sr_round_to») rfl rfl
      ⟨{ st with env := [("x", .int n), ("digits", .int (-2)), ("h", .sym "even")] }, .inr ?_, rfl, rfl⟩
    rw [BankersRound.Code.«__sr_round_to_eq»]
    simp [BankersRound.Code.«__sr_round_to», BankersRound.«__sr_round_to», rubym, Env.lookup_cons, isNil_int,
      half_run, exact_run _ _ _ n hf]
    intro h1 h2
    simp [h1] at h2
  refine table_call_pure { st with env := [("amount", .int n)] } (m := BankersRound.«settle») rfl rfl ?_ rfl rfl
  rw [BankersRound.Code.«settle_eq»]
  simp [BankersRound.Code.«settle», BankersRound.«settle», rubym, Env.lookup_cons, lit_run hm2, symLit, hto]

end SpinelSem.Specs.BankersRound
