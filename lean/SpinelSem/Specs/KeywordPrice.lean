import SpinelSem.SpecSupport
import SpinelSem.FromRuby.KeywordPrice
import SpinelSem.RangeLemmas

/-!
# tests/programs/keyword_price.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`KeywordPrice.Code.<メソッド名>`）と、
それが評価器と一致すること（`KeywordPrice.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/KeywordPrice.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.KeywordPrice

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/keyword_price.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel KeywordPrice.program =
    { stdout := "120\n360\n190\n0\n", error := none }

/-- トップレベルの呼び出しの時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := [KeywordPrice.«price»]

/-- **トップレベルの呼び出しの仕様**（CRuby モードと Spinel モードで同じ）: `price(120, 1, 0)`・`price(120, 3, 0)`・`price(120, 2, 50)` など がそれぞれ、状態を変えずに次の値を返すこと
（値は意味論で計算したもの）。メソッドの仕様から示す。`N` は呼び出しの入れ子の深さより大きければよい。 -/
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "price" [.int 120, .int 1, .int 0] { mode := m, fuel := k } st =
      (.ok (.int 120), st)) ∧
    (∀ st : St, table methods k "price" [.int 120, .int 3, .int 0] { mode := m, fuel := k } st =
      (.ok (.int 360), st)) ∧
    (∀ st : St, table methods k "price" [.int 120, .int 2, .int 50] { mode := m, fuel := k } st =
      (.ok (.int 190), st)) ∧
    (∀ st : St, table methods k "price" [.int 10, .int 1, .int 30] { mode := m, fuel := k } st =
      (.ok (.int 0), st))

/-- **呼び出しの仕様から tests/programs/keyword_price.rb 全体の出力が出る**（自動で証明した。手で書くのは `CallSpecs` の証明だけ）。 -/
theorem program_output_of_calls (h : ∀ m, CallSpecs m) : ProgramOutput := by
  intro m
  obtain ⟨N, hN⟩ := h m
  refine callsProgramE_correct m [KeywordPrice.«price»]
    [("price", [.int 120, .int 1, .int 0]),
      ("price", [.int 120, .int 3, .int 0]),
      ("price", [.int 120, .int 2, .int 50]),
      ("price", [.int 10, .int 1, .int 30])]
    [.int 120, .int 360, .int 190, .int 0] ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN k hk
  exact .cons ⟨_, fun _ _ => by cases m <;> rfl, h1⟩ <|
    .cons ⟨_, fun _ _ => by cases m <;> rfl, h2⟩ <|
    .cons ⟨_, fun _ _ => by cases m <;> rfl, h3⟩ <|
    .cons ⟨_, fun _ _ => by cases m <;> rfl, h4⟩ <|
    .nil

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-- **`price` の仕様**: `price(unit, qty: qty, off: off)` は、値引きが合計を超えなければ `unit * qty - off`、超えれば 0 を返す。
キーワード引数は、読む前の書き換え（`harness/source_rewrite.rb`）で位置の引数 `price(unit, qty, off)` になっている。
Spinel モードでは、掛け算と引き算の結果が 64 ビットに収まることが前提。 -/
theorem «price_call» (unit qty off : Int) (k : Nat) (c : Ctx) (st : St)
    (hmul : Fits c.mode (unit * qty)) (hsub : Fits c.mode (unit * qty - off)) :
    table methods (k + 1) "price" [.int unit, .int qty, .int off] c st =
      (.ok (.int (if off > unit * qty then 0 else unit * qty - off)), st) := by
  refine table_call_pure' (m := KeywordPrice.«price») rfl rfl ?_
  rw [KeywordPrice.Code.«price_eq»]
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by decide)
  by_cases h : off > unit * qty <;>
    simp [rubym, KeywordPrice.Code.«price», KeywordPrice.«price», binop_int, evalBinOp_mul hmul, evalBinOp_sub hsub, evalBinOp_gt, lit_run h0, h]

/-- 省略したときの値（`qty: 1, off: 0`）では、もとの値段がそのまま返る。 -/
theorem price_default (unit : Int) (h0 : 0 ≤ unit) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode unit) :
    table methods (k + 1) "price" [.int unit, .int 1, .int 0] c st = (.ok (.int unit), st) := by
  have := price_call unit 1 0 k c st (by simpa using h) (by simpa using h)
  simpa [show ¬ (0 > unit) by omega] using this

/-- 値段と個数が負でなければ、返る値は 0 以上で、合計を超えない（値引きは 0 以上）。 -/
theorem price_bounds (unit qty off : Int) (ho : 0 ≤ off) (hu : 0 ≤ unit * qty) :
    0 ≤ (if off > unit * qty then 0 else unit * qty - off) ∧
      (if off > unit * qty then 0 else unit * qty - off) ≤ unit * qty := by
  split <;> omega

/-- トップレベルの呼び出しの仕様。 -/
theorem call_specs (m : IntMode) : CallSpecs m := by
  have fits : ∀ n : Int, -1000 ≤ n → n ≤ 1000 → Fits m n := fun n h h' =>
    fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨fun st => ?_, fun st => ?_, fun st => ?_, fun st => ?_⟩
  · exact price_default 120 (by decide) k _ st (fits _ (by decide) (by decide))
  · exact price_call 120 3 0 k _ st (fits _ (by decide) (by decide)) (fits _ (by decide) (by decide))
  · exact price_call 120 2 50 k _ st (fits _ (by decide) (by decide)) (fits _ (by decide) (by decide))
  · exact price_call 10 1 30 k _ st (fits _ (by decide) (by decide)) (fits _ (by decide) (by decide))

theorem program_output : ProgramOutput := program_output_of_calls call_specs

end SpinelSem.Specs.KeywordPrice
