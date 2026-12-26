import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloorCeil
import SpinelSem.FloorCeilLemmas

/-!
# tests/programs/floor_ceil.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloorCeil.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloorCeil.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloorCeil.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloorCeil

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/floor_ceil.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloorCeil.program =
      { stdout := "4.35\n1.24\n-0.01\n-0.0\n3.141 <= 3.14159 <= 3.142\n-2.5 <= -2.5 <= -2.5\n0.31\n139.93\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### Float の `floor(n)` / `ceil(n)` を使う Ruby のプログラムの定理

`tests/programs/floor_ceil.rb`（小数点以下 n 桁での切り捨て・切り上げ、値を挟む区間、金額の切り上げ）を Ruby のまま書き、
仕様をここで証明する（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）。

前と同じく、仕様は `Float.Model`（IEEE 754 binary64）の演算で書き、誤差の解析はしない。
`floor(n)` / `ceil(n)` は CRuby と Spinel で同じ式（`floatFloorCeilN`）なので、仕様はモードによらない
（負の桁数だけ Spinel モードが対象外）。

- `floor_to_call` / `ceil_to_call`: `floor_to(x, n)` / `ceil_to(x, n)` は `x.floor(n)` / `x.ceil(n)` の値を返す
  （1 ≦ n ≦ 22 なら必ず Float を返す: `floatFloorCeilN_pos`）
- `bracket_call`: `bracket(x, n)` は `"#{x.floor(n)} <= #{x} <= #{x.ceil(n)}"`
- `total_ceil_call`: `total_ceil(price, qty)` は `(price * qty.to_f).ceil(2)`
- 具体的な値: `4.35.floor(2)` は `4.35`（`4.35 * 100.0` は丸めで `434.99999999999994` になり、補正がなければ `4.34`）、
  `0.1 * 3` の小数点以下2桁の切り上げは `0.31`（`0.1 * 3` は `0.30000000000000004`）、`-0.04.ceil(1)` は `-0.0`
- `program_output`: ファイル全体の出力（両モード）
-/

/-- **`floor_to(x, n)` の仕様**: `x.floor(n)` が値 `v` を返すなら、`floor_to(x, n)` も `v` を返し、状態を変えない。 -/
theorem floor_to_call (x : Float.Model) (n : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "floor_to" = some FloorCeil.«floor_to») (v : Value) (hv : floatFloorCeilN c.mode false x n = .ok v) :
    table ms (k + 1) "floor_to" [.float x, .int n] c st = (.ok v, st) := by
  refine table_call_pure { st with env := [("x", .float x), ("n", .int n)] } (m := FloorCeil.«floor_to») hms rfl ?_ rfl
  rw [FloorCeil.Code.«floor_to_eq»]
  simp [rubym, FloorCeil.Code.«floor_to», FloorCeil.«floor_to», Env.lookup_cons, hv, dispatch_float, liftE]

/-- **`ceil_to(x, n)` の仕様**: `x.ceil(n)` が値 `v` を返すなら、`ceil_to(x, n)` も `v` を返し、状態を変えない。 -/
theorem ceil_to_call (x : Float.Model) (n : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "ceil_to" = some FloorCeil.«ceil_to») (v : Value) (hv : floatFloorCeilN c.mode true x n = .ok v) :
    table ms (k + 1) "ceil_to" [.float x, .int n] c st = (.ok v, st) := by
  refine table_call_pure { st with env := [("x", .float x), ("n", .int n)] } (m := FloorCeil.«ceil_to») hms rfl ?_ rfl
  rw [FloorCeil.Code.«ceil_to_eq»]
  simp [rubym, FloorCeil.Code.«ceil_to», FloorCeil.«ceil_to», Env.lookup_cons, hv, dispatch_float, liftE]

/-- **`bracket(x, n)` の仕様**: 1 ≦ n ≦ 22 なら、`x.floor(n)` の値 `lo` と `x.ceil(n)` の値 `hi` で
`"lo <= x <= hi"` を返す（CRuby モードではどの Float `x` でも。NaN・無限大はそのまま並ぶ。Spinel は15桁から NaN と無限大を
FloatDomainError にするので、Spinel モードの15桁からは有限の `x` だけ）。 -/
theorem bracket_call (x : Float.Model) (n : Int) (h1 : 1 ≤ n) (h22 : n ≤ 22) (k : Nat) (c : Ctx)
    (hx : c.mode = .cruby ∨ n ≤ 14 ∨ (floatRat x).isSome) (st : St) (ms : Methods)
    (hms : ms.find? "bracket" = some FloorCeil.«bracket») :
    ∃ lo hi, floatFloorCeilN c.mode false x n = .ok (.float lo) ∧ floatFloorCeilN c.mode true x n = .ok (.float hi) ∧
      table ms (k + 1) "bracket" [.float x, .int n] c st =
        (.ok (.str (floatToS lo ++ " <= " ++ floatToS x ++ " <= " ++ floatToS hi)), st) := by
  obtain ⟨lo, hlo⟩ := floatFloorCeilN_pos c.mode false x n h1 h22 hx
  obtain ⟨hi, hhi⟩ := floatFloorCeilN_pos c.mode true x n h1 h22 hx
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  refine table_call_pure { st with env := [("x", .float x), ("n", .int n)] } (m := FloorCeil.«bracket») hms rfl ?_ rfl
  rw [FloorCeil.Code.«bracket_eq»]
  simp [rubym, FloorCeil.Code.«bracket», FloorCeil.«bracket», Env.lookup_cons, hlo, hhi, dispatch_float, liftE,
    interp_run, interpStr, Value.toS, String.append_assoc]

/-- **`total_ceil(price, qty)` の仕様**: `price * qty`（`qty` は Float にしてから掛ける）を小数点以下2桁に切り上げた Float を返す。 -/
theorem total_ceil_call (price : Float.Model) (qty : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "total_ceil" = some FloorCeil.«total_ceil») :
    ∃ r, floatFloorCeilN c.mode true (price * intToFloat qty) 2 = .ok (.float r) ∧
      table ms (k + 1) "total_ceil" [.float price, .int qty] c st = (.ok (.float r), st) := by
  obtain ⟨r, hr⟩ := floatFloorCeilN_pos c.mode true (price * intToFloat qty) 2 (by decide) (by decide) (by simp)
  refine ⟨r, hr, ?_⟩
  refine table_call_pure { st with env := [("price", .float price), ("qty", .int qty)] } (m := FloorCeil.«total_ceil»)
    hms rfl ?_ rfl
  rw [FloorCeil.Code.«total_ceil_eq»]
  simp [rubym, FloorCeil.Code.«total_ceil», FloorCeil.«total_ceil», Env.lookup_cons, hr, dispatch_float, liftE, binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym]

/-! ## 具体的な値 -/

theorem floor_435_digits : floatFloorCeilDigits false (floatLit 435 (-2)) 2 = some (floatLit 435 (-2)) := by decide +kernel

/-- `4.35.floor(2)` は `4.35`（両モード）。 -/
theorem floor_435 (m : IntMode) : floatFloorCeilN m false (floatLit 435 (-2)) 2 = .ok (.float (floatLit 435 (-2))) := by
  have hz : isZero (floatLit 435 (-2)) = false := by decide +kernel
  simp [floatFloorCeilN, hz, floor_435_digits]

/-- `4.35 * 100.0` は丸めで `434.99999999999994` になり、C の `floor` で割り戻すだけなら `4.34` になる。
CRuby（と Spinel）の `floor(n)` は `(434.0 + 1) / 100.0` が `4.35` を超えないのを見て `4.35` を返す。 -/
theorem floor_435_naive :
    floatToS (cRoundWith .floor (floatLit 435 (-2) * intToFloat 100) / intToFloat 100) = "4.34" := by
  decide +kernel

theorem total_ceil_01_3_digits :
    floatFloorCeilDigits true (floatLit 1 (-1) * intToFloat 3) 2 = some (floatLit 31 (-2)) := by decide +kernel

/-- `0.1 * 3` は `0.30000000000000004` なので、小数点以下2桁に切り上げると `0.31`（両モード）。 -/
theorem total_ceil_01_3 (m : IntMode) :
    floatFloorCeilN m true (floatLit 1 (-1) * intToFloat 3) 2 = .ok (.float (floatLit 31 (-2))) := by
  have hz : isZero (floatLit 1 (-1) * intToFloat 3) = false := by decide +kernel
  simp [floatFloorCeilN, hz, total_ceil_01_3_digits]

theorem ceil_neg_004_digits :
    (floatFloorCeilDigits true (-(floatLit 4 (-2))) 1).map floatToS = some "-0.0" := by decide +kernel

/-- `-0.04.ceil(1)` は `-0.0`（`ceil(-0.4)` は符号つきの 0。`round(n)` と違って Spinel も `0.0` に直さない。両モード）。 -/
theorem ceil_neg_004 (m : IntMode) :
    ∃ r, floatFloorCeilN m true (-(floatLit 4 (-2))) 1 = .ok (.float r) ∧ floatToS r = "-0.0" := by
  have hz : isZero (-(floatLit 4 (-2))) = false := by decide +kernel
  have h2 := ceil_neg_004_digits
  cases h : floatFloorCeilDigits true (-(floatLit 4 (-2))) 1 with
  | none => rw [h] at h2; cases h2
  | some r =>
    rw [h] at h2
    exact ⟨r, by simp [floatFloorCeilN, hz, h], by simpa using h2⟩

end SpinelSem.Specs.FloorCeil
