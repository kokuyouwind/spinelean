import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Angle
import SpinelSem.FloatModLemmas

/-!
# tests/programs/angle.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Angle.Code.<メソッド名>`）と、
それが評価器と一致すること（`Angle.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Angle.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Angle

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/angle.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Angle.program =
      { stdout := "10.0\n329.5\n360.0\n-0.0\n20.0\n-20.0\n180.0\n3.14\n1.01\n329.8\n0.0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階9: Float の `%` と `round(n)` を使う Ruby のプログラムの定理

`tests/programs/angle.rb`（角度の正規化・2つの角度の差・小数点以下 n 桁の表示）を Ruby のまま書き、
仕様をここで証明する（docs/decisions/2026-11-30-float-mod-round.md）。

段階6と同じく、仕様は `Float.Model`（IEEE 754 binary64）の演算で書き、誤差の解析はしない。
`%` の符号の合わせ方は CRuby と Spinel で1か所だけ違う（積 `y * mod` がアンダーフローするとき。`modNeedsAdjust`）ので、
仕様はモード（`cr = decide (c.mode = .cruby)`）を引数に取る。

- `normalize_call`: `normalize_deg(a)` は、どの Float `a` でも `normSpec cr a`（`fmod(a, 360.0)` と符号の合わせ）を返す
- `normalize_int_call`: Integer `n` なら、`n` を Float にしてから同じ
- `angle_diff_call`: `angle_diff(a, b)` は `diffSpec cr a b` を返す
- `show_fixed_call`: `show_fixed(x, n)` は `x.round(n)` の `to_s`（例外も含めて `floatRoundN` のとおり）
- 具体的な値: `-1.0e-14` の正規化は `360.0` になる（区間 [0, 360) に入るとは限らない）、`-720` の正規化は `-0.0`、
  `1.005` の倍精度は 1.005 より小さいのに `round(2)` は `1.01`（CRuby の `round_half_up` の補正）
- `program_output`: ファイル全体の出力（両モード）
-/

/-- Ruby のリテラル `360.0`。 -/
def d360 : Float.Model := floatLit 3600 (-1)
/-- Ruby のリテラル `180.0`。 -/
def d180 : Float.Model := floatLit 1800 (-1)

theorem d360_ne_zero : isZero d360 = false := by decide +kernel
theorem d360_ne_nan : isNaNF d360 = false := by decide +kernel

/-- 角度の正規化の仕様: `fmod(a, 360.0)` が負（CRuby は `360.0 * mod < 0`）なら `360.0` を足す（ここだけ丸める）。 -/
def normSpec (cr : Bool) (a : Float.Model) : Float.Model :=
  if modNeedsAdjust cr (cFmod a d360) d360 then cFmod a d360 + d360 else cFmod a d360

theorem floatMod_d360 (cr : Bool) (a : Float.Model) : floatMod cr a d360 = some (normSpec cr a) :=
  floatMod_of_ne cr a d360 d360_ne_zero d360_ne_nan

/-- **`normalize_deg(a)` の仕様**: どの Float `a`（NaN・無限大・負を含む）でも `normSpec cr a` を返し、状態を変えない。 -/
theorem normalize_call (a : Float.Model) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "normalize_deg" = some Angle.«normalize_deg») :
    table ms (k + 1) "normalize_deg" [.float a] c st = (.ok (.float (normSpec (decide (c.mode = .cruby)) a)), st) := by
  refine table_call_pure { st with env := [("a", .float a)] } (m := Angle.«normalize_deg») hms rfl ?_ rfl
  rw [Angle.Code.«normalize_deg_eq»]
  have hd := evalBinOp_ff_mod_of (mode := c.mode) (floatMod_d360 (decide (c.mode = .cruby)) a)
  simp only [d360] at hd
  simp [rubym, Angle.Code.«normalize_deg», Angle.«normalize_deg», binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, hd]

/-- **Integer を渡したとき**: `n` を Float にしてから正規化する（`Integer#%` に Float を渡した形）。 -/
theorem normalize_int_call (n : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "normalize_deg" = some Angle.«normalize_deg») :
    table ms (k + 1) "normalize_deg" [.int n] c st =
      (.ok (.float (normSpec (decide (c.mode = .cruby)) (intToFloat n))), st) := by
  refine table_call_pure { st with env := [("a", .int n)] } (m := Angle.«normalize_deg») hms rfl ?_ rfl
  rw [Angle.Code.«normalize_deg_eq»]
  have hd := evalBinOp_if_mod_of (mode := c.mode) (floatMod_d360 (decide (c.mode = .cruby)) (intToFloat n))
  simp only [d360] at hd
  simp [rubym, Angle.Code.«normalize_deg», Angle.«normalize_deg», binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, hd]

/-- 2つの角度の差の仕様: `b - a` を正規化し、180.0 より大きければ 360.0 を引く。 -/
def diffSpec (cr : Bool) (a b : Float.Model) : Float.Model :=
  let d := normSpec cr (b - a)
  if ordGt (cmpFloat d d180) then d - d360 else d

/-- **`angle_diff(a, b)` の仕様**: どの Float `a`, `b` でも `diffSpec cr a b` を返し、状態を変えない。 -/
theorem angle_diff_call (a b : Float.Model) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "angle_diff" = some Angle.«angle_diff») :
    table ms (k + 1) "angle_diff" [.float a, .float b] c st =
      (.ok (.float (diffSpec (decide (c.mode = .cruby)) a b)), st) := by
  refine table_call_pure
    ({ st with env := Env.set [("a", .float a), ("b", .float b)] "d" (.float (normSpec (decide (c.mode = .cruby)) (b - a))) })
    (m := Angle.«angle_diff») hms rfl ?_ rfl
  rw [Angle.Code.«angle_diff_eq»]
  have hd := evalBinOp_ff_mod_of (mode := c.mode) (floatMod_d360 (decide (c.mode = .cruby)) (b - a))
  simp only [d360] at hd
  unfold diffSpec
  by_cases hg : ordGt (cmpFloat (normSpec (decide (c.mode = .cruby)) (b - a)) d180) = true
  · simp only [d180] at hg
    simp [rubym, Angle.Code.«angle_diff», Angle.«angle_diff», binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, hd, hg, Env.lookup_cons, Env.set, d360, d180]
  · simp only [Bool.not_eq_true, d180] at hg
    simp [rubym, Angle.Code.«angle_diff», Angle.«angle_diff», binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, hd, hg, Env.lookup_cons, Env.set, d360, d180]

/-- **`show_fixed(x, n)` の仕様**: `x.round(n)` の結果を `to_s` した文字列を返す。`round` が例外や意味論の対象外なら
それをそのまま返す（どの Float `x`、Integer `n`、モードでも）。 -/
theorem show_fixed_call (x : Float.Model) (n : Int) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "show_fixed" = some Angle.«show_fixed») (v : Value) (hv : floatRoundN c.mode x n = .ok v)
    (hobj : v.isObj = false) :
    table ms (k + 1) "show_fixed" [.float x, .int n] c st = (.ok (.str v.toS), st) := by
  refine table_call_pure { st with env := [("x", .float x), ("n", .int n)] } (m := Angle.«show_fixed») hms rfl ?_ rfl
  rw [Angle.Code.«show_fixed_eq»]
  simp [rubym, Angle.Code.«show_fixed», Angle.«show_fixed», Env.lookup_cons, hv, interp_run, hobj, interpStr, dispatch_float]

/-- CRuby モードで正の桁数（C の `int` に収まるもの）なら、`round(n)` は例外にならず Float を返す（`floatRoundDigits` の値）。
段階15 で 15 桁以上も有理数の経路（`floatRoundRational`）で定まるようになったので、桁数の上限 14 を外した。 -/
theorem floatRoundN_cruby_pos_all (x : Float.Model) (n : Int) (h1 : 1 ≤ n) (hn : n < 2147483648) :
    ∃ r, floatRoundN .cruby x n = .ok (.float r) := by
  unfold floatRoundN
  have hr1 : ¬ n = 0 := by omega
  have hr2 : ¬ n < 0 := by omega
  by_cases hz : isZero x = true
  · exact ⟨x, by simp [hz, show (-2147483648 : Int) ≤ n by omega, hn, show (0 : Int) < n by omega]⟩
  · exact ⟨floatRoundDigits x n, by simp [hz, hr1, hr2, show (-2147483648 : Int) ≤ n by omega, hn]⟩

/-- CRuby モードで 1 ≦ n ≦ 14 の桁数なら、`round(n)` は例外にならず Float を返す（段階9 の主張。`floatRoundN_cruby_pos_all` の系）。 -/
theorem floatRoundN_cruby_pos (x : Float.Model) (n : Int) (h1 : 1 ≤ n) (h14 : n ≤ 14) :
    ∃ r, floatRoundN .cruby x n = .ok (.float r) :=
  floatRoundN_cruby_pos_all x n h1 (by omega)

/-! ## 具体的な値 -/

/-- `-1.0e-14` の正規化は `360.0`（`fmod` は `-1.0e-14` で、`360.0` を足すと丸めで `360.0` になる）。
正規化した角度は [0, 360) ではなく [0, 360] に入る。両モードで同じ。 -/
theorem normalize_tiny_neg (cr : Bool) : normSpec cr (-(floatLit 10 (-15))) = d360 := by
  cases cr <;> decide +kernel

/-- `-720` の正規化は `-0.0`（`fmod(-720.0, 360.0)` は符号つきの 0 で、0 には符号を合わせない）。 -/
theorem normalize_neg_720 (cr : Bool) : floatToS (normSpec cr (intToFloat (-720))) = "-0.0" := by
  cases cr <;> decide +kernel

/-- 倍精度の `1.005` は、正確な 1.005 より小さい（仮数 `m`・指数 `e` で `m · 2^e < 1005 / 1000`）。 -/
def belowExact (f : Float.Model) (q : Nat) (k : Nat) : Bool :=
  match f.unpack with
  | .finite .positive m e _ => decide (e < 0) && decide (m * 10 ^ k < q * 2 ^ (-e).toNat)
  | _ => false

theorem lit_1005_below : belowExact (floatLit 1005 (-3)) 1005 3 = true := by decide +kernel

/-- 正確な値を四捨五入するなら `1.00`（= `1.0`）のはずだが、`1.005.round(2)` は `1.01`（両モード）。
`1.005 * 100.0` は丸めで `100.49999999999999` になり、C の `round` は `100.0` を返すが、CRuby の `round_half_up` が
`(100.0 + 0.5) / 100.0 ≤ 1.005`（左辺も丸めて `1.005` と同じ倍精度になる）を見て1つ上げる。Spinel も同じ補正をする。 -/
theorem round_1005_digits : floatRoundDigits (floatLit 1005 (-3)) 2 = floatLit 101 (-2) := by decide +kernel

theorem round_1005 (m : IntMode) : floatRoundN m (floatLit 1005 (-3)) 2 = .ok (.float (floatLit 101 (-2))) := by
  have hz : isZero (floatLit 1005 (-3)) = false := by decide +kernel
  have hn : isNegZero (floatLit 101 (-2)) = false := by decide +kernel
  have hu : usesRationalRound (floatLit 1005 (-3)) 2 = false := by decide +kernel
  cases m <;> simp [floatRoundN, hz, round_1005_digits, hn, hu]

/-- 補正がなければ（`x * 100.0` を C の `round` で丸めて `100.0` で割るだけなら）`1.0` になる。 -/
theorem round_1005_naive :
    floatToS (cRound (floatLit 1005 (-3) * intToFloat 100) / intToFloat 100) = "1.0" := by
  decide +kernel

end SpinelSem.Specs.Angle
