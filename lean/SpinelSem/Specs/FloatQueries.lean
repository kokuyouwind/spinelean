import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatQueries
import SpinelSem.FloatQueryLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/float_queries.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatQueries.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatQueries.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatQueries.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatQueries

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_queries.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatQueries.program =
      { stdout := "-1\nnil\n:infinite\n:finite\n3\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- `sign_of` の返り値を、`x <=> 0.0` の結果（NaN との比較は nil）で書いたもの。 -/
def signVal : Option Ordering → Value
  | none => .nil
  | some .gt => .int 1
  | some .lt => .int (-1)
  | some .eq => .int 0

/-- **sign_of の仕様**: `sign_of(x)`（`nan?`・`positive?`・`negative?` で場合を分ける）は、`x <=> 0.0` と同じ向きの 1・-1・0 を返し、
NaN には nil を返す。状態は変えない（どちらのモードでも）。`-0.0` は 0。 -/
theorem sign_of_call (ms : Methods) (hf : ms.find? "sign_of" = some FloatQueries.«sign_of») (x : Float.Model) (n : Nat)
    (c : Ctx) (st : St) :
    table ms (n + 1) "sign_of" [.float x] c st = (.ok (signVal (cmpFloat x posZero)), st) := by
  refine table_call_pure { st with env := [("x", .float x)] } hf rfl ?_ rfl
  rw [FloatQueries.Code.«sign_of_eq»]
  simp only [FloatQueries.Code.«sign_of», FloatQueries.«sign_of», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  have h1 : Fits c.mode 1 := fits_of_nonneg (by decide) (by decide)
  have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have h0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  have hd := fun g vs (hb : isBuiltinMethod "Float" g = true) =>
    dispatch_float (c := c) (st := { st with env := [("x", .float x)] }) (table ms n) x g vs hb
  simp only [hd "nan?" [] (by decide), evalSend_float_nan, isNaN_eq_cmp_none, liftE_ok, bindO_ok]
  rcases h : cmpFloat x posZero with _ | o
  · simp [Value.truthy, signVal]
  · cases o <;> simp [h, Value.truthy, lit_run h1, lit_run hm1, lit_run h0, signVal, RubyM.bind_run, var_run, Env.lookup,
      hd "positive?" [] (by decide), hd "negative?" [] (by decide), evalSend_float_positive, evalSend_float_negative,
      lt_posZero_left, lt_posZero_right, liftE_ok]

/-- **kind の仕様**: `kind(x)` は、NaN なら `:nan`、無限大なら `:infinite`、それ以外（有限の値）なら `:finite` を返し、
状態を変えない（どちらのモードでも）。`finite?` が NaN でも無限大でもないことと同じなので、場合はちょうど3つに分かれる。 -/
theorem kind_call (ms : Methods) (hf : ms.find? "kind" = some FloatQueries.«kind») (x : Float.Model) (n : Nat)
    (c : Ctx) (st : St) :
    table ms (n + 1) "kind" [.float x] c st =
      (.ok (.sym (if x.isNaN then "nan" else if x.isInf then "infinite" else "finite")), st) := by
  refine table_call_pure { st with env := [("x", .float x)] } hf rfl ?_ rfl
  rw [FloatQueries.Code.«kind_eq»]
  simp only [FloatQueries.Code.«kind», FloatQueries.«kind», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  have hd := fun g vs (hb : isBuiltinMethod "Float" g = true) =>
    dispatch_float (c := c) (st := { st with env := [("x", .float x)] }) (table ms n) x g vs hb
  simp only [hd "finite?" [] (by decide), evalSend_float_finite, isFinite_eq, liftE_ok, bindO_ok]
  cases hn : x.isNaN <;> cases hi : x.isInf <;>
    simp [Value.truthy, symLit_run, RubyM.bind_run, var_run, Env.lookup, hd "nan?" [] (by decide), evalSend_float_nan,
      liftE_ok, hn]

/-- **safe_div の仕様**: `safe_div(x, y)`（y が 0 なら nil、そうでなければ `x.div(y)`）の値は、y が `0.0`・`-0.0` なら nil、
そうでなければ `x / y` を床で Integer にした値（`floor` と同じ `floatToInt`）。その値 `v` が求まるとき（NaN・無限大の
FloatDomainError や、Spinel モードで int64 に収まらない RangeError にならないとき `hv`）、呼び出しは `v` を返し状態を変えない。
`x.div(y)` の ZeroDivisionError は起きない。 -/
theorem safe_div_call (ms : Methods) (hf : ms.find? "safe_div" = some FloatQueries.«safe_div») (x y : Float.Model) (n : Nat)
    (c : Ctx) (st : St) {v : Value}
    (hv : (if isZero y then .ok .nil else floatToInt c.mode .floor (x / y)) = (.ok v : Except Error Value)) :
    table ms (n + 1) "safe_div" [.float x, .float y] c st = (.ok v, st) := by
  refine table_call_pure { st with env := [("x", .float x), ("y", .float y)] } hf rfl ?_ rfl
  rw [FloatQueries.Code.«safe_div_eq»]
  have hd := fun w g vs (hb : isBuiltinMethod "Float" g = true) =>
    dispatch_float (c := c) (st := { st with env := [("x", .float x), ("y", .float y)] }) (table ms n) w g vs hb
  simp only [FloatQueries.Code.«safe_div», FloatQueries.«safe_div», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, show ("y" == "x") = false by decide, hd y "zero?" [] (by decide),
    evalSend_float_zero, liftE_ok]
  cases hz : isZero y
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hv
    simp only [Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup, List.lookup,
      beq_self_eq_true]
    simp only [bindO_ok, List.lookup, show ("y" == "x") = false by decide, beq_self_eq_true]
    rw [hd x "div" [.float y] (by decide), evalSend_float_div]
    simp [floatDivE, Value.toFloat?, hz, hv, liftE_ok]
  · simp only [hz, ite_true] at hv
    cases hv
    simp [Value.truthy]

end SpinelSem.Specs.FloatQueries
