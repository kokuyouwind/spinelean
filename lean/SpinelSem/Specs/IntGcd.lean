import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntGcd
import SpinelSem.ExcLemmas

/-!
# tests/programs/int_gcd.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntGcd.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntGcd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntGcd.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntGcd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_gcd.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntGcd.program =
      { stdout := "6\n6\n7\n12\n12\n0\n[6, 36]\nnot an integer\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階39: Spinel の builtins/integer.rb の gcd・lcm

docs/decisions/2026-12-02-raise-rescue-defaults.md。Spinel 自身の Ruby で書いた `Integer#gcd`・`Integer#lcm` の本体
（受け手を第1引数 `x` にしたもの）について、次を示す。

- `int_gcd_call`: 整数 x, y について、`int_gcd(x, y)` は `Int.gcd x y` を返し、状態を変えない
- `int_gcd_type_error`: Integer でない y（`is_a?(Integer)` が偽の値）について、`int_gcd(x, y)` は TypeError「not an integer」で止まる
- `int_lcm_call`: 整数 x, y について、`int_lcm(x, y)` は `Int.lcm x y` を返し、状態を変えない

前提: Spinel モードでは `-x`・`-y` が int64 に収まる（x, y が int64 の最小値でない）。lcm は結果も int64 に収まる。
while の回数の上限 `c.fuel` は |y| より大きい。
-/

/-- `int_gcd` の while を回しているときのローカル変数（a, b は非負）。 -/
def gcdSt (st : St) (x y : Int) (a b : Nat) : St :=
  { st with env := [("b", .int b), ("a", .int a), ("x", .int x), ("other", .int y)] }

/-- `int_gcd` の while（`a, b = b, a % b` を b が 0 になるまで）は、a, b を `Nat.gcd a b`, 0 にして終わる。 -/
theorem int_gcd_loop (x y : Int) (c : Ctx) (st : St) (a b : Nat) (hb : Fits c.mode (b : Int)) (hfuel : b < c.fuel) :
    whileM (do binop .ne (← var "b") (← lit 0)) (do
        masgnM [(.var "a"), (.var "b")] [← var "b", ← binop .mod (← var "a") (← var "b")]) c (gcdSt st x y a b)
      = (.ok .nil, gcdSt st x y (Nat.gcd a b) 0) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  generalize hW : whileM _ _ c (gcdSt st x y a b) = W
  let μ : St → Nat := fun s' => match s'.env.lookup "b" with
    | .int i => i.toNat
    | _ => 0
  have hres := whileM_inv_eq hW (fun s' => ∃ a' b', b' ≤ b ∧ Nat.gcd a' b' = Nat.gcd a b ∧ s' = gcdSt st x y a' b')
    (fun s' => s' = gcdSt st x y (Nat.gcd a b) 0) μ ?step ⟨a, b, by omega, rfl, rfl⟩
    (by simp [μ, gcdSt, Env.lookup_cons]; omega)
  case step =>
    clear hW
    rintro s' ⟨a', b', hb', hg, rfl⟩
    refine ⟨.bool (decide (((b' : Nat) : Int) ≠ 0)), gcdSt st x y a' b', ?_, ?_, ?_⟩
    · simp [gcdSt, rubym, lit_run h0]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hb0 : 0 < b' := by omega
      have hmod : Int.fmod ((a' : Nat) : Int) ((b' : Nat) : Int) = ((a' % b' : Nat) : Int) :=
        (Int.ofNat_fmod a' b').symm
      have hlt : a' % b' < b' := Nat.mod_lt _ hb0
      have hfit : Fits c.mode ((a' % b' : Nat) : Int) := by
        rcases hb with h | ⟨_, h2⟩
        · exact .inl h
        · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
      refine ⟨.nil, gcdSt st x y b' (a' % b'), ?_, ⟨b', a' % b', by omega, ?_, rfl⟩, ?_⟩
      · simp [gcdSt, rubym, Env.set, evalBinOp_mod (show ((b' : Nat) : Int) ≠ 0 by omega) (hmod ▸ hfit), hmod]
      · rw [← hg, Nat.gcd_comm b' (a' % b'), ← Nat.gcd_rec, Nat.gcd_comm]
      · simp [μ, gcdSt, Env.lookup_cons]; omega
    · intro hf
      simp only [truthy_bool, decide_eq_false_iff_not, Decidable.not_not] at hf
      have : b' = 0 := by omega
      subst this
      simp at hg
      rw [hg]
  obtain ⟨s', rfl, rfl⟩ := hres
  rfl

/-- `|x|` が収まるなら `x` も `-x` も収まる。 -/
theorem fits_of_natAbs {m : IntMode} {x : Int} (h : Fits m (x.natAbs : Int)) : Fits m x ∧ Fits m (-x) := by
  rcases h with h | ⟨_, h2⟩
  · exact ⟨.inl h, .inl h⟩
  · have hmax : int64Max = 9223372036854775807 := rfl
    constructor <;> refine .inr ⟨?_, ?_⟩ <;> simp only [int64Min, hmax] at * <;> omega

/-- **`int_gcd(x, y)` の仕様**: 整数 x, y について、呼び出しは `Int.gcd x y` を返し、状態を変えない
（|x|, |y| がモードの範囲に収まり、|y| が while の上限 `c.fuel` より小さい）。 -/
theorem int_gcd_call (ms : Methods) (hms : ms.find? "int_gcd" = some IntGcd.«int_gcd») (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hfuel : y.natAbs < c.fuel) :
    table ms (k + 1) "int_gcd" [.int x, .int y] c st = (.ok (.int (Int.gcd x y : Int)), st) := by
  refine table_call_pure (m := IntGcd.«int_gcd») (gcdSt st x y (Int.gcd x y) 0) hms rfl ?_ rfl
  rw [IntGcd.Code.«int_gcd_eq»]
  have hp : IntGcd.«int_gcd».params = ["x", "other"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have hnx := (fits_of_natAbs hx).2
  have hny := (fits_of_natAbs hy).2
  have hloop := int_gcd_loop x y c st x.natAbs y.natAbs hy hfuel
  simp only [gcdSt] at hloop
  by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0 <;>
  simp [IntGcd.Code.«int_gcd», hp, rubym, List.lookup, lit_run h0,
    hx0, hy0, negM_run hnx, negM_run hny, Env.set, gcdSt]
  all_goals
    rw [show ((x.natAbs : Nat) : Int) = (if x < 0 then -x else x) by split <;> omega,
      show ((y.natAbs : Nat) : Int) = (if y < 0 then -y else y) by split <;> omega] at hloop
    simp only [hx0, hy0, ite_true, ite_false] at hloop
    rw [hloop]
    simp [Env.lookup, List.lookup, Int.gcd]

/-- **`int_gcd(x, y)` の TypeError**: `is_a?(Integer)` が偽の値 y（Float・String・nil など）について、呼び出しは
TypeError「not an integer」で止まり、状態を変えない。 -/
theorem int_gcd_type_error (ms : Methods) (hms : ms.find? "int_gcd" = some IntGcd.«int_gcd») (k : Nat) (x y : Value)
    (hy : isAV y "Integer" = false) (c : Ctx) (st : St) :
    table ms (k + 1) "int_gcd" [x, y] c st = (.error (.exc "TypeError" "not an integer"), st) := by
  have hp : IntGcd.«int_gcd».params = ["x", "other"] := rfl
  rw [table_call_error (e := .exc "TypeError" "not an integer") (st2 := { st with env := IntGcd.«int_gcd».params.zip [x, y] })
    hms rfl ?_]
  · rfl
  · rw [IntGcd.Code.«int_gcd_eq»]
    simp [IntGcd.Code.«int_gcd», hp, rubym, List.lookup, hy]

/-- **`int_lcm(x, y)` の仕様**: 整数 x, y について、呼び出しは `Int.lcm x y` を返し、状態を変えない
（|x|, |y| と `Int.lcm x y` がモードの範囲に収まり、|y| が while の上限 `c.fuel` より小さい）。 -/
theorem int_lcm_call (ms : Methods) (hmg : ms.find? "int_gcd" = some IntGcd.«int_gcd»)
    (hml : ms.find? "int_lcm" = some IntGcd.«int_lcm») (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hl : Fits c.mode (Int.lcm x y : Int)) (hfuel : y.natAbs < c.fuel) :
    table ms (k + 2) "int_lcm" [.int x, .int y] c st = (.ok (.int (Int.lcm x y : Int)), st) := by
  have hp : IntGcd.«int_lcm».params = ["x", "other"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have hnx := (fits_of_natAbs hx).2
  have hny := (fits_of_natAbs hy).2
  have hg := fun s => int_gcd_call ms hmg k x y c s hx hy hfuel
  by_cases hz : x = 0 ∨ y = 0
  · refine table_call_pure (m := IntGcd.«int_lcm») { st with env := [("x", .int x), ("other", .int y)] } hml rfl ?_ rfl
    rw [IntGcd.Code.«int_lcm_eq»]
    have hl0 : Int.lcm x y = 0 := by rcases hz with rfl | rfl <;> simp
    rcases hz with rfl | rfl <;>
    simp [IntGcd.Code.«int_lcm», hp, rubym, List.lookup, orM_run, lit_run h0, hl0] <;>
    (try (intro h1 h2; exact absurd h1 h2))
  · obtain ⟨n, hxn⟩ := Int.eq_nat_or_neg x
    obtain ⟨p, hyp⟩ := Int.eq_nat_or_neg y
    have hxa : x.natAbs = n := by rcases hxn with rfl | rfl <;> simp
    have hya : y.natAbs = p := by rcases hyp with rfl | rfl <;> simp
    have hn : 0 < n := by rcases hxn with rfl | rfl <;> omega
    have hp0 : 0 < p := by rcases hyp with rfl | rfl <;> omega
    have hgpos : 0 < Int.gcd x y := Nat.gcd_pos_of_pos_left _ (by omega)
    have hlcm : (Int.lcm x y : Int) = ((n / Int.gcd x y : Nat) : Int) * (p : Int) := by
      simp only [Int.lcm, Nat.lcm, Int.gcd]
      rw [← Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _), hxa, hya]
      simp
    generalize Int.gcd x y = G at hgpos hlcm hg
    have hdiv : evalBinOp c.mode .div (.int n) (.int G) = .ok (.int ((n / G : Nat) : Int)) := by
      have := evalBinOp_div_nat (m := c.mode) n (G : Int) (by omega) (hxa ▸ hx)
      simpa using this
    have hmul : evalBinOp c.mode .mul (.int ((n / G : Nat) : Int)) (.int p) = .ok (.int (((n / G : Nat) : Int) * p)) :=
      evalBinOp_mul (hlcm ▸ hl)
    push_cast at hmul
    refine table_call_pure (m := IntGcd.«int_lcm»)
      { st with env := [("b", .int p), ("a", .int n), ("g", .int G), ("x", .int x), ("other", .int y)] }
      hml rfl ?_ rfl
    rw [IntGcd.Code.«int_lcm_eq», hlcm]
    have hn1 : ¬ ((n : Int) < 0) := by omega
    have hn2 : -(n : Int) < 0 := by omega
    have hp1 : ¬ ((p : Int) < 0) := by omega
    have hp2 : -(p : Int) < 0 := by omega
    rcases hxn with rfl | rfl <;> rcases hyp with rfl | rfl <;>
    simp [hn1, hn2, hp1, hp2, IntGcd.Code.«int_lcm», hp, rubym, List.lookup, orM_run, lit_run h0, hg, negM_run hnx, negM_run hny, Env.set,
      hdiv, hmul, hn, hp0, Nat.pos_iff_ne_zero.mp hn, Nat.pos_iff_ne_zero.mp hp0]

end SpinelSem.Specs.IntGcd
