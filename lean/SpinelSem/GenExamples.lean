import SpinelSem.GenProof
import SpinelSem.GenRangeError

namespace SpinelSem.DSL.Examples

open SpinelSem (IntMode inInt64)

/-! # GenFn で書いた例（差分テストの対象にもする） -/

/-- 2回の再帰のフィボナッチ: `fib(n) = n < 2 ? n : fib(n - 1) + fib(n - 2)` -/
def fib : GenFn where
  name := "fib"
  params := ["n"]
  body := .ite (.lt (.var "n") (.lit 2)) (.var "n")
    (.add (.call (.cons (.sub (.var "n") (.lit 1)) .nil))
          (.call (.cons (.sub (.var "n") (.lit 2)) .nil)))

theorem fib_wf : fib.WF := by decide +kernel

/-- 入れ子の呼び出し（呼び出しの引数の中の呼び出し）の例: アッカーマン関数 -/
def ack : GenFn where
  name := "ack"
  params := ["m", "n"]
  body := .ite (.eq (.var "m") (.lit 0)) (.add (.var "n") (.lit 1))
    (.ite (.eq (.var "n") (.lit 0))
      (.call (.cons (.sub (.var "m") (.lit 1)) (.cons (.lit 1) .nil)))
      (.call (.cons (.sub (.var "m") (.lit 1))
        (.cons (.call (.cons (.var "m") (.cons (.sub (.var "n") (.lit 1)) .nil))) .nil))))

/-- int64 をあふれさせる差分テスト用の例: `pow2(n) = n == 0 ? 1 : pow2(n - 1) * 2` -/
def pow2 : GenFn where
  name := "pow2"
  params := ["n"]
  body := .ite (.eq (.var "n") (.lit 0)) (.lit 1)
    (.mul (.call (.cons (.sub (.var "n") (.lit 1)) .nil)) (.lit 2))

theorem ack_wf : ack.WF := by decide +kernel
theorem pow2_wf : pow2.WF := by decide +kernel

/-- 参照用の素朴なフィボナッチ（Lean の関数）。 -/
def fibSpec : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSpec n + fibSpec (n + 1)

theorem fibSpec_le_succ : (n : Nat) → fibSpec n ≤ fibSpec (n + 1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by simp only [fibSpec]; omega

theorem fibSpec_mono {a b : Nat} (h : a ≤ b) : fibSpec a ≤ fibSpec b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fibSpec_le_succ _)

/-- モデルは素朴なフィボナッチと一致する。`B` は途中の値の上限で、その範囲でモードの検査が通ることを仮定する
（CRuby モードではいつでも、Spinel モードでは `B = int64Max` で成り立つ）。 -/
theorem fib_den (m : IntMode) (B : Int) (hB : ∀ z : Int, 0 ≤ z → z ≤ B → chkM m z = some z)
    (h2 : 2 ≤ B) :
    (n : Nat) → (fibSpec n : Int) ≤ B → (n : Int) ≤ B →
    fib.denoteM m (n + 1) [(n : Int)] = some (fibSpec n : Int)
  | 0, _, _ => by
    simp [GenFn.denoteM, fib, GExpr.den, GCond.den, Env.get, hB 2 (by omega) h2, fibSpec]
  | 1, _, _ => by
    simp [GenFn.denoteM, fib, GExpr.den, GCond.den, Env.get, hB 2 (by omega) h2, fibSpec]
  | n + 2, hf, hn => by
    have hmono0 := fibSpec_mono (show n ≤ n + 2 by omega)
    have hmono1 := fibSpec_mono (show n + 1 ≤ n + 2 by omega)
    have ih1 := fib_den m B hB h2 (n + 1) (by omega) (by omega)
    have ih0 := fib.denoteM_mono (chkM_refl m) (n + 1) (n + 2) (by omega)
      (fib_den m B hB h2 n (by omega) (by omega))
    have e1 : ((n + 2 : Nat) : Int) - 1 = ((n + 1 : Nat) : Int) := by omega
    have e2 : ((n + 2 : Nat) : Int) - 2 = ((n : Nat) : Int) := by omega
    have c1 := hB ((n + 1 : Nat) : Int) (by omega) (by omega)
    have c2 := hB ((n : Nat) : Int) (by omega) (by omega)
    have cs := hB ((fibSpec (n + 1) : Int) + (fibSpec n : Int)) (by omega)
      (by simp only [fibSpec] at hf; omega)
    have hlt : decide (((n + 2 : Nat) : Int) < 2) = false := decide_eq_false (by omega)
    have ih1' : fib.denoteM m (n + 2) [((n + 1 : Nat) : Int)] = some (fibSpec (n + 1) : Int) := ih1
    rw [GenFn.denoteM]
    simp only [show fib.body = .ite (.lt (.var "n") (.lit 2)) (.var "n")
      (.add (.call (.cons (.sub (.var "n") (.lit 1)) .nil))
            (.call (.cons (.sub (.var "n") (.lit 2)) .nil))) from rfl,
      show fib.params = ["n"] from rfl, GExpr.den, GCond.den, GArgs.den, Env.get, List.zip, List.zipWith, List.lookup,
      bind, pure, Option.bind_some, Option.getD, beq_self_eq_true, hB 1 (by omega) (by omega),
      hB 2 (by omega) h2, hlt, e1, e2, c1, c2, ih1', ih0, fibSpec]
    simp only [Bool.false_eq_true, ↓reduceIte, cs]
    simp only [Option.some.injEq]
    omega

/-- どんな n でも、モデルは `fibSpec n` という値を持つ（停止する）。 -/
theorem fib_denotes (n : Nat) : fib.Denotes [(n : Int)] (fibSpec n : Int) :=
  ⟨n + 1, fib_den .cruby ((fibSpec n : Int) + n + 2) (fun _ _ _ => rfl) (by omega) n (by omega) (by omega)⟩

/-- 速く計算できるフィボナッチ（`fibSpec 92` の値をカーネルで計算するため）。 -/
def fibIter : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => fibIter k b (a + b)

theorem fibIter_eq : (k n : Nat) → fibIter k (fibSpec n) (fibSpec (n + 1)) = fibSpec (n + k)
  | 0, n => rfl
  | k + 1, n => by
    have h : fibSpec n + fibSpec (n + 1) = fibSpec (n + 2) := rfl
    simp only [fibIter, h]
    rw [fibIter_eq k (n + 1)]
    congr 1; omega

theorem fibSpec_92 : fibSpec 92 = 7540113804746346429 := by
  have := fibIter_eq 92 0
  simp only [Nat.zero_add] at this
  rw [← this]
  decide

theorem chkM_spinel_of_le (z : Int) (h0 : 0 ≤ z) (h : z ≤ SpinelSem.int64Max) : chkM .spinel z = some z := by
  have hmax : SpinelSem.int64Max = 9223372036854775807 := rfl
  have hmin : SpinelSem.int64Min = -9223372036854775808 := rfl
  simp only [chkM, chk, inInt64, Bool.and_eq_true, decide_eq_true_eq]
  simp only [show SpinelSem.int64Min ≤ z ∧ z ≤ SpinelSem.int64Max from ⟨by omega, h⟩, and_self, ↓reduceIte]

/-- n ≤ 92 なら、途中の値はすべて int64 に収まる（fib(93) は int64 を超える）。 -/
theorem fib_inRange (n : Nat) (h : n ≤ 92) : fib.InRange [(n : Int)] := by
  have hmax : SpinelSem.int64Max = 9223372036854775807 := rfl
  have hmin : SpinelSem.int64Min = -9223372036854775808 := rfl
  have hf : (fibSpec n : Int) ≤ SpinelSem.int64Max := by
    have := fibSpec_mono h
    rw [fibSpec_92] at this
    omega
  refine ⟨fun x hx => ?_, n + 1, ?_⟩
  · simp at hx; subst hx
    simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [GenFn.denoteChecked, fib_den .spinel SpinelSem.int64Max chkM_spinel_of_le (by decide) n hf
      (by omega)]
    rfl

/-- **生成した fib は、CRuby モードの意味論で、どんな n でも `fibSpec n` を出力する。** -/
theorem fib_codegen_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      SpinelSem.runProgram .cruby fuel (fib.program [(n : Int)]) = expected (fibSpec n : Int) :=
  gen_codegen_correct_cruby fib [(n : Int)] _ fib_wf rfl (fib_denotes n)

/-- **生成した fib は、Spinel モードの意味論で、n ≤ 92 なら `fibSpec n` を出力する。** -/
theorem fib_codegen_spinel (n : Nat) (h : n ≤ 92) :
    ∃ N, ∀ fuel, N ≤ fuel →
      SpinelSem.runProgram .spinel fuel (fib.program [(n : Int)]) = expected (fibSpec n : Int) :=
  gen_codegen_correct_spinel fib [(n : Int)] _ fib_wf rfl (fib_denotes n) (fib_inRange n h)

/-! ## ユークリッドの互除法（一般の再帰: 引数が「1 ずつ減る」形ではない） -/

/-- `gcd(a, b) = b == 0 ? a : gcd(b, a % b)` -/
def gcd : GenFn where
  name := "gcd"
  params := ["a", "b"]
  body := .ite (.eq (.var "b") (.lit 0)) (.var "a")
    (.call (.cons (.var "b") (.cons (.mod (.var "a") (.var "b")) .nil)))

theorem gcd_wf : gcd.WF := by decide +kernel

/-- `/` を使う例（差分テスト用）: 10 進の桁数 `digits(n) = n < 10 ? 1 : digits(n / 10) + 1` -/
def digits : GenFn where
  name := "digits"
  params := ["n"]
  body := .ite (.lt (.var "n") (.lit 10)) (.lit 1)
    (.add (.call (.cons (.div (.var "n") (.lit 10)) .nil)) (.lit 1))

theorem digits_wf : digits.WF := by decide +kernel

theorem env_ab_a (x y : Int) : Env.get [("a", x), ("b", y)] "a" = x := rfl
theorem env_ab_b (x y : Int) : Env.get [("a", x), ("b", y)] "b" = y := rfl

/-- 非負の入力では、モデルは `Nat.gcd` と一致する。深さは b + 1 で足りる（b は呼ぶたびに減る）。
`B` は fib と同じく途中の値の上限。 -/
theorem gcd_den (m : IntMode) (B : Int) (hB : ∀ z : Int, 0 ≤ z → z ≤ B → chkM m z = some z) :
    (b a : Nat) → (a : Int) ≤ B → (b : Int) ≤ B →
    gcd.denoteM m (b + 1) [(a : Int), (b : Int)] = some (Nat.gcd a b : Int)
  | 0, a, ha, hb => by
    simp [GenFn.denoteM, gcd, GExpr.den, GCond.den, Env.get, List.lookup, hB 0 (by omega) hb]
  | b + 1, a, ha, hb => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
    have ih := gcd.denoteM_mono (chkM_refl m) (a % (b + 1) + 1) (b + 1) (by omega)
      (gcd_den m B hB (a % (b + 1)) (b + 1) hb (by omega))
    have hfm : Int.fmod ((a : Nat) : Int) ((b + 1 : Nat) : Int) = ((a % (b + 1) : Nat) : Int) :=
      (Int.ofNat_fmod a (b + 1)).symm
    have hne : (((b + 1 : Nat) : Int) = 0) = False := by simp only [eq_iff_iff, iff_false]; omega
    have hg : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm a, Nat.gcd_rec (b + 1) a, Nat.gcd_comm]
    rw [GenFn.denoteM]
    simp only [show gcd.body = .ite (.eq (.var "b") (.lit 0)) (.var "a")
      (.call (.cons (.var "b") (.cons (.mod (.var "a") (.var "b")) .nil))) from rfl,
      show gcd.params = ["a", "b"] from rfl, GExpr.den, GCond.den, GArgs.den, env_ab_a, env_ab_b,
      List.zip, List.zipWith, bind, pure, Option.bind_some, hB 0 (by omega) (by omega),
      hne, decide_false, Bool.false_eq_true, ↓reduceIte, hfm,
      hB ((a % (b + 1) : Nat) : Int) (by omega) (by omega), ih, hg]
termination_by b => b

/-- 非負の整数 a, b なら、モデルは `Nat.gcd a b` という値を持つ（停止する）。 -/
theorem gcd_denotes (a b : Nat) : gcd.Denotes [(a : Int), (b : Int)] (Nat.gcd a b : Int) :=
  ⟨b + 1, gcd_den .cruby ((a : Int) + b) (fun _ _ _ => rfl) b a (by omega) (by omega)⟩

/-- a, b が int64 に収まる非負の整数なら、途中の値もすべて int64 に収まる。 -/
theorem gcd_inRange (a b : Nat) (ha : (a : Int) ≤ SpinelSem.int64Max) (hb : (b : Int) ≤ SpinelSem.int64Max) :
    gcd.InRange [(a : Int), (b : Int)] := by
  have hmax : SpinelSem.int64Max = 9223372036854775807 := rfl
  have hmin : SpinelSem.int64Min = -9223372036854775808 := rfl
  refine ⟨fun x hx => ?_, b + 1, ?_⟩
  · simp at hx
    rcases hx with rfl | rfl <;> simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · rw [GenFn.denoteChecked, gcd_den .spinel SpinelSem.int64Max chkM_spinel_of_le b a ha hb]
    rfl

/-- **生成した gcd は、CRuby モードの意味論で、非負の a, b に対して `Nat.gcd a b` を出力する。** -/
theorem gcd_codegen_cruby (a b : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      SpinelSem.runProgram .cruby fuel (gcd.program [(a : Int), (b : Int)]) = expected (Nat.gcd a b : Int) :=
  gen_codegen_correct_cruby gcd _ _ gcd_wf rfl (gcd_denotes a b)

/-- **生成した gcd は、Spinel モードの意味論で、int64 に収まる非負の a, b に対して `Nat.gcd a b` を出力する。** -/
theorem gcd_codegen_spinel (a b : Nat) (ha : (a : Int) ≤ SpinelSem.int64Max) (hb : (b : Int) ≤ SpinelSem.int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      SpinelSem.runProgram .spinel fuel (gcd.program [(a : Int), (b : Int)]) = expected (Nat.gcd a b : Int) :=
  gen_codegen_correct_spinel gcd _ _ gcd_wf rfl (gcd_denotes a b) (gcd_inRange a b ha hb)

/-! ## 範囲外: fib(93) 以上は Spinel で RangeError -/

theorem fibSpec_93 : fibSpec 93 = 12200160415121876738 := by
  have := fibIter_eq 93 0
  simp only [Nat.zero_add] at this
  rw [← this]
  decide

theorem fib_litsInRange : fib.LitsInRange := by decide +kernel

/-- n ≥ 93 なら、どの深さでも途中で int64 をあふれる（`fibSpec 93` は int64 の最大値を超える）。 -/
theorem fib_not_inRange (n : Nat) (h : 93 ≤ n) : ¬ fib.InRange [(n : Int)] := by
  rintro ⟨hxs, k, hs⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hr := fib.denoteChecked_inInt64 k hxs hw
  have hwc := fib.denoteM_mono chkM_spinel_cruby k k (Nat.le_refl _) hw
  obtain ⟨k', hk'⟩ := fib_denotes n
  have he := fib.denote_unique hk' hwc
  have hm := fibSpec_mono h
  rw [fibSpec_93] at hm
  have hmax : SpinelSem.int64Max = 9223372036854775807 := rfl
  simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq] at hr
  omega

/-- **生成した fib は、Spinel モードの意味論で、93 ≤ n（≤ int64 の最大値）なら何も出力せずに RangeError で止まる。** -/
theorem fib_codegen_spinel_overflow (n : Nat) (h1 : 93 ≤ n) (h2 : (n : Int) ≤ SpinelSem.int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      SpinelSem.runProgram .spinel fuel (fib.program [(n : Int)]) =
        { stdout := "", error := some (.exc "RangeError" msg) } := by
  have hmin : SpinelSem.int64Min = -9223372036854775808 := rfl
  refine gen_codegen_range_error_spinel fib [(n : Int)] _ fib_wf rfl fib_litsInRange ?_ (fib_denotes n)
    (fib_not_inRange n h1)
  intro x hx
  simp at hx; subst hx
  simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq]; omega

end SpinelSem.DSL.Examples
