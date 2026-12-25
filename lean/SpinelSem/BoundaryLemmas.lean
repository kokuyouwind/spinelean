import SpinelSem.EvalEqns
import Lean.Elab.Tactic.Simproc
import SpinelSem.SimpAttr

/-!
# 64ビットの境界の値の補題

docs/decisions/2026-12-24-boundary-ints.md。CRuby と Spinel は、添字や個数を C の `long` に変換する。意味論も、`long` に収まらない
Integer を渡すと RangeError にする（`longArgErr`）。ここには、その境界で意味論が決める値を置く。

- `inInt64_iff`・`inInt64_false_iff`: `long` に収まる・収まらないを、上限と下限の不等式で書いた形
- `arrIndexE_of_inInt64`・`arrIndexE_natCast`・`arrIndexE_big`: 配列の添字。収まる添字か、配列の中を指す添字なら値、
  収まらない添字なら RangeError（`arrIndexE_cases` は3つを合わせたもの）
- `strIndexE_*`: String の添字の同じ補題
-/

namespace SpinelSem

/-! ## `long` に収まる Integer -/

theorem inInt64_iff (n : Int) : inInt64 n = true ↔ (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) := by
  simp only [inInt64, int64Min, int64Max, Bool.and_eq_true]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩, fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

theorem inInt64_false_iff (n : Int) : inInt64 n = false ↔ (n < -9223372036854775808 ∨ 9223372036854775807 < n) := by
  have := inInt64_iff n
  cases h : inInt64 n <;> simp_all <;> omega

open Lean Meta Simp in
/-- 整数リテラルの `inInt64` を計算する。 -/
simproc [simp, rubym] inInt64_lit (inInt64 _) := fun e => do
  let some n ← getIntValue? e.appArg! | return .continue
  let b := decide (-9223372036854775808 ≤ n) && decide (n ≤ 9223372036854775807)
  return .done { expr := toExpr b, proof? := some (← mkDecideProof (← mkEq e (toExpr b))) }

/-! ## 配列の添字 -/

/-- 添字が `long` に収まれば、いままでの値（範囲の外なら nil）。 -/
theorem arrIndexE_of_inInt64 {xs : List Value} {i : Int} (h : inInt64 i = true) : arrIndexE xs i = .ok (arrIndex xs i) := by
  simp [arrIndexE, idxLong, h]

/-- 列の中を指す添字は、`long` に収まることを示さなくてよい。 -/
theorem idxLong_natCast {n i : Nat} (h : i < n) : idxLong n (i : Int) = true := by
  have h0 : ¬ (i : Int) < 0 := by omega
  simp [idxLong, normIndex, h0]
  omega

/-- 配列の中を指す 0 以上の添字なら、その要素。 -/
theorem arrIndexE_natCast {xs : List Value} {i : Nat} (h : i < xs.length) : arrIndexE xs (i : Int) = .ok xs[i] := by
  have h0 : ¬ (i : Int) < 0 := by omega
  rw [arrIndexE, idxLong_natCast h]
  simp [arrIndex, normIndex, h0, h]

/-- `arrIndexE_natCast` の、結論を `arrIndex` のままにした形（`simp` が使う）。 -/
theorem arrIndexE_of_lt {xs : List Value} {i : Nat} (h : i < xs.length) : arrIndexE xs (i : Int) = .ok (arrIndex xs i) := by
  rw [arrIndexE, idxLong_natCast h]
  rfl

/-- 添字の先に nil でない値があると分かっていれば、添字が `long` に収まることを示さなくてよい（配列の中を指しているから）。 -/
theorem arrIndexE_of_eq {xs : List Value} {i : Int} {v : Value} (h : arrIndex xs i = v) (hv : v ≠ .nil := by simp) :
    arrIndexE xs i = .ok v := by
  have hl : idxLong xs.length i = true := by
    rw [idxLong, Bool.or_eq_true]
    right
    rw [arrIndex] at h
    split at h
    · rename_i hr
      simpa using hr
    · exact absurd h.symm hv
  rw [arrIndexE, hl]
  simp [h]

/-- `long` に収まらない添字は RangeError（Ruby の配列の長さは `long` に収まる）。 -/
theorem arrIndexE_big {xs : List Value} {i : Int} (hl : xs.length ≤ 9223372036854775807) (h : inInt64 i = false) :
    arrIndexE xs i = .error longArgErr := by
  have hi := (inInt64_false_iff i).1 h
  have : idxLong xs.length i = false := by
    rw [idxLong, int64Ok_eq, h, Bool.false_or, normIndex, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    split <;> omega
  simp [arrIndexE, this]

/-- **配列の添字の境界**: `xs[i]` は、`long` に収まらない i なら RangeError、収まる i で -長さ ≤ i < 長さなら要素、ほかは nil。 -/
theorem arrIndexE_cases (xs : List Value) (i : Int) (hl : xs.length ≤ 9223372036854775807) :
    arrIndexE xs i =
      if i < -9223372036854775808 ∨ 9223372036854775807 < i then .error (.exc "RangeError" "bignum too big to convert into 'long'")
      else if -(xs.length : Int) ≤ i ∧ i < xs.length then .ok (xs.getD (if i < 0 then i + xs.length else i).toNat .nil)
      else .ok .nil := by
  split
  · rename_i h
    exact arrIndexE_big hl ((inInt64_false_iff i).2 h)
  · rename_i h
    rw [arrIndexE_of_inInt64 ((inInt64_iff i).2 (by omega)), arrIndex, normIndex]
    split <;> split <;> split <;> first | rfl | omega

/-! ## String の添字 -/

theorem strIndexE_of_inInt64 {s : String} {i : Int} (h : inInt64 i = true) : strIndexE s i = .ok (strIndex s i) := by
  simp [strIndexE, idxLong, h]

theorem strIndexE_natCast {s : String} {i : Nat} (h : i < s.toList.length) :
    strIndexE s (i : Int) = .ok (.str (String.singleton s.toList[i])) := by
  have h0 : ¬ (i : Int) < 0 := by omega
  rw [strIndexE, idxLong_natCast h]
  simp only [ite_true, strIndex, h0, ite_false]
  rw [ite_eq_left (by omega)]
  simp [List.getD, h]

/-- `strIndexE_natCast` の、結論を `strIndex` のままにした形（`simp` が使う）。 -/
theorem strIndexE_of_lt {s : String} {i : Nat} (h : i < s.toList.length) : strIndexE s (i : Int) = .ok (strIndex s i) := by
  rw [strIndexE, idxLong_natCast h]
  rfl

theorem strIndexE_big {s : String} {i : Int} (hl : s.toList.length ≤ 9223372036854775807) (h : inInt64 i = false) :
    strIndexE s i = .error longArgErr := by
  have hi := (inInt64_false_iff i).1 h
  have : idxLong s.toList.length i = false := by
    rw [idxLong, int64Ok_eq, h, Bool.false_or, normIndex, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    split <;> omega
  rw [strIndexE, this]
  rfl

/-- **String の添字の境界**: `s[i]` は、`long` に収まらない i なら RangeError、収まる i で -長さ ≤ i < 長さならその文字、ほかは nil。 -/
theorem strIndexE_cases (s : String) (i : Int) (hl : s.toList.length ≤ 9223372036854775807) :
    strIndexE s i =
      if i < -9223372036854775808 ∨ 9223372036854775807 < i then .error (.exc "RangeError" "bignum too big to convert into 'long'")
      else if -(s.toList.length : Int) ≤ i ∧ i < s.toList.length then
        .ok (.str (String.singleton (s.toList.getD (if i < 0 then i + s.toList.length else i).toNat 'a')))
      else .ok .nil := by
  split
  · rename_i h
    exact strIndexE_big hl ((inInt64_false_iff i).2 h)
  · rename_i h
    rw [strIndexE_of_inInt64 ((inInt64_iff i).2 (by omega)), strIndex]
    split <;> split <;> split <;> first | rfl | omega

/-! ## 個数の検査を式で書いたもの

`Enumerable` などの本体（意味論の式）で大きな個数を調べる部分。メソッドの本体を開く証明が名前を並べなくてよいように、`simp` で開く。 -/

attribute [simp, rubym] longErrE negCntE hugeCntE nminNegE nminHugeE nminHugeByE enumSizedE cycleLongE aryArgLongOutE structLongE

attribute [simp, rubym] arrIndexE_of_inInt64 arrIndexE_of_lt strIndexE_of_inInt64 strIndexE_of_lt


end SpinelSem
