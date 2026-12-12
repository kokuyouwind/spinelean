import SpinelSem.RangeLemmas

/-!
# Integer の Range の問い合わせの続き（`eql?`・`count(v)`・`overlap?`）

docs/decisions/2026-12-12-range-methods.md。`evalSendMore` の `rangeEql`・`rangeCountArg`・`rangeOverlap` を開く補題と、
端を含まない2つの Range の `overlap?` が「始まりの大きいほうが終わりの小さいほうより前」と同じであること。
-/

namespace SpinelSem

instance enumBuiltin_range_eql : EnumBuiltin "Range" "eql?" false := ⟨by decide, by decide⟩
instance enumBuiltin_range_overlap : EnumBuiltin "Range" "overlap?" false := ⟨by decide, by decide⟩

variable {m : IntMode}

/-- `(a..b).eql?(c..d)`。 -/
theorem evalSend_range_eql (a b c d : Int) (x y : Bool) :
    evalSend m (.range a b x) "eql?" [.range c d y] = .ok (.bool (a == c && b == d && x == y)) := rfl

/-- `(a..b).count(k)`（k は Integer）は、k が範囲に入れば 1、入らなければ 0。 -/
theorem evalSend_range_count_int (a b k : Int) (x : Bool) :
    evalSend m (.range a b x) "count" [.int k] =
      .ok (.int (if decide (a ≤ k) && (if x then decide (k < b) else decide (k ≤ b)) then 1 else 0)) := rfl

/-- `(a..b).overlap?(c..d)`。 -/
theorem evalSend_range_overlap (a b c d : Int) (x y : Bool) :
    evalSend m (.range a b x) "overlap?" [.range c d y] = .ok (.bool (rangeOverlapInt a b x c d y)) := rfl

/-- **端を含まない Range どうしの `overlap?`**: `(a...b).overlap?(c...d)` は、両方が空でなく、`a < d` かつ `c < b` のとき
（始まりの大きいほうが終わりの小さいほうより前のとき）だけ真。 -/
theorem rangeOverlapInt_excl (a b c d : Int) :
    rangeOverlapInt a b true c d true = decide (a < b ∧ c < d ∧ a < d ∧ c < b) := by
  unfold rangeOverlapInt emptyRegion
  by_cases h : a < b ∧ c < d ∧ a < d ∧ c < b
  · simp [h] <;> omega
  · rw [decide_eq_false h]; simp <;> omega

end SpinelSem
