import SpinelSem.RegexOps

/-!
# 正しくない正規表現・条件つきの組・`\K` の補題

docs/decisions/2027-01-01-regexp-syntax-rest.md。RegexpError にするのは照合できない正規表現だけであること、`(?(g)a|b)` が組 g だけで枝を
選ぶこと、`\K` を含まない正規表現では当たった場所をそのまま返すことを確かめる。
-/

namespace SpinelSem

/-- **RegexpError の文がある正規表現は、読めない。** 照合できる正規表現を例外にすることはない。 -/
theorem reCompile_of_badMsg (src : String) (o : Int) (m : String) (h : reBadMsg src o = some m) : reCompile src o = none := by
  unfold reBadMsg at h
  unfold reCompile
  split at h
  · next hc => simp [hc, Except.toOption]
  · simp at h

/-- 組 g が当たっていれば、`(?(g)a|b)` は a。 -/
theorem reM_cond_set (cx : ReCtx) (fuel g : Nat) (a b : ReNode) (i : Nat) (caps : ReCaps) (k : Nat → ReCaps → MRes) (p : Nat × Nat)
    (h : caps[g]? = some (some p)) : reM cx (fuel + 1) (.cond g a b) i caps k = reM cx fuel a i caps k := by
  simp [reM, h]

/-- 組 g が当たっていなければ、`(?(g)a|b)` は b。 -/
theorem reM_cond_unset (cx : ReCtx) (fuel g : Nat) (a b : ReNode) (i : Nat) (caps : ReCaps) (k : Nat → ReCaps → MRes)
    (h : caps[g]? = some none) : reM cx (fuel + 1) (.cond g a b) i caps k = reM cx fuel b i caps k := by
  simp [reM, h]

/-- `\G` は、探し始めた位置 p だけで当たる。 -/
theorem reM_gpos (cx : ReCtx) (fuel p i : Nat) (caps : ReCaps) (k : Nat → ReCaps → MRes) :
    reM cx (fuel + 1) (.gpos p) i caps k = if i = p then k i caps else .fail := by
  simp [reM]

/-- `\K` を含まない正規表現は、当たった場所も組もそのまま返す。 -/
theorem ReProg.keepFix_of_plain (p : ReProg) (caps : ReCaps) (h : p.hasK = false) : p.keepFix caps = caps := by
  simp [ReProg.keepFix, h]

/-- `\K` を含まない正規表現では、`=~` を止めない。 -/
theorem ReProg.keepMoves_of_plain (p : ReProg) (s : List Char) (h : p.hasK = false) : p.keepMoves s = false := by
  simp [ReProg.keepMoves, h]

end SpinelSem
