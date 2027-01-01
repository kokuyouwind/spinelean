import SpinelSem.RegexOps

/-!
# 先読み・後読み・後方参照の照合の補題

docs/decisions/2026-12-13-regexp-lookaround.md。`reM` の先読み（`ahead`）・後読み（`behind`）・後方参照（`bref`）が、
文字を読み進めない（続きをいまの位置で呼ぶ）ことと、後読み・後方参照の当たらない場合を確かめる。
-/

namespace SpinelSem

/-- 肯定の先読みは文字を読み進めない: 中身が当たったら、続きをいまの位置 i で（中で当たった組とともに）呼ぶ。 -/
theorem reM_ahead_pos_ok (cx : ReCtx) (fuel : Nat) (a : ReNode) (i : Nat) (caps c : ReCaps) (j : Nat)
    (k : Nat → ReCaps → MRes) (h : reM cx fuel a i caps (fun j c => .ok j c) = .ok j c) :
    reM cx (fuel + 1) (.ahead false a) i caps k = k i c := by
  simp [reM, h]

/-- 否定の先読みは、中身が当たらなければ続きをいまの位置 i で、組を変えずに呼ぶ。 -/
theorem reM_ahead_neg_fail (cx : ReCtx) (fuel : Nat) (a : ReNode) (i : Nat) (caps : ReCaps)
    (k : Nat → ReCaps → MRes) (h : reM cx fuel a i caps (fun j c => .ok j c) = .fail) :
    reM cx (fuel + 1) (.ahead true a) i caps k = k i caps := by
  simp [reM, h]

/-- 否定の先読みは、中身が当たれば当たらない。 -/
theorem reM_ahead_neg_ok (cx : ReCtx) (fuel : Nat) (a : ReNode) (i : Nat) (caps c : ReCaps) (j : Nat)
    (k : Nat → ReCaps → MRes) (h : reM cx fuel a i caps (fun j c => .ok j c) = .ok j c) :
    reM cx (fuel + 1) (.ahead true a) i caps k = .fail := by
  simp [reM, h]

/-- 後読みの枝の長さが、いまの位置より長ければ（先頭より前に戻る）、肯定の後読みは当たらない。 -/
theorem reM_behind_pos_short (cx : ReCtx) (fuel : Nat) (len : Nat) (a : ReNode) (i : Nat) (caps : ReCaps)
    (k : Nat → ReCaps → MRes) (h : i < len) :
    reM cx (fuel + 1) (.behind false len a) i caps k = .fail := by
  simp [reM, Nat.not_le.mpr h]

/-- 同じとき、否定の後読みは続きをいまの位置で呼ぶ。 -/
theorem reM_behind_neg_short (cx : ReCtx) (fuel : Nat) (len : Nat) (a : ReNode) (i : Nat) (caps : ReCaps)
    (k : Nat → ReCaps → MRes) (h : i < len) :
    reM cx (fuel + 1) (.behind true len a) i caps k = k i caps := by
  simp [reM, Nat.not_le.mpr h]

/-- 肯定の後読みは文字を読み進めない: 枝が長さの分だけ戻った位置から当たれば、続きをいまの位置 i で、組を変えずに呼ぶ。 -/
theorem reM_behind_pos_ok (cx : ReCtx) (fuel : Nat) (len : Nat) (a : ReNode) (i : Nat) (caps c : ReCaps) (j : Nat)
    (k : Nat → ReCaps → MRes) (hl : len ≤ i)
    (h : reM cx fuel a (i - len) caps (fun j c => if j == i then .ok j c else .fail) = .ok j c) :
    reM cx (fuel + 1) (.behind false len a) i caps k = k i caps := by
  simp only [beq_iff_eq] at h
  simp [reM, hl, h]

/-- 当たっていない組への後方参照は当たらない。 -/
theorem reM_bref_unset (cx : ReCtx) (fuel : Nat) (g i : Nat) (caps : ReCaps) (k : Nat → ReCaps → MRes)
    (h : caps[g]? = some none) :
    reM cx (fuel + 1) (.bref g) i caps k = .fail := by
  simp [reM, h]

/-- 組の数より大きい番号の後方参照を含む正規表現は読まない（Onigmo は断るか8進数に読む）。 -/
theorem reParse_bref_out_of_range : reParse "(a)\\2" = none := by decide +kernel

/-- `{n}?` は「`{n}` を0回か1回」: `/a{2}?/` は空の文字列にも当たる（Onigmo の Ruby の構文）。 -/
theorem reParse_exact_opt_empty :
    ((reParse "a{2}?").map (fun (n, ns) => reMatchAt n ns.length ⟨[], false, false⟩ 0)) = some (.ok 0 [none]) := by
  decide +kernel

end SpinelSem
