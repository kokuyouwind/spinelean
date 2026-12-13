import SpinelSem.RegexOps

/-!
# 中に書くオプションの照合の補題

docs/decisions/2026-12-14-regexp-inline-options.md。`(?imx-imx:…)`・`(?imx-imx)` を読んだ木 `opt` が、中身だけを
変えたオプションで照合し（続きは外のオプションのまま）、`(?i)` が囲む組の終わりまで（後ろの `|` の枝も）にかかることを確かめる。
-/

namespace SpinelSem

/-- `opt` は中身だけを、`some` で書いたオプションに変えて照合する。続き k はそのまま渡す（k の中は外のオプション）。 -/
theorem reM_opt (cx : ReCtx) (fuel : Nat) (ic ml : Option Bool) (a : ReNode) (i : Nat) (caps : ReCaps)
    (k : Nat → ReCaps → MRes) :
    reM cx (fuel + 1) (.opt ic ml a) i caps k =
      reM { cx with icase := ic.getD cx.icase, multi := ml.getD cx.multi } fuel a i caps k := by
  simp [reM]

/-- 何も変えない `opt`（`(?x:…)` など）は、中身をそのまま照合するのと同じ。 -/
theorem reM_opt_none (cx : ReCtx) (fuel : Nat) (a : ReNode) (i : Nat) (caps : ReCaps) (k : Nat → ReCaps → MRes) :
    reM cx (fuel + 1) (.opt none none a) i caps k = reM cx fuel a i caps k := by
  simp [reM]

/-- `/a(?i)b|c/` は `a(?i:b|c)`: `"aC"` には当たる（`(?i)` は後ろの `|` の枝にもかかる。Onigmo）。 -/
theorem reParse_inline_icase_alt_hit :
    ((reParse "a(?i)b|c").map (fun (n, ns) => reSearch n ns.length ⟨['a', 'C'], false, false⟩ 0)) =
      some (some (some [some (0, 2)])) := by
  decide +kernel

/-- `/a(?i)b|c/` は `"C"` には当たらない（`|` の右の枝も `a` の後ろ）。 -/
theorem reParse_inline_icase_alt_miss :
    ((reParse "a(?i)b|c").map (fun (n, ns) => reSearch n ns.length ⟨['C'], false, false⟩ 0)) = some (some none) := by
  decide +kernel

/-- `(?-i:…)` はリテラルの `i` を中だけ外す: `/a(?-i:b)/i` は `"Ab"` に当たる。 -/
theorem reParse_inline_icase_off_hit :
    ((reParse "a(?-i:b)").map (fun (n, ns) => reSearch n ns.length ⟨['A', 'b'], true, false⟩ 0)) =
      some (some (some [some (0, 2)])) := by
  decide +kernel

/-- `/a(?-i:b)/i` は `"AB"` には当たらない。 -/
theorem reParse_inline_icase_off_miss :
    ((reParse "a(?-i:b)").map (fun (n, ns) => reSearch n ns.length ⟨['A', 'B'], true, false⟩ 0)) = some (some none) := by
  decide +kernel

/-- `imx` でないオプションの文字（`(?a)` など）は読まない。 -/
theorem reParse_inline_unknown_flag : reParse "(?a)b" = none := by decide +kernel

end SpinelSem
