import SpinelSem.RegexOps

/-!
# `m` のつく `.*` で始まる正規表現を探す位置

Onigmo は、先頭が `m` のつく `.*` の正規表現（`ReProg.startsOnly`）を、探し始めの位置だけで試す。`"ab".rindex(/.*b/m)` は nil になる。
Spinel はふつうに探す。docs/decisions/2027-01-01-object-show-order-keys.md
-/

namespace SpinelSem

/-- **Spinel モードでは、ふつうに探した答えのまま**。 -/
theorem pin_spinel (p : ReProg) (back : Bool) (s : List Char) (start : Nat) (r : Option (Option ReCaps)) :
    p.pin (some false) back s start r = r := by
  unfold ReProg.pin
  split <;> simp

/-- **探し始めの位置で当たったときは、どちらのモードでも同じ答え**。 -/
theorem pin_at_start (p : ReProg) (cruby : Option Bool) (back : Bool) (s : List Char) (start : Nat) (c : ReCaps)
    (h : (capWhole c).1 = start) : p.pin cruby back s start (some (some c)) = some (some c) := by
  simp [ReProg.pin, h]

/-- **CRuby モードで、後ろから探し始めの位置より前で当たったものは、`startsOnly` の正規表現なら「当たらない」になる**。 -/
theorem pin_back_gone (p : ReProg) (s : List Char) (start : Nat) (c : ReCaps) (hp : p.startsOnly = some true)
    (h : (capWhole c).1 ≠ start) : p.pin (some true) true s start (some (some c)) = some none := by
  simp [ReProg.pin, h, hp]

/-- `/.*b/m` は探し始めの位置だけ、`/.+b/m`・`/.*b|b/m`・`/(?<=a).*b/m`・`/.*b\z/m` はふつうに探す。 -/
theorem startsOnly_examples :
    (["(?m:.*b)", "(?m:.+b)", "(?m:.*b|b)", "(?m:(?<=a).*b)", "(?m:.*b)\\z"].map fun src =>
      (reParse src).map fun (n, ns) => ({ node := n, ng := ns.length, icase := false, multi := false } : ReProg).startsOnly) =
      [some (some true), some (some false), some (some false), some (some false), some (some false)] := by
  decide +kernel

end SpinelSem
