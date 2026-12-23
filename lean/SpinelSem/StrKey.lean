/-!
# 文字列の数値の鍵

カーネルは文字列の比較（`String.decEq`）を UTF-8 のバイトの並びまで開いて計算するので、長さ 20 ほどの名前1つに約 3 ミリ秒かかる。
自然数の比較は多倍長整数で直接計算する。名前の表を引くところでは、名前を自然数の鍵（`strKey`）にして比べる
（docs/decisions/2026-12-23-builtin-table-keys.md）。鍵が等しいことと文字列が等しいことは同じ（`strKey_inj`・`strKey_beq`）。
-/

namespace SpinelSem

/-- バイトの並びを1つの自然数にする（256 進。先頭に 1 を置くので、長さも決まる）。 -/
def bytesKey (l : List UInt8) (a : Nat := 1) : Nat := l.foldl (fun a b => a * 256 + b.toNat) a
/-- 文字列の鍵。`Nat` の比較はカーネルが多倍長整数で直接計算するので、鍵の比較は文字列の比較よりずっと速い。 -/
def strKey (s : String) : Nat := bytesKey s.toByteArray.data.toList

theorem bytesKey_append (l r : List UInt8) (a : Nat) : bytesKey (l ++ r) a = bytesKey r (bytesKey l a) := by
  simp [bytesKey, List.foldl_append]

theorem bytesKey_snoc (l : List UInt8) (b : UInt8) : bytesKey (l ++ [b]) = bytesKey l * 256 + b.toNat := by
  rw [bytesKey_append]; rfl

theorem bytesKey_pos (l : List UInt8) : 1 ≤ bytesKey l := by
  have : ∀ (l : List UInt8) (a : Nat), 1 ≤ a → 1 ≤ bytesKey l a := by
    intro l; induction l with
    | nil => intro a h; exact h
    | cons b l ih => intro a h; exact ih _ (by have : 256 ≤ a * 256 := by omega
                                               exact Nat.le_trans (by omega) (Nat.le_add_right _ _))
  exact this l 1 (Nat.le_refl _)

theorem bytesKey_rev_inj : ∀ (l r : List UInt8), bytesKey l.reverse = bytesKey r.reverse → l = r
  | [], [], _ => rfl
  | [], b :: r, h => by
    rw [List.reverse_cons, bytesKey_snoc] at h
    have := bytesKey_pos r.reverse; simp [bytesKey] at h this; omega
  | a :: l, [], h => by
    rw [List.reverse_cons, bytesKey_snoc] at h
    have := bytesKey_pos l.reverse; simp [bytesKey] at h this; omega
  | a :: l, b :: r, h => by
    rw [List.reverse_cons, List.reverse_cons, bytesKey_snoc, bytesKey_snoc] at h
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have h1 : a.toNat = b.toNat := by omega
    have h2 : bytesKey l.reverse = bytesKey r.reverse := by omega
    rw [bytesKey_rev_inj l r h2, UInt8.toNat_inj.mp h1]

theorem strKey_inj {a b : String} (h : strKey a = strKey b) : a = b := by
  have := bytesKey_rev_inj a.toByteArray.data.toList.reverse b.toByteArray.data.toList.reverse (by simpa [strKey] using h)
  have h2 : a.toByteArray.data.toList = b.toByteArray.data.toList := by simpa using this
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h2))

theorem strKey_beq (a b : String) : (a == b) = (strKey a).beq (strKey b) := by
  by_cases h : a = b
  · subst h; simp
  · have : strKey a ≠ strKey b := fun e => h (strKey_inj e)
    rw [beq_eq_false_iff_ne.mpr h, eq_comm, Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact this

end SpinelSem
