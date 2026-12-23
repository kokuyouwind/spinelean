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

/-! ## 鍵の木

名前の一覧を鍵の順に並べた二分木。1000 件の表でも 10 回ほどの自然数の比較で引ける。木はマクロが一覧から作るリテラルで、
一覧と合っていることは、並んでいることを使わずに、一覧の全部の鍵を引いてみて確かめる（`BuiltinIndex.lean`）。 -/

/-- 鍵 `k` に値 `v` を結ぶ二分木。 -/
inductive KeyTree where
  | leaf
  | node (l : KeyTree) (k v : Nat) (r : KeyTree)

/-- 鍵 `k` の値。 -/
def KeyTree.find? (k : Nat) : KeyTree → Option Nat
  | .leaf => none
  | .node l a v r => bif k.beq a then some v else bif k.ble a then l.find? k else r.find? k

/-- 鍵 `k` があるか。 -/
def KeyTree.mem (k : Nat) : KeyTree → Bool
  | .leaf => false
  | .node l a _ r => bif k.beq a then true else bif k.ble a then l.mem k else r.mem k

/-- 木にある鍵と値の組。 -/
def KeyTree.toList : KeyTree → List (Nat × Nat)
  | .leaf => []
  | .node l a v r => l.toList ++ (a, v) :: r.toList

/-- 鍵の昇順の並びからつり合った木を作る（マクロだけが使う）。 -/
def KeyTree.ofSorted (a : Array (Nat × Nat)) : Nat → Nat → Nat → KeyTree
  | 0, _, _ => .leaf
  | d + 1, i, j =>
    if h : i < j ∧ j ≤ a.size then
      let m := (i + j) / 2
      have : m < a.size := by omega
      .node (ofSorted a d i m) a[m].1 a[m].2 (ofSorted a d (m + 1) j)
    else .leaf

/-- 鍵と値の組の並びから木を作る。同じ鍵は前にある組を使う（マクロだけが使う）。 -/
def KeyTree.build (l : List (Nat × Nat)) : KeyTree :=
  let a := (l.foldl (fun (acc : List (Nat × Nat)) p => if acc.any (·.1 == p.1) then acc else p :: acc) []).mergeSort (·.1 ≤ ·.1)
  .ofSorted a.toArray 64 0 a.length

/-- 木のリテラルの構文。 -/
def KeyTree.quote : KeyTree → Lean.MacroM (Lean.TSyntax `term)
  | .leaf => `(KeyTree.leaf)
  | .node l k v r => do `(KeyTree.node $(← l.quote) (nat_lit $(Lean.quote k)) (nat_lit $(Lean.quote v)) $(← r.quote))

end SpinelSem
