import SpinelSem.RestLemmas

/-!
# 同じオブジェクトかどうかで探すキーの補題

docs/decisions/2026-12-24-value-object-keys.md。`hash`・`eql?` を定義したクラスのオブジェクトをキーに渡すと、Hash はそのメソッドを呼ぶ
（`hashOwnKeyO`）。どちらも定義していないクラスのオブジェクトは、同じオブジェクトかどうかで探す（`hashSendO`）。

- `plainKeyOk h c`: クラス `c` のオブジェクトを Hash のキーにでき（`hashObjKeyOk`）、`c` は `hash`・`eql?` を定義していない
- `ownKeyArg_plain`: そのオブジェクトをキーに渡すメソッドは `hash`・`eql?` を呼ばない
- `keyInfo_append`・`keyInfo_set`: クラスの印でないものを足しても置き換えても、この2つは変わらない
-/

namespace SpinelSem

/-- クラス `c` のオブジェクトを Hash のキーにできるかと、`c` が `hash` か `eql?` を定義しているか。 -/
def keyInfo (h : Heap) (c : String) : Bool × Bool := (hashObjKeyOk h c, definesH h c "hash" || definesH h c "eql?")

/-- クラス `c` のオブジェクトは Hash のキーにでき、同じオブジェクトかどうかで探す（`hash`・`eql?` を定義していない）。 -/
def plainKeyOk (h : Heap) (c : String) : Bool := (keyInfo h c).1 && !(keyInfo h c).2

theorem keyInfo_append {h ys : Heap} (hys : ∀ o ∈ ys, o.noMark) (c : String) : keyInfo (h ++ ys) c = keyInfo h c := by
  simp only [keyInfo, hashObjKeyOk_append hys, definesH_append_noMark hys]

theorem keyInfo_set {h : Heap} {a : Nat} {o o' : HeapObj} (ha : h[a]? = some o) (ho : o.noMark) (ho' : o'.noMark)
    (c : String) : keyInfo (h.set a o') c = keyInfo h c := by
  simp only [keyInfo, hashObjKeyOk_set ha ho ho', definesH_set_noMark ho ho' ha]

theorem keyOk_of_plain {h : Heap} {c : String} (hk : plainKeyOk h c = true) : hashObjKeyOk h c = true := by
  simp only [plainKeyOk, keyInfo, Bool.and_eq_true] at hk; exact hk.1

theorem ownKeyArg_plain {h : Heap} {c : String} {a : Nat} {r : List Value} (hk : plainKeyOk h c = true) :
    ownKeyArg h (.ref c a :: r) = false := by
  simp only [plainKeyOk, keyInfo, Bool.and_eq_true, Bool.not_eq_true'] at hk
  simp only [ownKeyArg]
  unfold ownKey
  split <;> simp_all

end SpinelSem
