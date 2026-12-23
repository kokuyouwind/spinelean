import SpinelSem.FrozenLemmas
import SpinelSem.HashLemmas

/-!
# 計算した文字列を書き換える仕様の補題

docs/decisions/2026-12-07-fresh-strings.md。

- `hashSendO_ref_key`: キーが書き換えできる String の Hash のメソッドは、いまの中身の `.str` をキーにしたのと同じ
- `strInsertPos_of_nonneg`・`strInsertPos_of_neg`: `String#insert(i, t)` の入れる位置
- `strOwnO_insert`: 範囲の中の `insert` は、その位置で分けた間に t を入れる
-/

namespace SpinelSem

/-- **キーが書き換えできる String の Hash のメソッド**: 番地 `b` の中身が `s` なら、`.str s` をキーにした呼び出しと同じ
（Ruby の Hash は String のキーを複製して凍結し、中身で比べる）。`compare_by_identity` した Set の表（`HeapObj.idHash`）は要素を
同一性で比べるので除く（`ha`）。 -/
theorem hashSendO_ref_key {a b : Nat} {f : String} {r : List Value} {st : St} {s : String}
    (hs : strGet st.heap b = some s) (ha : idHashGetF st.heap a = none) :
    hashSendO a f (.ref "String" b :: r) st = hashSendO a f (.str s :: r) st := by
  have hk : ∀ es, hashKeyIn es (.ref "String" b) = false := fun es => by simp [hashKeyIn, hashKeyLike, hashKeyOk]
  have hs' : ∀ es, hashKeyIn es (.str s) = true := fun es => by
    simp [hashKeyIn, hashKeyLike, hashKeyOk, isNaNKey]
  have core : ∀ st, strGet st.heap b = some s →
      hashSendCore a f (.ref "String" b :: r) st (hashRefKeyO a f (.ref "String" b :: r) st) =
        hashSendCore a f (.str s :: r) st (hashRefKeyO a f (.str s :: r) st) := by
    intro st hs
    simp only [hashRefKeyO, hs]
    simp only [hashSendCore]
    split
    · rfl
    · rename_i es d n _
      rcases r with _ | ⟨v, _ | ⟨w, _ | ⟨_, _⟩⟩⟩ <;> split <;> simp_all <;> (try split) <;> simp_all [strDeref]
  unfold hashSendO
  split
  · exact core st hs
  · simp only [ha, frozenSendO, core { st with heap := heapThaw st.heap } (strGet_thaw hs)]

/-- 0 ≤ i ≤ 長さ なら i 文字目の前。 -/
theorem strInsertPos_of_nonneg {n : Nat} {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ n) : strInsertPos n i = some i.toNat := by
  simp [strInsertPos, h0, h1]

/-- -(長さ + 1) ≤ i < 0 なら、末尾から数えた位置の後ろ（`n + 1 + i`）。 -/
theorem strInsertPos_of_neg {n : Nat} {i : Int} (h0 : -(n + 1 : Int) ≤ i) (h1 : i < 0) :
    strInsertPos n i = some (n + 1 + i).toNat := by
  have : ¬ 0 ≤ i := by omega
  simp [strInsertPos, this, h0, h1]

/-- **`s.insert(i, t)`**: 位置が範囲の中（`strInsertPos` が `some k`）なら、中身を k 文字目で分けた間に t を入れ、自分を返す。 -/
theorem strOwnO_insert {a : Nat} {s t : String} {i : Int} {k : Nat} {st : St} {raw : List Value} (hk : strInsertPos s.length i = some k) :
    strOwnO a s "insert" raw [.int i, .str t] st =
      (.ok (.ref "String" a), st.setHeap a (.strBuf (String.ofList (s.toList.take k ++ t.toList ++ s.toList.drop k)))) := by
  simp [strOwnO, hk, strSetO]

end SpinelSem
