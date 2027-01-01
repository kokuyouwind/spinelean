import SpinelSem.HeapLemmas
import SpinelSem.StrBlockLemmas

/-!
# 書き換えできる String のブロックつき `gsub!`

docs/decisions/2026-12-22-string-block-more.md。受け手は中身を読んでいる間だけ `strLock` になり、終われば `strBuf` に戻る。

- `gsub_bang_const`: ブロックがいつも同じ文字列 `r` を返し、状態を変えないなら、`s.gsub!(t) { r }` は受け手の中身を `gsub(t, r)` の結果に
  書き換えて受け手を返す（`t` が現れなければ何もせずに nil）
-/

namespace SpinelSem

variable {blk : List Value → St → Outcome Value} {bound a : Nat} {s t r : String} {st : St}

theorem lt_of_getElem?_some {α : Type _} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem strLock_eq (h : st.heap[a]? = some (.strBuf s)) : strLock st a = st.setHeap a (.strLock s) := by
  simp only [strLock, h]

/-- 印をつけた String は、読むと前と同じ中身。 -/
theorem strGet_lock (h : st.heap[a]? = some (.strBuf s)) : strGet (strLock st a).heap a = some s := by
  rw [strLock_eq h]; simp [St.setHeap, strGet, lt_of_getElem?_some h]

theorem strIsLocked_lock (h : st.heap[a]? = some (.strBuf s)) : strIsLocked (strLock st a).heap a = true := by
  rw [strLock_eq h]; simp [St.setHeap, strIsLocked, lt_of_getElem?_some h]

/-- 印をつけてから外すと、元の状態。 -/
theorem strUnlock_lock (h : st.heap[a]? = some (.strBuf s)) : strUnlock (strLock st a) a = st := by
  obtain ⟨hlt, hs⟩ := List.getElem?_eq_some_iff.1 h
  rw [strLock_eq h]; simp [St.setHeap, strUnlock, hlt, ← hs]

/-- 読んでいる途中に書き換えると印は外れているので、もう一度外しても変わらない。 -/
theorem strUnlock_set (h : st.heap[a]? = some (.strBuf s)) (u : String) :
    strUnlock ((strLock st a).setHeap a (.strBuf u)) a = st.setHeap a (.strBuf u) := by
  have hlt := lt_of_getElem?_some h
  rw [strLock_eq h, strUnlock_strBuf (t := u) (by simp [St.setHeap, hlt])]
  simp [St.setHeap]

/-- `gsub!` は、受け手を書き換えたブロックの後に続けない。 -/
theorem strRelockBlk_gsub {h : Heap} {vs : List Value} : strRelockBlk (scanKeeps h a "gsub!" vs) a s blk = blk := by
  funext ws st; simp [strRelockBlk, scanKeeps]

/-- 受け手を書き換えないブロックは、`strLockBlk` を通しても同じ。 -/
theorem strLockBlk_ok {f : String} {ws : List Value} {v : Value} {st1 : St} (hb : blk ws st = (.ok v, st1))
    (hl : strIsLocked st1.heap a = true) : strLockBlk f a s [] blk ws st = (.ok v, st1) := by
  simp [strLockBlk, hb, bindO, hl]

theorem sendBlock_str_gsub_bang {call : Callee} {bl : Block} {c : Ctx} (h : st.heap[a]? = some (.strBuf s)) :
    sendBlock call (.ref "String" a) "gsub!" [.str t] bl c st =
      strMutBlkO (fun ws s' => bl.run ws c s') c.fuel a s "gsub!" [.str t] st := by
  have hg : strGet st.heap a = some s := by simp [strGet, h]
  have ho : isReservedOpen "String" "gsub!" = true := by decide
  simp [sendBlock, blockDispatchO, ho, strBlockO, hg, strSnapItems]

/-- **`s.gsub!(t) { r }`**: `s` が番地 `a` の書き換えできる String で、ブロックがいつも `r` を返して状態を変えないなら、`t` が現れれば
番地 `a` の中身だけを `s.gsub(t, r)` に書き換えて受け手を返し、現れなければ何もせずに nil（ブロックを呼ぶ回数が上限より小さいこと）。 -/
theorem gsub_bang_const (h : st.heap[a]? = some (.strBuf s))
    (hblk : blk [.str t] (strLock st a) = (.ok (.str r), strLock st a))
    (hb : (gsubPieces t.toList s.toList).length - 1 < bound) :
    strMutBlkO blk bound a s "gsub!" [.str t] st =
      if (gsubPieces t.toList s.toList).length ≤ 1 then (.ok .nil, st)
      else (.ok (.ref "String" a),
        st.setHeap a (.strBuf (String.ofList (charsGsub t.toList r.toList s.toList)))) := by
  have hnl : strIsLocked st.heap a = false := by simp [strIsLocked, h]
  have hnf : isFrozenAt st.heap a = false := by simp [isFrozenAt, h]
  have hsr : (Value.str t).isStrRef = false := rfl
  simp only [strMutBlkO, hnf, strOpenPats, strRefAddrs, List.filterMap_cons, List.filterMap_nil, strLockO, List.filter_cons, hnl,
    List.filter_nil, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, strMutRunO, gsubBangO, gsubPlan, strGsubPlan,
    strDeref, hsr, strRelockBlk_gsub, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Bool.true_or]
  by_cases hn : (gsubPieces t.toList s.toList).length ≤ 1
  · have h0 : (gsubPieces t.toList s.toList).length - 1 = 0 := by omega
    simp [hn, h0, strUnlock_lock h]
  · have hne : (List.replicate ((gsubPieces t.toList s.toList).length - 1) (Value.str t)).isEmpty = false := by
      cases hr : (gsubPieces t.toList s.toList).length - 1 with
      | zero => omega
      | succ n => rfl
    have hblk' : strOfBlk (strLockBlk "gsub!" a s [] blk) [.str t] (strLock st a) = (.ok (.str r), strLock st a) := by
      simp [strOfBlk, strLockBlk_ok hblk (strIsLocked_lock h), bindO, interpStr, Value.toS]
    have hloop := blockLoop_items (blk := strOfBlk (strLockBlk "gsub!" a s [] blk))
      (ys := List.replicate ((gsubPieces t.toList s.toList).length - 1) (.str t)) (fun _ => strLock st a) (fun _ => .str r)
      (fun i h => by simp only [List.getElem_replicate]; exact hblk') bound 0 (by simpa using hb) (by omega)
    have hmap : (List.range' 0 ((gsubPieces t.toList s.toList).length - 1)).map (fun _ => Value.str r) =
        (List.replicate ((gsubPieces t.toList s.toList).length - 1) r).map .str := by
      simp [List.map_const']
    simp only [List.length_replicate, Nat.sub_zero, hmap] at hloop
    simp only [hne, hn, Bool.false_eq_true, ite_false, gsubRunO, hloop, catchBrkO_ok]
    rw [blockStrsO_strs, bindO_ok, List.map_replicate, interleave_gsubPieces]
    simp only [strSetO]
    exact congrArg _ (strUnlock_set h _)

/-- 分けた部分は1つ以上。 -/
theorem splitOnN_ne_nil (t : List Char) : ∀ (n : Nat) (cs : List Char), splitOnN t n cs ≠ []
  | 0, _ => by simp [splitOnN]
  | _ + 1, [] => by simp [splitOnN]
  | n + 1, c :: cs => by
    unfold splitOnN; split
    · simp
    · split <;> simp

/-- 部分が1つなら（t が現れないなら）、それは元の文字列。 -/
theorem splitOnN_single (t : List Char) : ∀ (n : Nat) (cs : List Char), (splitOnN t n cs).length ≤ 1 → splitOnN t n cs = [cs]
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: cs, h => by
    have ih := splitOnN_single t n cs
    have hne := splitOnN_ne_nil t n ((c :: cs).drop t.length)
    unfold splitOnN at h ⊢
    split at h
    · exact absurd (List.length_eq_zero_iff.1 (by simpa using h)) hne
    · rename_i hp
      simp only [hp, ite_false, Bool.false_eq_true]
      cases hs : splitOnN t n cs with
      | nil => exact absurd hs (splitOnN_ne_nil t n cs)
      | cons p ps =>
        rw [hs] at h ih
        have := ih (by simpa using h)
        simp_all

/-- `t` が現れないなら、`gsub(t, r)` は元の文字列のまま。 -/
theorem charsGsub_of_absent {t r cs : List Char} (h : (gsubPieces t cs).length ≤ 1) : charsGsub t r cs = cs := by
  by_cases ht : t = []
  · simp [gsubPieces, ht] at h
  · simp only [gsubPieces, ht, ite_false] at h
    simp only [charsGsub, ht, ite_false, splitOn] at h ⊢
    rw [splitOnN_single t _ cs h]
    simp [List.intercalate]

end SpinelSem
