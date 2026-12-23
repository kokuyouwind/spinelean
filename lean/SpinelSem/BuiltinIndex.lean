import SpinelSem.EvalEqns

/-!
# 組み込みのメソッドの表を鍵で引いてよいこと

評価器の `builtinEnumTarget?` は、組み込みのメソッドの表 `builtinEnumTable`（900 件あまり）を名前の鍵（`strKey`）で引く。
ここでは、名前を文字列で比べて引くのと結果が同じこと（`builtinEnumTarget?_eq`）を示す。鍵を引く木 `builtinTree` は
表から作るリテラルで、表の先頭から探すのと同じこと（`findKey_eq`）は、表の全部の鍵を木で引いてみて確かめる
（docs/decisions/2026-12-23-builtin-table-keys.md・2026-12-23-output-check.md）。
`Eval.lean` に置くと、ほかのすべてのファイルがこの証明を待つことになるので、分けている。
-/

namespace SpinelSem

/-! ## 鍵の木 -/

theorem KeyTree.mem_toList_of_find? {k v : Nat} : ∀ {t : KeyTree}, t.find? k = some v → (k, v) ∈ t.toList
  | .leaf, h => by cases h
  | .node l a w r, h => by
    rw [KeyTree.find?] at h
    rw [KeyTree.toList]
    cases h1 : k.beq a with
    | true =>
      rw [h1, Bool.cond_true] at h; cases h; rw [Nat.eq_of_beq_eq_true h1]; exact List.mem_append_right _ (.head _)
    | false =>
      rw [h1, Bool.cond_false] at h
      cases h2 : k.ble a with
      | true => rw [h2, Bool.cond_true] at h; exact List.mem_append_left _ (mem_toList_of_find? h)
      | false => rw [h2, Bool.cond_false] at h; exact List.mem_append_right _ (.tail _ (mem_toList_of_find? h))

/-- `cs` のどの鍵も木にあり、木の位置はその鍵の最初の現れより後ろでない。 -/
def KeyTree.covers (t : KeyTree) (cs : List (List Nat)) : Bool :=
  cs.zipIdx.all fun (c, i) => c.zipIdx.all fun (k, j) =>
    (j + 1).ble 256 && (match t.find? k with | some p => p.ble (256 * i + j) | none => false)

/-- 木のどの位置にも、その鍵がある。 -/
def KeyTree.points (t : KeyTree) (cs : List (List Nat)) : Bool :=
  t.toList.all fun (k, p) => match cs[p / 256]? with
    | some c => (match c[p % 256]? with | some k' => k'.beq k | none => false)
    | none => false

/-- 表の種類ごとの名前の鍵。 -/
def builtinChunkKeys : List (List Nat) := builtinChunks.map (·.map (strKey ·.name))

theorem builtinTree_covers : builtinTree.covers builtinChunkKeys = true := by decide +kernel
theorem builtinTree_points : builtinTree.points builtinChunkKeys = true := by decide +kernel

theorem findKey_eq (k : Nat) : findKey k =
    List.find? (fun (m : MethodDef) => (strKey m.name).beq k) builtinEnumTable := by
  have hcov : ∀ (i j : Nat) (c : Methods) (m : MethodDef), builtinChunks[i]? = some c → c[j]? = some m →
      j < 256 ∧ ∃ p, builtinTree.find? (strKey m.name) = some p ∧ p ≤ 256 * i + j := by
    intro i j c m hc hm
    have h := builtinTree_covers
    rw [KeyTree.covers, List.all_eq_true] at h
    have h1 := h (c.map (strKey ·.name), i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [builtinChunkKeys, hc]))
    rw [List.all_eq_true] at h1
    have h2 := h1 (strKey m.name, j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hm]))
    simp only [Bool.and_eq_true, Nat.ble_eq] at h2
    refine ⟨h2.1, ?_⟩
    cases hf : builtinTree.find? (strKey m.name) with
    | none => simp [hf] at h2
    | some p => exact ⟨p, rfl, by simpa [hf] using h2.2⟩
  symm
  rw [findKey]
  cases hf : builtinTree.find? k with
  | none =>
    refine List.find?_eq_none.mpr fun m hm hk => ?_
    obtain ⟨c, hc, hmc⟩ := List.mem_flatten.mp hm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmc
    obtain ⟨_, p, hp, _⟩ := hcov i j c m hi hj
    rw [Nat.eq_of_beq_eq_true hk, hf] at hp; cases hp
  | some p =>
    have h := builtinTree_points
    rw [KeyTree.points, List.all_eq_true] at h
    have h1 := h _ (KeyTree.mem_toList_of_find? hf)
    simp only [builtinChunkKeys, List.getElem?_map] at h1
    cases hc : builtinChunks[p / 256]? with
    | none => simp [hc] at h1
    | some c =>
      cases hm : c[p % 256]? with
      | none => simp [hc, hm] at h1
      | some m =>
        simp only [hc, hm, Option.map_some, List.getElem?_map] at h1
        have hk := Nat.eq_of_beq_eq_true h1
        -- 位置 p より前に鍵 k はない
        have hfirst : ∀ (i j : Nat) (c' : Methods) (m' : MethodDef), builtinChunks[i]? = some c' → c'[j]? = some m' →
            (strKey m'.name).beq k = true → p ≤ 256 * i + j := by
          intro i j c' m' hc' hm' hk'
          obtain ⟨_, q, hq, hle⟩ := hcov i j c' m' hc' hm'
          rw [Nat.eq_of_beq_eq_true hk', hf] at hq; cases hq; exact hle
        obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.mp hc
        obtain ⟨hj, hmj⟩ := List.getElem?_eq_some_iff.mp hm
        simp only [hc, hm]
        show List.find? _ builtinChunks.flatten = some m
        rw [List.find?_flatten_eq_some_iff]
        refine ⟨h1, builtinChunks.take (p / 256), c.take (p % 256),
          c.drop (p % 256 + 1), builtinChunks.drop (p / 256 + 1), ?_, ?_, ?_⟩
        · rw [← hmj, ← List.drop_eq_getElem_cons hj, List.take_append_drop, ← hci, ← List.drop_eq_getElem_cons hi,
            List.take_append_drop]
        · intro l hl x hx
          obtain ⟨i, hi'⟩ := List.getElem?_of_mem hl
          obtain ⟨j, hj'⟩ := List.getElem?_of_mem hx
          rw [List.getElem?_take] at hi'
          split at hi'
          · rename_i hlt
            have h256 := (hcov i j l x hi' hj').1
            cases hb : (strKey x.name).beq k with
            | false => rfl
            | true => have := hfirst i j l x hi' hj' hb; omega
          · cases hi'
        · intro x hx
          obtain ⟨j, hj'⟩ := List.getElem?_of_mem hx
          rw [List.getElem?_take] at hj'
          split at hj'
          · rename_i hlt
            cases hb : (strKey x.name).beq k with
            | false => rfl
            | true => have := hfirst _ j c x hc hj' hb; omega
          · cases hj'

theorem strKey_blockName (g : String) : strKey (blockName g) = strKey g * 256 + 38 := by
  have : (blockName g).toByteArray.data.toList = g.toByteArray.data.toList ++ [38] := by
    rw [blockName]; erw [String.toByteArray_append, ByteArray.data_append, Array.toList_append]; rfl
  rw [strKey, this, bytesKey_snoc]; rfl

/-- **`builtinEnumTarget?` の意味**: `blockName` をつけた名前が `f` の最初のメソッド（ブロックつき）か、なければ名前が `f` の最初のメソッド。 -/
theorem builtinEnumTarget?_eq (f : String) : builtinEnumTarget? f =
    match List.find? (fun (m : MethodDef) => blockName m.name == f) builtinEnumTable with
    | some m => some (m, true)
    | none => (builtinEnumTable.find? f).map (·, false) := by
  have h1 : List.find? (fun (m : MethodDef) => blockName m.name == f) builtinEnumTable =
      bif (strKey f % 256).beq 38 then findKey (strKey f / 256) else none := by
    rw [findKey_eq]
    by_cases h : strKey f % 256 = 38
    · rw [show (strKey f % 256).beq 38 = true by simp [h], Bool.cond_true]
      congr 1; funext m
      rw [strKey_beq, strKey_blockName, Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; omega
    · rw [show (strKey f % 256).beq 38 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h, Bool.cond_false]
      refine List.find?_eq_none.mpr fun m _ => ?_
      rw [strKey_beq, strKey_blockName, Nat.beq_eq]; omega
  have h2 : builtinEnumTable.find? f = findKey (strKey f) := by
    rw [findKey_eq]; simp only [Methods.find?, strKey_beq]
  rw [builtinEnumTarget?, h1, h2]; rfl

theorem topReservedKeys_eq : topReservedNames.map strKey = topReservedKeys := by decide +kernel

/-- **`topNameOk` の意味**: spinelean の Ruby のメソッド名で、`topReservedNames` にない。 -/
theorem topNameOk_eq (s : String) : topNameOk s = (isMethodName s && !(topReservedNames.contains s)) := by
  rw [topNameOk, ← topReservedKeys_eq, List.any_map, List.contains_eq_any_beq]
  simp only [Function.comp_def, strKey_beq]

end SpinelSem
