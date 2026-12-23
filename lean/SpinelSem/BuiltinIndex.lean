import SpinelSem.Eval

/-!
# 組み込みのメソッドの表を鍵で引いてよいこと

評価器の `builtinEnumTarget?` は、組み込みのメソッドの表 `builtinEnumTable`（900 件あまり）を名前の鍵（`strKey`）で引く。
ここでは、名前を文字列で比べて引くのと結果が同じこと（`builtinEnumTarget?_eq`）を示す。鍵の並び `builtinKeys` は
表から作るリテラルで、表と合っていることも `builtinKeys_eq` で確かめる（docs/decisions/2026-12-23-builtin-table-keys.md）。
`Eval.lean` に置くと、ほかのすべてのファイルがこの証明を待つことになるので、分けている。
-/

namespace SpinelSem

theorem builtinKeys_eq : builtinEnumTable.map (fun m => strKey m.name) = builtinKeys := by decide +kernel

theorem findKey_eq (k : Nat) : ∀ ms : List MethodDef,
    findKey k (ms.map fun m => strKey m.name) ms = ms.find? (fun m => (strKey m.name).beq k)
  | [] => rfl
  | m :: ms => by
    simp only [List.map, findKey, List.find?, findKey_eq k ms]
    cases (strKey m.name).beq k <;> rfl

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
      bif (strKey f % 256).beq 38 then findKey (strKey f / 256) builtinKeys builtinEnumTable else none := by
    rw [← builtinKeys_eq, findKey_eq]
    by_cases h : strKey f % 256 = 38
    · rw [show (strKey f % 256).beq 38 = true by simp [h], Bool.cond_true]
      congr 1; funext m
      rw [strKey_beq, strKey_blockName, Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; omega
    · rw [show (strKey f % 256).beq 38 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h, Bool.cond_false]
      refine List.find?_eq_none.mpr fun m _ => ?_
      rw [strKey_beq, strKey_blockName, Nat.beq_eq]; omega
  have h2 : builtinEnumTable.find? f = findKey (strKey f) builtinKeys builtinEnumTable := by
    rw [← builtinKeys_eq, findKey_eq]; simp only [Methods.find?, strKey_beq]
  rw [builtinEnumTarget?, h1, h2]; rfl

theorem topReservedKeys_eq : topReservedNames.map strKey = topReservedKeys := by decide +kernel

/-- **`topNameOk` の意味**: spinelean の Ruby のメソッド名で、`topReservedNames` にない。 -/
theorem topNameOk_eq (s : String) : topNameOk s = (isMethodName s && !(topReservedNames.contains s)) := by
  rw [topNameOk, ← topReservedKeys_eq, List.any_map, List.contains_eq_any_beq]
  simp only [Function.comp_def, strKey_beq]

end SpinelSem
