import SpinelSem.EvalEqns

/-!
# 組み込みのメソッドが返す新しい String の補題

docs/decisions/2026-12-08-fresh-results.md。内部のメソッド `%fresh`（`freshO`）の場合ごとの形。

- `freshO_split`・`freshO_chars`: 要素をそれぞれ書き換えできる新しい String にした配列（ヒープの末尾に要素、その後に配列）
- `freshO_int_to_s`: `n.to_s` は中身が `toString n` の書き換えできる新しい String
- `freshO_str_fresh`: 表 `strFreshNames` のメソッドは、組み込みのメソッドの結果の String を書き換えできる新しい String にする
- `strRefSendO_fresh_to_s`: 書き換えできる String の `%fresh("to_s")` は自分
-/

namespace SpinelSem

/-- 置いた要素の番地は、前のヒープの長さから順に並ぶ。 -/
theorem allocStrsO_eq (ts : List String) (st : St) :
    allocStrsO ts st =
      (.ok (.ref "Array" (st.heap.length + ts.length)),
        { st with heap := st.heap ++ ts.map .strBuf ++
            [.arr ((List.range ts.length).map (fun i => .ref "String" (st.heap.length + i)))] }) := by
  simp [allocStrsO, allocO]

theorem freshO_split (mode : IntMode) (s t : String) (st : St) :
    freshO mode (.str s) "split" [.str t] st = allocStrsO (strSplit s (some t)) st := by
  simp [freshO, strElems]

theorem freshO_chars (mode : IntMode) (s : String) (st : St) :
    freshO mode (.str s) "chars" [] st = allocStrsO (strChars s) st := by
  simp [freshO, strElems]

theorem freshO_int_to_s (mode : IntMode) (n : Int) (st : St) :
    freshO mode (.int n) "to_s" [] st = allocO "String" (.strBuf (toString n)) st := by
  simp [freshO, isBuiltinMethod, builtinMethodNames, numFreshNames, freshenO, evalSend, Value.className]

theorem freshO_str_fresh (mode : IntMode) (s g : String) (ws : List Value) (st : St) (t : String)
    (hg : g ∈ strFreshNames) (he : evalSend mode (.str s) g ws = .ok (.str t)) :
    freshO mode (.str s) g ws st = allocO "String" (.strBuf t) st := by
  simp only [strFreshNames, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [freshO, strElems, strNewElems, strNewElemsAscii, isBuiltinMethod, builtinMethodNames, freshenO, strFreshNames, he]

theorem strRefSendO_fresh_to_s (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (st : St) :
    strRefSendO mode inv a "%fresh" [.str "to_s"] st = (.ok (.ref "String" a), st) := by
  simp [strRefSendO]

end SpinelSem
