import SpinelSem.MutStrArrayLemmas
import SpinelSem.BlockSplatLemmas

/-!
# String の `<`・`<=`・`>`・`>=` と、Symbol の比較・Symbol の配列の sort・min・max の補題

docs/decisions/2026-12-08-str-sym-compare.md。

- `evalBinOp_lt_str` ほか: String どうしの比較は辞書順（`strBefore`）、Symbol どうしは名前の辞書順
- `evalBinOp_lt_str_nonstr`: String と String でない値（オブジェクトを除く）の比較は ArgumentError
- `arr_sort_syms_run`・`arr_min_syms_run`・`arr_max_syms_run`: Symbol の配列の `sort`・`min`・`max` は、名前の配列の
  `strSort`・`strsMin`・`strsMax` を Symbol に戻したもの
- `srange_count_arg`: String の Range の `count(v)` は、要素の列のうち `v` と等しいものの数
- `arr_sort_syms_spec`・`arr_min_syms_spec`・`arr_max_syms_spec`: 結果は並べ替えで名前の辞書順、`min`・`max` は要素のどれかで最小・最大
-/

namespace SpinelSem

/-! ## String と Symbol の比較 -/

theorem evalBinOp_lt_str (a b : String) : evalBinOp m .lt (.str a) (.str b) = .ok (.bool (strBefore a b)) := rfl
theorem evalBinOp_le_str (a b : String) : evalBinOp m .le (.str a) (.str b) = .ok (.bool !(strBefore b a)) := rfl
theorem evalBinOp_gt_str (a b : String) : evalBinOp m .gt (.str a) (.str b) = .ok (.bool (strBefore b a)) := rfl
theorem evalBinOp_ge_str (a b : String) : evalBinOp m .ge (.str a) (.str b) = .ok (.bool !(strBefore a b)) := rfl

theorem evalBinOp_lt_sym (a b : String) : evalBinOp m .lt (.sym a) (.sym b) = .ok (.bool (strBefore a b)) := rfl
theorem evalBinOp_le_sym (a b : String) : evalBinOp m .le (.sym a) (.sym b) = .ok (.bool !(strBefore b a)) := rfl
theorem evalBinOp_gt_sym (a b : String) : evalBinOp m .gt (.sym a) (.sym b) = .ok (.bool (strBefore b a)) := rfl
theorem evalBinOp_ge_sym (a b : String) : evalBinOp m .ge (.sym a) (.sym b) = .ok (.bool !(strBefore a b)) := rfl

/-- String と、String でもオブジェクトでもない値の `<` は ArgumentError（`String#<=>` が nil）。 -/
theorem evalBinOp_lt_str_nonstr (a : String) (w : Value) (hs : ∀ b, w ≠ .str b) (ho : w.isObj = false) :
    evalBinOp m .lt (.str a) w = .error (.exc "ArgumentError" s!"comparison of String with {cmpRepr w} failed") := by
  cases w <;> simp_all [evalBinOp, strBinOp, Value.isObj]

/-- `x < y` と `y > x` は同じ（String）。 -/
theorem str_lt_iff_gt (a b : String) : evalBinOp m .lt (.str a) (.str b) = evalBinOp m .gt (.str b) (.str a) := rfl

/-- `<` と `>=` は逆（String）。 -/
theorem str_lt_not_ge (a b : String) :
    evalBinOp m .ge (.str a) (.str b) = .ok (.bool !(strBefore a b)) ∧ evalBinOp m .lt (.str a) (.str b) = .ok (.bool (strBefore a b)) :=
  ⟨rfl, rfl⟩

/-! ## Symbol の配列の sort・min・max -/

/-- Symbol の名前と要素の組。 -/
abbrev symPair (s : String) : String × Value := (s, .sym s)

theorem symPairs?_map : ∀ ns : List String, symPairs? (ns.map Value.sym) = some (ns.map symPair)
  | [] => rfl
  | n :: ns => by simp [symPairs?, symPairs?_map ns]

theorem keyInsert_syms (x : String) : ∀ ns : List String,
    keyInsert strBefore (symPair x) (ns.map symPair) = (strInsert x ns).map symPair
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, keyInsert, strInsert]
    split <;> simp [keyInsert_syms x ns]

theorem keySort_syms (ns : List String) : keySort strBefore (ns.map symPair) = (strSort ns).map Value.sym := by
  unfold keySort
  suffices h : (ns.map symPair).foldr (keyInsert strBefore) [] = (strSort ns).map symPair by
    rw [h]; simp
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, List.foldr_cons, ih, strSort, keyInsert_syms]

theorem strPairsMin_syms (s : String) (ss : List String) :
    strPairsMin ((s :: ss).map symPair) = .sym (ss.foldl (fun m t => if strBefore t m then t else m) s) := by
  simp only [List.map_cons, strPairsMin]
  suffices h : ∀ m, (ss.map symPair).foldl (fun m q => if strBefore q.1 m.1 then q else m) (symPair m) =
      symPair (ss.foldl (fun m t => if strBefore t m then t else m) m) by rw [h]
  induction ss with
  | nil => intro m; rfl
  | cons t ts ih => intro m; simp only [List.map_cons, List.foldl_cons]; split <;> exact ih _

theorem strPairsMax_syms (s : String) (ss : List String) :
    strPairsMax ((s :: ss).map symPair) = .sym (ss.foldl (fun m t => if strBefore m t then t else m) s) := by
  simp only [List.map_cons, strPairsMax]
  suffices h : ∀ m, (ss.map symPair).foldl (fun m q => if strBefore m.1 q.1 then q else m) (symPair m) =
      symPair (ss.foldl (fun m t => if strBefore m t then t else m) m) by rw [h]
  induction ss with
  | nil => intro m; rfl
  | cons t ts ih => intro m; simp only [List.map_cons, List.foldl_cons]; split <;> exact ih _

/-- 空でない Symbol の配列は、ほかの配列の手順（Integer・文字列の値・数・String）に当たらない。 -/
theorem syms_not_other {h : Heap} (s : String) (ss : List String) :
    intsOf? ((s :: ss).map Value.sym) = none ∧ strsOf? ((s :: ss).map Value.sym) = none ∧
      numsOk ((s :: ss).map Value.sym) = false ∧ strPairsH? h ((s :: ss).map Value.sym) = none := by
  refine ⟨by simp [intsOf?], by simp [strsOf?], by simp [numsOk, numOrd], ?_⟩
  simp [strPairsH?, strDeref, Value.isStrRef]

/-- `ary.sort`（要素がどれも Symbol の空でない配列）: 名前を辞書順に並べた Symbol の新しい配列をヒープの末尾に置く。 -/
theorem arr_sort_syms_run {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    arraySendO mode a "sort" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((strSort (s :: ss)).map Value.sym)] }) := by
  obtain ⟨hi, hs, hn, hp⟩ := syms_not_other (h := st.heap) s ss
  simp only [arraySendO, h, hi, hs, hn, Bool.false_and, Bool.false_eq_true, ite_false, strRefSortO, hp, symPairs?_map,
    keySort_syms, allocO]

theorem arr_min_syms_run {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    arraySendO mode a "min" [] st = (.ok (.sym (ss.foldl (fun m t => if strBefore t m then t else m) s)), st) := by
  obtain ⟨hi, hs, hn, hp⟩ := syms_not_other (h := st.heap) s ss
  simp only [arraySendO, h, hi, hs, hn, Bool.false_eq_true, ite_false, strRefPickO, hp, symPairs?_map, ite_true]
  rw [strPairsMin_syms]

theorem arr_max_syms_run {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    arraySendO mode a "max" [] st = (.ok (.sym (ss.foldl (fun m t => if strBefore m t then t else m) s)), st) := by
  obtain ⟨hi, hs, hn, hp⟩ := syms_not_other (h := st.heap) s ss
  simp only [arraySendO, h, hi, hs, hn, Bool.false_eq_true, ite_false, strRefPickO, hp, symPairs?_map]
  rw [strPairsMax_syms]

/-- **Symbol の配列の `sort` の仕様**: 結果は名前の並べ替えで、名前の辞書順。 -/
theorem arr_sort_syms_spec {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    ∃ ns, arraySendO mode a "sort" [] st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ns.map Value.sym)] }) ∧
      ns.Perm (s :: ss) ∧ StrSorted ns :=
  ⟨_, arr_sort_syms_run h, strSort_perm _, strSort_sorted _⟩

/-- **Symbol の配列の `min` の仕様**: 結果は要素のどれかで、どの要素の名前も結果の名前より前でない。 -/
theorem arr_min_syms_spec {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    ∃ m, arraySendO mode a "min" [] st = (.ok (.sym m), st) ∧ m ∈ s :: ss ∧ ∀ t ∈ s :: ss, strBefore t m = false := by
  obtain ⟨m, hm, hmem, hle⟩ := strsMin_spec s ss
  simp only [strsMin, Value.str.injEq] at hm
  exact ⟨m, by rw [arr_min_syms_run h, hm], hmem, hle⟩

/-- **Symbol の配列の `max` の仕様**: 結果は要素のどれかで、結果の名前はどの要素の名前より前でない。 -/
theorem arr_max_syms_spec {mode : IntMode} {st : St} {a : Nat} {s : String} {ss : List String}
    (h : arrGet st.heap a = some ((s :: ss).map Value.sym)) :
    ∃ m, arraySendO mode a "max" [] st = (.ok (.sym m), st) ∧ m ∈ s :: ss ∧ ∀ t ∈ s :: ss, strBefore m t = false := by
  obtain ⟨m, hm, hmem, hle⟩ := strsMax_spec s ss
  simp only [strsMax, Value.str.injEq] at hm
  exact ⟨m, by rw [arr_max_syms_run h, hm], hmem, hle⟩

/-! ## String の Range の count(v) -/

/-- String の Range の `count(v)`（`v` はオブジェクトでない）: 要素を順に作った列 `ys` のうち、`v` と等しいものの数。 -/
theorem srange_count_arg {a b : String} {x : Bool} {v : Value} {w : StrWalk} {ys : List String} (hv : v.isObj = false)
    (hi : strWalkInit a (some b) x = .ok w) (hl : w.toList strWalkCap = .ok ys) :
    srangeSend (.str a) (.str b) x "count" [v] = .ok (.int (ys.filter (fun t => Value.str t == v)).length) := by
  simp [srangeSend, hv, hi, hl, bind, Except.bind, pure, Except.pure]

end SpinelSem
