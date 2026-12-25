import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# Array#unshift・insert と、Float を含む uniq・-・delete の補題

docs/decisions/2026-12-04-unshift-insert-float-keys.md。

- `arr_unshift_run`・`arr_prepend_run`: `unshift(w, ...)`・`prepend(w, ...)` は引数を順に先頭に足した列をその番地に書き、配列そのものを返す
- `arr_insert_run`・`arrInsertPos_*`: `insert(i, w, ...)` は位置 `i` の前に値を入れる。`0 ≤ i ≤ 長さ` なら `take i ++ ws ++ drop i`
- `insertSortedL`: 小さい順に並んだ列に、並びを崩さないように値を入れた列（`takeWhile (· < v) ++ [v] ++ dropWhile (· < v)`）。
  並びが保たれること（`insertSortedL_sorted`）と、元の列に値を足した並べ替えであること（`insertSortedL_perm`）
- `hashKeyOk_float`・`eqlPlain_float`: NaN でも -0.0 でもない Float（`floatKeyOk`）は Hash のキーにでき、`-` で値で比べる
- `deleteEqE_floats`・`arr_delete_float_run`: NaN を含まない Float の配列の `delete(v)` は、`v` に `==` で等しい要素を取り除き、
  最後に取り除いた要素を返す
-/

namespace SpinelSem


/-! ## unshift・prepend -/

/-- **`unshift(w, ...)`**: 引数を順に先頭に足した列をその番地に書き、配列そのものを返す（引数がなければ何もしない）。 -/
theorem arr_unshift_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    (ws : List Value) :
    arraySendO mode a "unshift" ws st = (.ok (.ref "Array" a), st.setHeap a (.arr (ws ++ xs))) := by
  simp [arraySendO, h]

/-- **`prepend(w, ...)`**（`unshift` の別名）。 -/
theorem arr_prepend_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    (ws : List Value) :
    arraySendO mode a "prepend" ws st = (.ok (.ref "Array" a), st.setHeap a (.arr (ws ++ xs))) := by
  simp [arraySendO, h]

/-! ## insert -/

/-- **`insert(i, w, ...)`**: 入れる位置 `arrInsertPos` が決まれば、その位置の前に値を入れた列をその番地に書き、配列そのものを返す。
位置が先頭より前なら IndexError（`arrInsertPos` が意味論の対象外にする大きな位置の例外は `aryHugeIdx`）。 -/
theorem arr_insert_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    (i : Int) (w : Value) (ws : List Value) :
    arraySendO mode a "insert" (.int i :: w :: ws) st =
      match arrInsertPos xs.length i with
      | .ok p => (.ok (.ref "Array" a), st.setHeap a (.arr (arrInsertAt xs p (w :: ws))))
      | .error e => (.error (aryHugeIdx mode i e), st) := by
  simp [arraySendO, h]
  cases arrInsertPos xs.length i <;> rfl

/-- **`insert(i)`**（値なし。i は `long` に収まる）: 何もせずに配列そのものを返す。 -/
theorem arr_insert_none_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) (i : Int)
    (hi : inInt64 i = true) :
    arraySendO mode a "insert" [.int i] st = (.ok (.ref "Array" a), st) := by
  simp [arraySendO, h, hi]

/-- 0 以上 `2^30` 以下の位置はそのまま。 -/
theorem arrInsertPos_nonneg {n : Nat} {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2 ^ 30) : arrInsertPos n i = .ok i.toNat := by
  unfold arrInsertPos
  have : ¬ i = -1 := by omega
  have : ¬ i < 0 := by omega
  have : ¬ i > 2 ^ 30 := by omega
  have h2 : (2 : Int) ^ 30 = 1073741824 := rfl
  simp [*]
  omega

/-- `-1` は末尾。 -/
theorem arrInsertPos_neg_one (n : Nat) : arrInsertPos n (-1) = .ok n := by
  simp [arrInsertPos]

/-- `-(長さ) - 1 ≤ i < -1` は `i + 1 + 長さ`。 -/
theorem arrInsertPos_neg {n : Nat} {i : Int} (h0 : -(n : Int) - 1 ≤ i) (h1 : i < -1) :
    arrInsertPos n i = .ok (i + 1 + n).toNat := by
  unfold arrInsertPos
  have : ¬ i = -1 := by omega
  have : i < 0 := by omega
  have : ¬ i < -(n : Int) - 1 := by omega
  simp [*]

/-- `long` に収まる `i < -(長さ) - 1` は IndexError。 -/
theorem arrInsertPos_small {n : Nat} {i : Int} (h : i < -(n : Int) - 1) (hi : -9223372036854775808 ≤ i := by omega) :
    arrInsertPos n i = .error (.exc "IndexError"
      ("index " ++ toString i ++ " too small for array; minimum: " ++ toString (-(n : Int) - 1))) := by
  unfold arrInsertPos
  have : ¬ i = -1 := by omega
  have : i < 0 := by omega
  have := (inInt64_iff i).2 (by omega)
  simp [*]

/-- 長さ以下の位置に入れるときは、間を埋める nil がない。 -/
theorem arrInsertAt_le {xs : List Value} {p : Nat} (h : p ≤ xs.length) (ws : List Value) :
    arrInsertAt xs p ws = xs.take p ++ ws ++ xs.drop p := by
  have : p - xs.length = 0 := by omega
  simp [arrInsertAt, this]

/-- 入れたあとの長さ。 -/
theorem arrInsertAt_length {xs : List Value} {p : Nat} (h : p ≤ xs.length) (ws : List Value) :
    (arrInsertAt xs p ws).length = xs.length + ws.length := by
  rw [arrInsertAt_le h]; simp; omega

/-! ## 並びを崩さずに入れる -/

/-- 小さい順に並んだ列 `ns` に、並びを崩さないように `v` を入れた列: `v` より小さい先頭の部分のあとに `v` を置く。 -/
def insertSortedL (ns : List Int) (v : Int) : List Int :=
  ns.takeWhile (fun x => decide (x < v)) ++ [v] ++ ns.dropWhile (fun x => decide (x < v))

/-- 元の列に `v` を足したものの並べ替え。 -/
theorem insertSortedL_perm (ns : List Int) (v : Int) : (insertSortedL ns v).Perm (v :: ns) := by
  unfold insertSortedL
  have h := List.takeWhile_append_dropWhile (p := fun x => decide (x < v)) (l := ns)
  rw [List.append_assoc, List.singleton_append]
  exact List.perm_middle.trans (List.Perm.of_eq (by rw [h]))

/-- 小さい順（`≤`）に並んだ列に入れても、小さい順のまま。 -/
theorem insertSortedL_sorted {ns : List Int} (hs : ns.Pairwise (· ≤ ·)) (v : Int) :
    (insertSortedL ns v).Pairwise (· ≤ ·) := by
  induction ns with
  | nil => simp [insertSortedL]
  | cons x ns ih =>
    have hs' := List.pairwise_cons.1 hs
    by_cases hx : x < v
    · have e : insertSortedL (x :: ns) v = x :: insertSortedL ns v := by
        simp [insertSortedL, hx]
      rw [e]
      refine List.pairwise_cons.2 ⟨?_, ih hs'.2⟩
      intro y hy
      have hy' : y ∈ v :: ns := (insertSortedL_perm ns v).subset hy
      rcases List.mem_cons.1 hy' with rfl | hy''
      · omega
      · exact hs'.1 y hy''
    · have e : insertSortedL (x :: ns) v = v :: x :: ns := by
        simp [insertSortedL, hx]
      rw [e]
      refine List.pairwise_cons.2 ⟨?_, hs⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · omega
      · have := hs'.1 y hy'; omega

/-! ## Float のキー -/

@[simp] theorem hashKeyOk_float (f : Float.Model) : hashKeyOk (.float f) = floatKeyOk f := rfl
@[simp] theorem eqlPlain_float (f : Float.Model) : eqlPlain (.float f) = floatKeyOk f := rfl

/-- Float の配列に、ビットの等しい Float があるか（`Array#-` の比べ方。`Float.Model` の `==` は IEEE 754 の比べ方なので使わない）。 -/
theorem contains_map_float (gs : List Float.Model) (x : Float.Model) :
    (gs.map Value.float).contains (.float x) = gs.any (fun g => decide (g = x)) := by
  simp [List.mem_map, List.any_eq, eq_comm]

/-- Float どうしの `==`（IEEE 754 の比べ方。NaN はどれとも等しくなく、0.0 と -0.0 は等しい）。 -/
def fEq (a b : Float.Model) : Bool := ordEq (cmpFloat a b)

theorem evalBinOp_eq_float (mode : IntMode) (a b : Float.Model) :
    evalBinOp mode .eq (.float a) (.float b) = .ok (.bool (fEq a b)) := by
  simp [evalBinOp, floatBinOp, cmpNum, fEq]

/-- **NaN を含まない Float の配列から NaN でない Float `v` を `delete` するときの比べ方の結果**: `v` に `==` で等しくない要素を順に
残した列と、等しい要素のうち最後のもの。 -/
theorem deleteEqE_floats {mode : IntMode} {hp : Heap} {v : Float.Model} (hv : v.isNaN = false) : ∀ fs : List Float.Model,
    (∀ f ∈ fs, f.isNaN = false) →
    deleteEqE mode hp (.float v) (fs.map .float) =
      .ok ((fs.filter (fun f => !fEq f v)).map .float, ((fs.filter (fun f => fEq f v)).getLast?).map .float)
  | [] => fun _ => rfl
  | f :: fs => fun hn => by
    have hf : f.isNaN = false := hn f (by simp)
    have ih := deleteEqE_floats (mode := mode) (hp := hp) hv fs (fun g hg => hn g (by simp [hg]))
    simp only [List.map_cons, deleteEqE, delEqE, hf, ih, evalBinOp_eq_float]
    by_cases he : fEq f v = true
    · have hfl : (f :: fs).filter (fun f => fEq f v) = f :: fs.filter (fun f => fEq f v) := by simp [he]
      have hfl2 : (f :: fs).filter (fun f => !fEq f v) = fs.filter (fun f => !fEq f v) := by simp [he]
      rw [hfl, hfl2, List.getLast?_cons]
      generalize (fs.filter (fun f => fEq f v)).getLast? = X
      cases X <;> simp [he, Value.truthy, Except.map]
    · simp at he
      simp [he, Value.truthy, Except.map]

/-- **NaN を含まない Float の配列の `delete(v)`**（`v` も NaN でない）: `v` に `==` で等しい要素があれば、それを全部取り除いた列を
その番地に書いて、最後に取り除いた要素を返す。なければ状態を変えずに nil を返す。 -/
theorem arr_delete_float_run {mode : IntMode} {st : St} {a : Nat} {fs : List Float.Model}
    (h : arrGet st.heap a = some (fs.map .float)) (hn : ∀ f ∈ fs, f.isNaN = false) {v : Float.Model} (hv : v.isNaN = false) :
    arraySendO mode a "delete" [.float v] st =
      match (fs.filter (fun f => fEq f v)).getLast? with
      | some r => (.ok (.float r), st.setHeap a (.arr ((fs.filter (fun f => !fEq f v)).map .float)))
      | none => (.ok .nil, st) := by
  simp only [arraySendO, h, deleteEqE_floats hv fs hn]
  cases (fs.filter (fun f => fEq f v)).getLast? <;> simp

end SpinelSem
