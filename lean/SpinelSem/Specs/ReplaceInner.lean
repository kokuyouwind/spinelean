import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ReplaceInner
import SpinelSem.HeapLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/replace_inner.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ReplaceInner.Code.<メソッド名>`）と、
それが評価器と一致すること（`ReplaceInner.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ReplaceInner.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ReplaceInner

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/replace_inner.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ReplaceInner.program =
      { stdout := "[1, 9, 4]\n[1, 7, 8, 9, 2]\n[:first, :last]\n[\"|\", 1, 2, \"|\"]\n[1, 1, 2, 3, 3]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `xs[1...-1] = ys` は、両端の間を `ys` の要素に置き換える

`xs` が両端 `x`・`z` とその間 `mid` でできていれば、`replace_inner(xs, ys)` は同じ配列を返し、中身は `x`、`ys` の要素、`z` の並びになる。
要素の値は何でもよい。`ys` の中身は置き換える前に読むので、`xs` と `ys` が同じ配列でもよい（`replace_inner_self`）。
-/

/-- トップレベルの文の時点のメソッド表。 -/
abbrev methods : Methods := [ReplaceInner.«replace_inner»]

/-- 両端の間に `ys` を差し込む `rb_ary_splice` の計算。 -/
theorem splice_inner (x z : Value) (mid ys : List Value) :
    arySpliceE (x :: (mid ++ [z])) 1 mid.length ys = .ok (x :: (ys ++ [z])) := by
  have h1 : ¬ ((mid.length : Int) < 0) := by omega
  have h2 : ¬ ((((x :: (mid ++ [z])).length : Nat) : Int) ≤ 1) := by simp; omega
  have h3 : (1 : Int).toNat + (mid.length : Int).toNat = mid.length + 1 := by omega
  simp only [arySpliceE, h1, h2, h3, ite_false, show ¬ ((1 : Int) < 0) by decide]
  simp

/-- Range の添字への代入は `arySliceO` が決める。 -/
theorem set_range_eq {mode : IntMode} {a : Nat} {xs : List Value} {lo hi : Int} {x : Bool} {v : Value} {st : St} :
    arraySendMore mode a xs "[]=" [.range lo hi x, v] st = arySliceO a xs "[]=" [.range lo hi x, v] st mode := rfl

/-- 書き換えできる配列 `a` への `xs[1...-1] = ys` の1歩。 -/
theorem set_inner_run {mode : IntMode} {a b : Nat} {x z : Value} {mid ys : List Value} {st : St}
    (h : arrGet st.heap a = some (x :: (mid ++ [z]))) (hb : arrGet st.heap b = some ys) :
    arraySendO mode a "[]=" [.range 1 (-1) true, .ref "Array" b] st =
      (.ok (.ref "Array" b), st.setHeap a (.arr (x :: (ys ++ [z])))) := by
  have hr : aryRangeBegLen (some 1) (some (-1)) true (((x :: (mid ++ [z])).length : Nat) : Int) = some (1, (mid.length : Int)) := by
    simp [aryRangeBegLen]; omega
  simp [arraySendO, h]
  rw [set_range_eq]
  have hw : rangeNegWraps mode (some 1, some (-1), true) = false := by simp [rangeNegWraps]
  simp only [arySliceO, idxRange?, show (int64Ok 1 && int64Ok (-1)) = true from rfl, ite_true, hr, hw, Bool.false_eq_true, ite_false, aryRplE, arrGetF, hb, splice_inner]

/-- **`replace_inner(xs, ys)` は `xs` を返し、`xs` の両端の間を `ys` の要素に置き換える。** ほかの配列・オブジェクトと出力は変わらない。 -/
theorem replace_inner_call (a b : Nat) (x z : Value) (mid ys : List Value) (k : Nat) (c : Ctx) (st : St)
    (h : arrGet st.heap a = some (x :: (mid ++ [z]))) (hb : arrGet st.heap b = some ys) :
    table methods (k + 1) "replace_inner" [.ref "Array" a, .ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap.set a (.arr (x :: (ys ++ [z]))) }) := by
  refine table_call (m := ReplaceInner.«replace_inner»)
    (st2 := { st with env := [("xs", .ref "Array" a), ("ys", .ref "Array" b)], heap := st.heap.set a (.arr (x :: (ys ++ [z]))) }) rfl rfl ?_
  show denote (table methods k) ReplaceInner.«replace_inner».body c { st with env := [("xs", .ref "Array" a), ("ys", .ref "Array" b)] } = _
  rw [ReplaceInner.Code.«replace_inner_eq»]
  have p : ∀ st' : St, st'.heap = st.heap →
      dispatch (table methods k) (.ref "Array" a) "[]=" [.range 1 (-1) true, .ref "Array" b] c st' =
        (.ok (.ref "Array" b), st'.setHeap a (.arr (x :: (ys ++ [z])))) :=
    fun st' hs => by rw [dispatch_array, set_inner_run (hs ▸ h) (hs ▸ hb)]
  simp [rubym, ReplaceInner.Code.«replace_inner», p, St.setHeap]

/-- `ys` に `xs` 自身を渡すと、元の中身がまるごと両端の間に入る。 -/
theorem replace_inner_self (a : Nat) (x z : Value) (mid : List Value) (k : Nat) (c : Ctx) (st : St)
    (h : arrGet st.heap a = some (x :: (mid ++ [z]))) :
    table methods (k + 1) "replace_inner" [.ref "Array" a, .ref "Array" a] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap.set a (.arr (x :: (x :: (mid ++ [z]) ++ [z]))) }) :=
  replace_inner_call a a x z mid _ k c st h h

end SpinelSem.Specs.ReplaceInner
