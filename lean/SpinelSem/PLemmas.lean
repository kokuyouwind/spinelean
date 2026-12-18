import SpinelSem.ShowLemmas

/-!
# `p` の仕様の証明に使う補題

docs/decisions/2026-12-01-p.md。`p(v1, ...)` は、それぞれの `inspect` を1行ずつ出し、
引数なしなら nil、1つならその値、2つ以上なら引数を並べた新しい配列を返す。

- `pM_run`: どの引数も `inspect` が定まるなら、行を出して `pResultO` の値を返す
- `pM_one_run`・`pM_int_run`・`pM_str_run`: 引数1つの `p` は、その値をそのまま返す（デバッグ出力に使う形）
- `pM_nil_run`: 引数なしの `p` は何も出さずに nil を返す
- `pM_many_run`: 引数2つ以上の `p` は、引数を並べた配列を新しい番地に置いて返す
- `pM_outOfModel`: `inspect` が定まらない値（値オブジェクトなど）があれば、何も出さずに意味論の対象外
-/

namespace SpinelSem

section Run
variable {st : St} {c : Ctx}

/-- 配列・Hash・書き換えできる String・Set・Enumerator でない値の `inspect` は、ヒープによらない `valInspect?`。 -/
theorem inspectTop_of_scalar (h : Heap) {v : Value} (ha : ∀ a, v ≠ .ref "Array" a) (hh : ∀ a, v ≠ .ref "Hash" a)
    (hs : ∀ c a, v = .ref c a → structMembersH h c = none) (hS : ∀ a, v ≠ .ref "String" a) (hSet : ∀ a, v ≠ .ref "Set" a)
    (hE : ∀ a, v ≠ .ref "Enumerator" a) :
    inspectTop? h v = valInspect? v := by
  unfold inspectTop?
  cases v with
  | ref cls a =>
    have hs' := hs cls a rfl
    simp only [inspectV?]
    split <;> simp_all
  | _ => rfl

@[simp] theorem inspectTop_int (h : Heap) (n : Int) : inspectTop? h (.int n) = some (toString n) := rfl
@[simp] theorem inspectTop_nil (h : Heap) : inspectTop? h .nil = some "nil" := rfl
@[simp] theorem inspectTop_bool (h : Heap) (b : Bool) : inspectTop? h (.bool b) = some (if b then "true" else "false") := by
  cases b <;> rfl
@[simp] theorem inspectTop_str (h : Heap) (s : String) : inspectTop? h (.str s) = strInspect? s := rfl
@[simp] theorem inspectTop_float (h : Heap) (f : Float.Model) : inspectTop? h (.float f) = some (floatToS f) := rfl

/-- どの引数も `inspect` が定まるなら、`p` はその行を順に出し、`pResultO` の値を返す。 -/
theorem pM_run {vs : List Value} {ls : List String} (h : vs.mapM (inspectTop? st.heap) = some ls) :
    pM vs c st = pResultO vs { st with out := (ls.map (· ++ "\n")).reverse ++ st.out } := by
  simp [pM, pO, h]

/-- 引数なしの `p` は何も出さずに nil を返す。 -/
@[rubym] theorem pM_nil_run : pM [] c st = (.ok .nil, st) := by
  simp [pM, pO, pResultO]

/-- 引数1つの `p` は、その `inspect` を1行出して、値をそのまま（同じ参照のまま）返す。 -/
theorem pM_one_run {v : Value} {s : String} (h : inspectTop? st.heap v = some s) :
    pM [v] c st = (.ok v, { st with out := (s ++ "\n") :: st.out }) := by
  simp [pM, pO, h, pResultO]

/-- 整数1つの `p` は、その数字を1行出して、同じ整数を返す。 -/
@[rubym] theorem pM_int_run (n : Int) : pM [.int n] c st = (.ok (.int n), { st with out := (toString n ++ "\n") :: st.out }) :=
  pM_one_run (inspectTop_int _ n)

/-- 文字列1つの `p` は、引用符つきの表示（`String#inspect`）を1行出して、同じ文字列を返す。 -/
theorem pM_str_run {s t : String} (h : strInspect? s = some t) :
    pM [.str s] c st = (.ok (.str s), { st with out := (t ++ "\n") :: st.out }) :=
  pM_one_run (by simpa using h)

/-- 引数2つ以上の `p` は、行を順に出してから、引数を並べた配列を新しい番地に置いて返す。 -/
theorem pM_many_run {v w : Value} {vs : List Value} {ls : List String}
    (h : (v :: w :: vs).mapM (inspectTop? st.heap) = some ls) :
    pM (v :: w :: vs) c st =
      (.ok (.ref "Array" st.heap.length),
        { st with out := (ls.map (· ++ "\n")).reverse ++ st.out, heap := st.heap ++ [.arr (v :: w :: vs)] }) := by
  rw [pM_run h]; rfl

/-- `inspect` が定まらない値があれば、`p` は何も出さずに意味論の対象外になる。 -/
theorem pM_outOfModel {vs : List Value} (h : vs.mapM (inspectTop? st.heap) = none) :
    ∃ msg, pM vs c st = (.error (.outOfModel msg), st) := by
  exact ⟨"p of a value whose inspect is not in the semantics", by simp [pM, pO, h]⟩

end Run

end SpinelSem
