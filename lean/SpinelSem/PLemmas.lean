import SpinelSem.LogicLemmas

/-!
# `p` の仕様の証明に使う補題

docs/decisions/2026-12-01-p.md。`p(v1, ...)` は、それぞれの `inspect` を1行ずつ出し、
引数なしなら nil、1つならその値、2つ以上なら引数を並べた新しい配列を返す。

- `pM_run`: どの引数も `inspect` が定まるなら、行を出して `pResultO` の値を返す
- `pM_one_run`・`pM_int_run`・`pM_str_run`: 引数1つの `p` は、その値をそのまま返す（デバッグ出力に使う形）
- `pM_nil_run`: 引数なしの `p` は何も出さずに nil を返す
- `pM_many_run`: 引数2つ以上の `p` は、引数を並べた配列を新しい番地に置いて返す
- `pM_show`: `inspectTop?` で `inspect` が定まらない値（ユーザーのクラスのオブジェクトを含む値など）があれば、値ごとに `showO` で
  表示して書く（docs/decisions/2026-12-19-user-inspect.md。前の `pM_outOfModel` はこの変更で成り立たなくなったので外した）
-/

namespace SpinelSem

section Run
variable {st : St} {c : Ctx} {call : String → List Value → RubyM Value}

/-- 配列・Hash・書き換えできる String・Set・Enumerator でない値の `inspect` は、ヒープによらない `valInspect?`。 -/
theorem inspectTop_of_scalar (h : Heap) {v : Value} (ha : ∀ a, v ≠ .ref "Array" a) (hh : ∀ a, v ≠ .ref "Hash" a)
    (hs : ∀ c a, v = .ref c a → structMembersH h c = none) (hS : ∀ a, v ≠ .ref "String" a) (hSet : ∀ a, v ≠ .ref "Set" a)
    (hE : ∀ a, v ≠ .ref "Enumerator" a) (hC : ∀ a, v ≠ .ref "Enumerator::Chain" a) (hP : ∀ a, v ≠ .ref "Enumerator::Product" a) :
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
    pM call vs c st = pResultO vs { st with out := (ls.map (· ++ "\n")).reverse ++ st.out } := by
  simp [pM, pD, pO, h]

/-- 引数なしの `p` は何も出さずに nil を返す。 -/
@[rubym] theorem pM_nil_run : pM call [] c st = (.ok .nil, st) := by
  simp [pM, pD, pO, pResultO]

/-- 引数1つの `p` は、その `inspect` を1行出して、値をそのまま（同じ参照のまま）返す。 -/
theorem pM_one_run {v : Value} {s : String} (h : inspectTop? st.heap v = some s) :
    pM call [v] c st = (.ok v, { st with out := (s ++ "\n") :: st.out }) := by
  simp [pM, pD, pO, h, pResultO]

/-- 整数1つの `p` は、その数字を1行出して、同じ整数を返す。 -/
@[rubym] theorem pM_int_run (n : Int) : pM call [.int n] c st = (.ok (.int n), { st with out := (toString n ++ "\n") :: st.out }) :=
  pM_one_run (inspectTop_int _ n)

/-- 文字列1つの `p` は、引用符つきの表示（`String#inspect`）を1行出して、同じ文字列を返す。 -/
theorem pM_str_run {s t : String} (h : strInspect? s = some t) :
    pM call [.str s] c st = (.ok (.str s), { st with out := (t ++ "\n") :: st.out }) :=
  pM_one_run (by simpa using h)

/-- 引数2つ以上の `p` は、行を順に出してから、引数を並べた配列を新しい番地に置いて返す。 -/
theorem pM_many_run {v w : Value} {vs : List Value} {ls : List String}
    (h : (v :: w :: vs).mapM (inspectTop? st.heap) = some ls) :
    pM call (v :: w :: vs) c st =
      (.ok (.ref "Array" st.heap.length),
        { st with out := (ls.map (· ++ "\n")).reverse ++ st.out, heap := st.heap ++ [.arr (v :: w :: vs)] }) := by
  rw [pM_run h]; rfl

/-- `inspectTop?` で `inspect` が定まらない値があれば、`p` は値ごとに `showO` で表示して書く（ユーザーのクラスの
オブジェクトは、クラスの `inspect` か既定の `Object#inspect`。docs/decisions/2026-12-19-user-inspect.md）。 -/
theorem pM_show {vs : List Value} (h : vs.mapM (inspectTop? st.heap) = none) :
    pM call vs c st = bindO (pLinesO (fun g ws s => call g ws c s) vs st) (fun _ st1 => pResultO vs st1) := by
  simp [pM, pD, h]

end Run

end SpinelSem
