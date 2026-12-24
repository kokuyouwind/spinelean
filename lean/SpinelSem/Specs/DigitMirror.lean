import SpinelSem.SpecSupport
import SpinelSem.YieldLemmas
import SpinelSem.FromRuby.DigitMirror

/-!
# tests/programs/digit_mirror.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DigitMirror.Code.<メソッド名>`）と、
それが評価器と一致すること（`DigitMirror.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DigitMirror.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DigitMirror

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/digit_mirror.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DigitMirror.program =
      { stdout := "121\n[[4, 7], [7, 4]]\n[4, 7]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値を2つ渡す `each`

docs/decisions/2026-12-24-enum-each-forms.md。`yield @a, @b` は、読む前の書き換え（`harness/source_rewrite_enum_each.rb`）で、新しい配列
`[@a, @b]` を1つ渡す `yield` になる。引数が2つのブロックは、受けた配列を分けて受け取る。

- `each_run`: `each` は、`[a, b]`・`[b, a]` の新しい配列をこの順に1回ずつブロックに渡す（ブロックは何でもよい）
- `mirrored_call`: 2桁の数 `10a + b` と、桁を入れ替えた `10b + a` の和は `11 * (a + b)`
-/

/-- トップレベルの文の時点のメソッド表。 -/
def methods : Methods := [DigitMirror.«mirrored»] ++ DigitMirror.«Digits».toMethods

/-- `Digits.new(a, b)` の値。 -/
abbrev digits (a b : Value) : Value := .obj "Digits" [("@b", b), ("@a", a)]

/-- `Digits#each` の中のローカル変数。 -/
abbrev inEach (a b : Value) : Env := [(blockMarker, .bool true), (selfKey, digits a b)]

/-- **`each` の仕様**（高階）: ブロック `y` に、新しい配列 `[a, b]` を、次に新しい配列 `[b, a]` を渡し、2回目のブロックの値を返す。 -/
theorem each_run {k : Nat} {c : Ctx} {st s1 s2 : St} {a b v w : Value} {y : Blk}
    (h1 : y [.ref "Array" st.heap.length] { st with env := inEach a b, heap := st.heap ++ [.arr [a, b]] } = (.ok v, s1))
    (he : s1.env = inEach a b)
    (h2 : y [.ref "Array" s1.heap.length] { s1 with heap := s1.heap ++ [.arr [b, a]] } = (.ok w, s2)) :
    table methods (k + 1) (blockName (methodKey "Digits" "each")) [digits a b] { c with blk := some y } st =
      (.ok w, { s2 with env := st.env }) := by
  refine table_block_call (m := ClassMember.toMethod "Digits" (.defn DigitMirror.Digits.«each»)) rfl rfl rfl rfl ?_
  show denote (table methods k) DigitMirror.Digits.«each».body _ { st with env := inEach a b } = _
  rw [DigitMirror.Code.Digits.«each_eq»]
  have hc : ∀ (s : St) (c' : Ctx), s.env = inEach a b →
      ivar "@a" c' s = (.ok a, s) ∧ ivar "@b" c' s = (.ok b, s) := fun s c' h => by
    constructor <;> rw [ivar_run_of _ (fs := [("@b", b), ("@a", a)]) (by rw [h]; rfl)] <;> rfl
  have hl : ∀ (vs : List Value) (s : St) (c' : Ctx),
      arrLit vs c' s = (.ok (.ref "Array" s.heap.length), { s with heap := s.heap ++ [.arr vs] }) := fun _ _ _ => rfl
  simp only [DigitMirror.Code.Digits.«each», RubyM.bind_run, (hc { st with env := inEach a b } _ rfl).1,
    (hc { st with env := inEach a b } _ rfl).2, bindO_ok, hl]
  rw [yieldM_run (y := y) rfl (u := .bool true) rfl, h1]
  simp only [bindO_ok, (hc s1 _ he).1, (hc s1 _ he).2]
  rw [yieldM_run (y := y) rfl (u := .bool true) (by rw [he]; rfl), h2]

/-- `mirrored` のブロック `{ |x, y| sum += 10 * x + y }` の1回分: 配列 `[x, y]` を受けて、呼び出し元の `sum` に `10x + y` を足す。 -/
theorem block_run {c : Ctx} {s : St} {a b x y t t' : Int} {i : Nat} {F : List Env}
    (hf : s.frames = [("sum", .int t), ("a", .int a), ("b", .int b)] :: F) (hi : arrGet s.heap i = some [.int x, .int y])
    (hx : 0 ≤ x ∧ x ≤ 9) (hy : 0 ≤ y ∧ y ≤ 9) (ht : 0 ≤ t ∧ t ≤ 99) (ht' : t' = t + (10 * x + y)) :
    yieldBlkO ["x", "y"] ["x", "y"] ((do
        assign "sum" (← binop .add (← var "sum") (← binop .add (← binop .mul (← lit 10) (← var "x")) (← var "y"))) : RubyM Value) c)
      [.ref "Array" i] s =
      (.ok (.int t'), { s with frames := [("sum", .int t'), ("a", .int a), ("b", .int b)] :: F }) := by
  subst ht'
  have f10 : Fits c.mode 10 := fits_of_le (by decide) (by decide)
  have f1 : Fits c.mode (10 * x) := fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)
  have f2 : Fits c.mode (10 * x + y) := fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)
  have f3 : Fits c.mode (t + (10 * x + y)) := fits_of_le (by simp only [int64Min]; omega) (by simp only [int64Max]; omega)
  have hargs : yieldArgs ["x", "y"] [.ref "Array" i] s.heap = [.int x, .int y] := by
    simp [yieldArgs, arrGetF, hi]
  rw [yieldBlkO_cons hf, hargs]
  simp [bindParams, Env.set, Env.lookup_cons, lit_run f10, evalBinOp_mul f1, evalBinOp_add f2, evalBinOp_add f3, rubym, restoreVars, List.lookup]

/-- `Digits.new(a, b)` は、2つの値を覚えたオブジェクトを作り、状態を変えない。 -/
theorem digits_new {k : Nat} {c : Ctx} {st : St} {a b : Value} :
    newObj (table methods (k + 1)) "Digits" [a, b] c st = (.ok (digits a b), st) := by
  refine newObj_of_body (m := DigitMirror.Digits.«initialize») (v := b)
    { st with env := [(ctorKey, digits a b), ("a", a), ("b", b)] } rfl rfl rfl ?_ ?_ rfl rfl
  · rw [DigitMirror.Code.Digits.«initialize_eq»]
    simp [DigitMirror.Code.Digits.«initialize», rubym, ivarSet, ivarSetO, curRef, setIvar, List.lookup, ctorKey, Env.set, Env.put,
      DigitMirror.Digits.«initialize»]
  · simp [Env.lookup, List.lookup]

/-- **`mirrored(a, b)` の仕様**: `a`・`b` が 0 から 9 なら、`11 * (a + b)`（11 の倍数）を返す。出力も、もとからあった配列やオブジェクトも変えない。 -/
theorem mirrored_call {k : Nat} {c : Ctx} {st : St} {a b : Int} (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9) :
    table methods (k + 2) "mirrored" [.int a, .int b] c st =
      (.ok (.int (11 * (a + b))), { st with heap := st.heap ++ [.arr [.int a, .int b], .arr [.int b, .int a]] }) := by
  let E : Int → Env := fun t => [("sum", .int t), ("a", .int a), ("b", .int b)]
  have f0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let Y : Blk := yieldBlkO ["x", "y"] ["x", "y"] ((do
        assign "sum" (← binop .add (← var "sum") (← binop .add (← binop .mul (← lit 10) (← var "x")) (← var "y"))) : RubyM Value) c)
  let H1 : Heap := st.heap ++ [.arr [.int a, .int b]]
  have h1 := block_run (c := c) (t := 0) (t' := 10 * a + b) (a := a) (b := b) (F := st.frames)
    (s := { st with env := inEach (.int a) (.int b), heap := H1, frames := E 0 :: st.frames }) (i := st.heap.length)
    rfl (arrGet_append_self _ _) ha hb (by omega) (by omega)
  have h2 := block_run (c := c) (t := 10 * a + b) (t' := 11 * (a + b)) (a := a) (b := b) (F := st.frames)
    (s := { st with env := inEach (.int a) (.int b), heap := H1 ++ [.arr [.int b, .int a]], frames := E (10 * a + b) :: st.frames })
    (i := H1.length) rfl (arrGet_append_self _ _) hb ha (by omega) (by omega)
  have hE := each_run (k := k) (c := c) (st := { st with env := E 0, frames := E 0 :: st.frames }) (y := Y) h1 rfl h2
  refine table_call (m := DigitMirror.«mirrored») rfl rfl (v := .int (11 * (a + b))) (st2 := { st with env := E (11 * (a + b)), heap := H1 ++ [.arr [.int b, .int a]] }) ?_ |>.trans ?_
  · show denote (table methods (k + 1)) DigitMirror.«mirrored».body c { st with env := [("a", .int a), ("b", .int b)] } = _
    rw [DigitMirror.Code.«mirrored_eq»]
    have ha' : var "a" c { st with env := E 0 } = (.ok (.int a), { st with env := E 0 }) := rfl
    have hb' : var "b" c { st with env := E 0 } = (.ok (.int b), { st with env := E 0 }) := rfl
    have hs : (({ st with env := [("a", .int a), ("b", .int b)] } : St).env.set "sum" (.int 0)) = E 0 := by simp [Env.set, E]
    simp -implicitDefEqProofs only [DigitMirror.Code.«mirrored», RubyM.bind_run, bindO_ok, lit_run f0, assign_run, hs, ha', hb', digits_new]
    rw [sendBlock_obj _ _ _ (by decide), callBlockO_ok hE rfl]
    simp only [bindO_ok, var_run]
    rfl
  · simp [H1]

end SpinelSem.Specs.DigitMirror
