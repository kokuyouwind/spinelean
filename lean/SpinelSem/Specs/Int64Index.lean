import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Int64Index
import SpinelSem.IndexCallLemmas

/-!
# tests/programs/int64_index.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Int64Index.Code.<メソッド名>`）と、
それが評価器と一致すること（`Int64Index.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Int64Index.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Int64Index

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int64_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Int64Index.program =
      { stdout := "30\n10\nnil\nnil\nnil\n\"b\"\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `xs[i]` と `s[i]` を、どんな Integer の添字でも

添字の前提は1つもない。`long`（64ビット）に収まらない添字は RangeError、収まって列の中を指す添字は要素、ほかは nil になる。境界の
`2^63 - 1`・`2^63`・`-2^63`・`-2^63 - 1` でどちらになるかも、この式で決まる。
-/

/-- `long` に収まらない Integer を添字にしたときの RangeError。 -/
def bigIndex : Error := .exc "RangeError" "bignum too big to convert into 'long'"

/-- **`pick(xs, i)` の仕様**: どんな Integer `i` でも、`i` が `long` に収まらなければ RangeError、`-長さ ≤ i < 長さ` なら `i` 番目
（負なら後ろから数えた）の要素、ほかは nil。状態は変えない。Ruby の配列の長さは `long` に収まる。 -/
theorem pick_call (ms : Methods) (hf : ms.find? "pick" = some Int64Index.«pick») (b k : Nat) (xs : List Value) (i : Int) (c : Ctx)
    (st : St) (ha : arrGet st.heap b = some xs) (hl : xs.length ≤ 2 ^ 63 - 1) :
    table ms (k + 1) "pick" [.ref "Array" b, .int i] c st =
      (if i < -2 ^ 63 ∨ 2 ^ 63 - 1 < i then .error bigIndex
       else if -(xs.length : Int) ≤ i ∧ i < xs.length then .ok (xs.getD (if i < 0 then i + xs.length else i).toNat .nil)
       else .ok .nil, st) := by
  have hb : denote (table ms k) Int64Index.«pick».body c { st with env := Int64Index.«pick».params.zip [.ref "Array" b, .int i] } =
      (arrIndexE xs i, { st with env := [("xs", .ref "Array" b), ("i", .int i)] }) := by
    rw [Int64Index.Code.«pick_eq»]
    simp only [Int64Index.Code.«pick», Int64Index.«pick», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
      List.lookup, bindO_ok, show ("i" == "xs") = false by decide, beq_self_eq_true, dispatch_array]
    exact arr_index_run (st := { st with env := [("xs", .ref "Array" b), ("i", .int i)] }) rfl ha i
  rw [table_call_index hf rfl hb fun _ => arrIndexE_error, arrIndexE_cases xs i hl]
  rfl

/-- **`letter(s, i)` の仕様**: どんな Integer `i` でも、`i` が `long` に収まらなければ RangeError、`-長さ ≤ i < 長さ` なら `i` 番目
（負なら後ろから数えた）の1文字、ほかは nil。状態は変えない。Ruby の文字列の長さは `long` に収まる。 -/
theorem letter_call (ms : Methods) (hf : ms.find? "letter" = some Int64Index.«letter») (k : Nat) (s : String) (i : Int) (c : Ctx)
    (st : St) (hl : s.toList.length ≤ 2 ^ 63 - 1) :
    table ms (k + 1) "letter" [.str s, .int i] c st =
      (if i < -2 ^ 63 ∨ 2 ^ 63 - 1 < i then .error bigIndex
       else if -(s.toList.length : Int) ≤ i ∧ i < s.toList.length then
         .ok (.str (String.singleton (s.toList.getD (if i < 0 then i + s.toList.length else i).toNat 'a')))
       else .ok .nil, st) := by
  have hb : denote (table ms k) Int64Index.«letter».body c { st with env := Int64Index.«letter».params.zip [.str s, .int i] } =
      (strIndexE s i, { st with env := [("s", .str s), ("i", .int i)] }) := by
    rw [Int64Index.Code.«letter_eq»]
    simp only [Int64Index.Code.«letter», Int64Index.«letter», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
      List.lookup, bindO_ok, show ("i" == "s") = false by decide, beq_self_eq_true]
    rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp), evalSend_index]
    cases strIndexE s i <;> rfl
  rw [table_call_index hf rfl hb fun _ => strIndexE_error, strIndexE_cases s i hl]
  rfl

/-- **境界の1つ手前と境界**: どんな配列でも、`2^63 - 1` 番目は nil、`2^63` 番目は RangeError。 -/
theorem pick_boundary (ms : Methods) (hf : ms.find? "pick" = some Int64Index.«pick») (b k : Nat) (xs : List Value) (c : Ctx)
    (st : St) (ha : arrGet st.heap b = some xs) (hl : xs.length ≤ 2 ^ 63 - 1) :
    table ms (k + 1) "pick" [.ref "Array" b, .int (2 ^ 63 - 1)] c st = (.ok .nil, st) ∧
      table ms (k + 1) "pick" [.ref "Array" b, .int (2 ^ 63)] c st = (.error bigIndex, st) := by
  rw [pick_call ms hf b k xs _ c st ha hl, pick_call ms hf b k xs _ c st ha hl]
  constructor
  · rw [ite_eq_right (by decide), ite_eq_right (by omega)]
  · rw [ite_eq_left (by decide)]

end SpinelSem.Specs.Int64Index
