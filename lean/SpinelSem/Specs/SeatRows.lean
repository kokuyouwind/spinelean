import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SeatRows

/-!
# tests/programs/seat_rows.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SeatRows.Code.<メソッド名>`）と、
それが評価器と一致すること（`SeatRows.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SeatRows.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SeatRows

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/seat_rows.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SeatRows.program =
      { stdout := "3 seats: [nil, nil, nil]\n0 seats: []\nArgumentError: negative array size\nTypeError: no implicit conversion of String into Integer\n2 seats: [nil, nil]\nTypeError: no implicit conversion from nil to integer\nArgumentError: array size too big\nRangeError: bignum too big to convert into 'long'\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
- `seats_count`: `0 ≤ n ≤ 2^30` なら、`seats(n)` は nil が `n` 個並んだ新しい配列を返す
- `seats_negative`: `n` が負（int64 に収まる）なら ArgumentError
- `seats_copy`: 配列を渡すと、同じ中身の新しい配列（写し）を返す
- `seats_string`: String を渡すと TypeError
-/

theorem nilConvO_array_new (m : IntMode) (v : Value) (st : St) :
    nilConvO m "%conv" [.str "%array_new", v] st = arrayNew1O v st := rfl

/-- `Array.new(v)`（`nil.%conv("%array_new", v)`）は `arrayNew1O`。 -/
theorem array_new_run (call : Callee) (v : Value) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%array_new", v] c st = arrayNew1O v st := by
  simp [dispatch, dispatchO, convO, convKind, convToARecv, nilConvO_array_new]

/-- `seats(v)` は `Array.new(v)`。 -/
theorem seats_body (call : Callee) (v : Value) (c : Ctx) (st : St) :
    denote call SeatRows.«seats».body c { st with env := SeatRows.«seats».params.zip [v] } =
      arrayNew1O v { st with env := [("n", v)] } := by
  rw [SeatRows.Code.«seats_eq»]
  exact array_new_run call v c { st with env := [("n", v)] }

/-- **`seats(n)` は nil が `n` 個並んだ新しい配列を返す**（`0 ≤ n ≤ 2^30`）。 -/
theorem seats_count (ms : Methods) (hs : ms.find? "seats" = some SeatRows.«seats») (n : Nat) (hn : n ≤ 2 ^ 30) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "seats" [.int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (List.replicate n .nil)] }) := by
  have hb := seats_body (table ms k) (.int n) c st
  have ha : arraySizeE (.int n) = .ok (n : Int) := by
    have h64 : inInt64 (n : Int) = true := (inInt64_iff _).2 (by omega)
    have h1 : ¬ ((n : Int) < 0) := by omega
    have h2 : ¬ ((n : Int) > aryMaxSize) := by simp only [aryMaxSize]; omega
    have h3 : ¬ ((n : Int) > 2 ^ 30) := by omega
    simp only [arraySizeE, numToLongE, h64, ite_true, Except.bind, h1, h2, h3, ite_false]
  rw [table_call hs rfl (hb.trans (by simp only [arrayNew1O, arrayNewO, ha]; rfl))]
  simp

/-- **`n` が負なら ArgumentError**（`n` は int64 に収まる）。 -/
theorem seats_negative (ms : Methods) (hs : ms.find? "seats" = some SeatRows.«seats») (n : Int) (hn : n < 0) (h64 : inInt64 n = true)
    (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "seats" [.int n] c st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  have hb := seats_body (table ms k) (.int n) c st
  have ha : arraySizeE (.int n) = .error (.exc "ArgumentError" "negative array size") := by
    simp only [arraySizeE, numToLongE, h64, ite_true, Except.bind, hn]
  rw [table_call_error (e := .exc "ArgumentError" "negative array size") (st2 := { st with env := [("n", .int n)] }) hs rfl
    (hb.trans (by simp only [arrayNew1O, arrayNewO, ha]))]
  rfl

/-- **配列を渡すと、同じ中身の新しい配列を返す**。 -/
theorem seats_copy (ms : Methods) (hs : ms.find? "seats" = some SeatRows.«seats») {a : Nat} {xs : List Value} (k : Nat) (c : Ctx) (st : St)
    (ha : arrGetF st.heap a = some xs) :
    table ms (k + 1) "seats" [.ref "Array" a] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr xs] }) := by
  have hb := seats_body (table ms k) (.ref "Array" a) c st
  rw [table_call hs rfl (hb.trans (by simp only [arrayNew1O, ha]; rfl))]

/-- **String を渡すと TypeError**。 -/
theorem seats_string (ms : Methods) (hs : ms.find? "seats" = some SeatRows.«seats») (s : String) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "seats" [.str s] c st = (.error (.exc "TypeError" "no implicit conversion of String into Integer"), st) := by
  have hb := seats_body (table ms k) (.str s) c st
  rw [table_call_error (e := .exc "TypeError" "no implicit conversion of String into Integer") (st2 := { st with env := [("n", .str s)] }) hs rfl
    (hb.trans (by rfl))]
  rfl

end SpinelSem.Specs.SeatRows
