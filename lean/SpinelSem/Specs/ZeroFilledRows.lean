import SpinelSem.ArrayMoreLemmas
import SpinelSem.MarshalLemmas
import SpinelSem.RestLemmas
import SpinelSem.SpecSupport
import SpinelSem.SymConstLemmas
import SpinelSem.WithIndexLemmas
import SpinelSem.FromRuby.ZeroFilledRows

/-!
# tests/programs/zero_filled_rows.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ZeroFilledRows.Code.<メソッド名>`）と、
それが評価器と一致すること（`ZeroFilledRows.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ZeroFilledRows.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ZeroFilledRows

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/zero_filled_rows.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ZeroFilledRows.program =
      { stdout := "[0, 0, 0]\n[]\n[]\n[7, 7]\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `prepend` した initialize と `Array.new`

読む前の書き換え（`harness/source_rewrite_core_init.rb`、docs/decisions/2026-12-25-core-initialize.md）は、`ZeroFilled#initialize` を
作りかけの配列 `__sr_o` を受け取る関数 `__sr_init_Array_1` にし、`Array.new(width)` を「空の配列を作って、効いている initialize を呼ぶ」に直す。
効いているかは、隠れた変数 `$__sr_init_Array`（0 なら `prepend` の前、1 なら後）が持つ。

- `initialize_call`: 幅だけを渡した initialize は、作りかけの配列を、`0` が `width` 個並んだものにする
- `blank_row_call`: `prepend` の後の `blank_row(width)` は、`0` が `width` 個並んだ新しい配列を返す
-/

/-- `xs.replace(ys)` は、`xs` の中身を `ys` にして `xs` を返す。 -/
theorem replace_run {mode : IntMode} {a b : Nat} {xs ys : List Value} {st : St} (ha : arrGet st.heap a = some xs)
    (hb : arrGet st.heap b = some ys) :
    arraySendO mode a "replace" [.ref "Array" b] st = (.ok (.ref "Array" a), st.setHeap a (.arr ys)) := by
  have e : arraySendO mode a "replace" [.ref "Array" b] st = (match arrGetF st.heap b with
      | some ys => (.ok (.ref "Array" a), st.setHeap a (.arr ys))
      | none => (.error danglingError, st)) := by
    simp only [arraySendO, ha]; rfl
  have hb' : arrGetF st.heap b = some ys := by
    have := arrGet_some hb
    simp [arrGetF, arrGet, this]
  rw [e, hb']

/-- `Array.new(n, v)` の長さ（`nil.%conv("%array_size", n)`）は、2^30 以下ならそのまま。 -/
theorem array_size_run (call : Callee) {n : Nat} (hn : n ≤ 2 ^ 30) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%array_size", .int n] c st = (.ok (.int n), st) := by
  have h64 : inInt64 (n : Int) = true := (inInt64_iff _).2 (by omega)
  have h1 : ¬ ((n : Int) < 0) := by omega
  have h2 : ¬ ((n : Int) > aryMaxSize) := by simp only [aryMaxSize]; omega
  have h3 : ¬ (1073741824 < (n : Int)) := by omega
  simp [dispatch, dispatchO, convO, convKind, convToARecv, nilConvO, h64, h1, h2, h3]

/-- **`Array.new(n)` が呼ぶ `ZeroFilled#initialize` は、作りかけの配列を `0` が `n` 個の配列にする**（`n` は 2^30 以下）。 -/
theorem initialize_call (ms : Methods) (hf : ms.find? "__sr_init_Array_1" = some ZeroFilledRows.«__sr_init_Array_1») (n : Nat)
    (hn : n ≤ 2 ^ 30) (k : Nat) (c : Ctx) (st : St) {o : Nat} {xs : List Value} (ho : arrGet st.heap o = some xs) :
    table ms (k + 1) "__sr_init_Array_1" [.ref "Array" o, .int n] c st =
      (.ok (.ref "Array" o), { st with heap :=
        ((st.heap ++ [.arr [.int 0], .arr (List.replicate n (Value.int 0))] : Heap)).set o (.arr (List.replicate n (Value.int 0))) }) := by
  let E : Env := [("value", .int 0), ("__sr_o", .ref "Array" o), ("size", .int n)]
  have ho' : arrGet (st.heap ++ [.arr [.int 0], .arr (List.replicate n (Value.int 0))]) o = some xs :=
    arrGet_append_list ho _
  have hl : arrGet (st.heap ++ [.arr [.int 0]]) st.heap.length = some [.int 0] := by simp [arrGet]
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have ht := binopO_arr_times (mode := c.mode) (st := { st with env := E, heap := st.heap ++ [.arr [.int 0]] })
    (a := st.heap.length) hl (n := n) (by simpa using hn)
  have hb : denote (table ms k) (ZeroFilledRows.«__sr_init_Array_1».withDefaults 2).body c
      { st with env := ZeroFilledRows.«__sr_init_Array_1».params.zip [.ref "Array" o, .int n] } =
      (.ok (.ref "Array" o), { st with env := E, heap :=
        ((st.heap ++ [.arr [.int 0], .arr (List.replicate n (Value.int 0))] : Heap)).set o (.arr (List.replicate n (Value.int 0))) }) := by
    simp only [MethodDef.withDefaults, defaultsPrefix, ZeroFilledRows.«__sr_init_Array_1», List.length, List.drop, List.zip, List.zipWith, denote_unfold]
    simp [RubyM.bind_run, lit_run h0, var_run, Env.lookup, arrLit, allocO, assign_run, Env.set]
    simp only [show List.lookup "size" [("value", Value.int 0), ("__sr_o", .ref "Array" o), ("size", .int n)] = some (.int n) by rfl,
      show List.lookup "__sr_o" [("value", Value.int 0), ("__sr_o", .ref "Array" o), ("size", .int n)] = some (.ref "Array" o) by rfl]
    simp only [strLit, show evalStr "%array_size" = .ok (.str "%array_size") by rfl, liftE_ok, bindO_ok, show List.lookup "size" [("value", Value.int 0), ("__sr_o", .ref "Array" o), ("size", .int n)] = some (.int n) by rfl]
    rw [array_size_run _ hn, bindO_ok]
    rw [show binop .mul (.ref "Array" st.heap.length) (.int n) c _ = _ from ht]
    simp only [allocO, bindO_ok, List.append_assoc, List.cons_append, List.nil_append, List.flatten_replicate_singleton]
    have hr : arrGet (st.heap ++ [.arr [.int 0], .arr (List.replicate n (Value.int 0))]) (st.heap ++ [HeapObj.arr [.int 0]]).length =
        some (List.replicate n (.int 0)) := by simp [arrGet]
    rw [dispatch_array (f := "replace") (hf := ⟨by decide, by decide⟩)]
    exact replace_run ho' hr
  rw [table_call_opt hf (by simp [ZeroFilledRows.«__sr_init_Array_1»]) (by rfl) hb (by rfl)]

/-- **`prepend` の後の `blank_row(n)` は、`0` が `n` 個並んだ新しい配列を返す**（`n` は 2^30 以下）。 -/
theorem blank_row_call (ms : Methods) (hb : ms.find? "blank_row" = some ZeroFilledRows.«blank_row»)
    (hf : ms.find? "__sr_init_Array_1" = some ZeroFilledRows.«__sr_init_Array_1») (n : Nat) (hn : n ≤ 2 ^ 30) (k : Nat) (c : Ctx)
    (st : St) {a : Nat} (hK : constGet st.heap "$__sr_init_Array" = some (.ref "Array" a)) (ha : arrGet st.heap a = some [.int 1]) :
    ∃ st2 : St, table ms (k + 2) "blank_row" [.int n] c st = (.ok (.ref "Array" st.heap.length), st2) ∧
      arrGet st2.heap st.heap.length = some (List.replicate n (.int 0)) ∧ st2.out = st.out := by
  let H : Heap := st.heap ++ [.arr []]
  have hK' : constGet H "$__sr_init_Array" = some (.ref "Array" a) := constGet_append_of_some hK _
  have ha' : arrGet H a = some [.int 1] := arrGet_append_list ha _
  have ho : arrGet H st.heap.length = some [] := by simp [H, arrGet]
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by omega) (by omega)
  let st1 : St := { st with env := [("__sr_1", .ref "Array" st.heap.length), ("width", .int n)], heap := H }
  have hi := initialize_call ms hf n hn k c st1 (o := st.heap.length) (xs := []) ho
  have hidx : arrIndex [.int 1] 0 = .int 1 := by simp [arrIndex, normIndex]
  have hr : denote (table ms (k + 1)) ZeroFilledRows.«blank_row».body c
      { st with env := ZeroFilledRows.«blank_row».params.zip [.int n] } =
      (.ok (.ref "Array" st.heap.length), { st1 with heap :=
        ((H ++ [.arr [.int 0], .arr (List.replicate n (Value.int 0))] : Heap)).set st.heap.length (.arr (List.replicate n (Value.int 0))) }) := by
    rw [ZeroFilledRows.Code.«blank_row_eq»]
    simp only [ZeroFilledRows.Code.«blank_row», ZeroFilledRows.«blank_row», List.zip, List.zipWith, RubyM.bind_run]
    simp [arrLit, allocO, assign_run, Env.set]
    rw [show constM "$__sr_init_Array" c _ = _ from constM_run (st := st1) hK']
    simp only [bindO_ok, lit_run h0, lit_run h1, dispatch_array, arr_index_lit_run (st := st1) rfl ha' (i := 0), hidx, binop_int]
    simp only [show evalBinOp c.mode .eq (.int 1) (.int 1) = .ok (.bool true) by rfl, liftE_ok, bindO_ok]
    rw [ite_eq_left (by rfl)]
    simp only [RubyM.bind_run, var_run, bindO_ok, Env.lookup,
      show List.lookup "__sr_1" st1.env = some (.ref "Array" st.heap.length) by rfl,
      show List.lookup "width" st1.env = some (.int n) by rfl]
    rw [show table ms (k + 1) "__sr_init_Array_1" _ c _ = _ from hi]
    rfl
  exact ⟨_, table_call hb rfl hr, by simp [H, arrGet], rfl⟩

end SpinelSem.Specs.ZeroFilledRows
