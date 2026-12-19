import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MarshalDeepCopy
import SpinelSem.MarshalLemmas
import SpinelSem.StrUtf8Lemmas

/-!
# tests/programs/marshal_deep_copy.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MarshalDeepCopy.Code.<メソッド名>`）と、
それが評価器と一致すること（`MarshalDeepCopy.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MarshalDeepCopy.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MarshalDeepCopy

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/marshal_deep_copy.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MarshalDeepCopy.program =
      { stdout := "[3, -1, 200, 70000]\n[3, -1, 200, 70000, 5]\ntrue\n[[1, 2], [3]]\n[[1, 2, 9], [3]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `Marshal.load(Marshal.dump(xs))` の深い写し

docs/decisions/2026-12-19-marshal.md。補題は `lean/SpinelSem/MarshalLemmas.lean`。

- `deep_copy_call`: `deep_copy(xs)` は、xs と同じ要素の新しい配列。途中で `Marshal.dump` が書いたバイト（`mIntArrBytes xs`。
  CRuby のものと同じと決まっている）の String をヒープに置く。元の配列は変えない。要素は Fixnum の形 `i` で書ける Integer
  （−2^30 ≤ x < 2^30）、長さは 2^30 未満
- `deep_copy_fresh`: 写しは元と別の配列（番地が違う）で、中身は同じ。元の配列の中身は変わらない
-/

/-- `Marshal.dump(v)`（`nil.%conv("%marshal_dump", v)`）は `marshalDumpO`。 -/
theorem dispatch_marshal_dump (call : Callee) (v : Value) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%marshal_dump", v] c st = marshalDumpO v st := by
  simp [dispatch, dispatchO, convO, convKind, convToARecv, nilConvO]

/-- `Marshal.load(s)`（`nil.%conv("%marshal_load", s)`）は `marshalLoadO`。 -/
theorem dispatch_marshal_load (call : Callee) (v : Value) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%marshal_load", v] c st = marshalLoadO v st := by
  simp [dispatch, dispatchO, convO, convKind, convToARecv, nilConvO]

/-- **`deep_copy(xs)` の仕様**: 要素が −2^30 以上 2^30 未満の Integer で、長さが 2^30 未満の配列 xs なら、`deep_copy(xs)` は
xs と同じ要素の新しい配列（番地はいまのヒープの長さ + 1）。途中で、`Marshal.dump` が書いたバイト `mIntArrBytes xs` の
ASCII-8BIT の String（番地はいまのヒープの長さ）を置く。元の配列は変えない。 -/
theorem deep_copy_call (ms : Methods) (hf : ms.find? "deep_copy" = some MarshalDeepCopy.«deep_copy») (pa : Nat)
    (xs : List Int) (k : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map Value.int))
    (hx : ∀ x ∈ xs, MFix x) (hl : xs.length < 2 ^ 30) :
    table ms (k + 2) "deep_copy" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.byteStr .binary (mIntArrBytes xs), .arr (xs.map Value.int)] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := MarshalDeepCopy.«deep_copy») (vs := [.ref "Array" pa])
    (st2 := { st with env := [("xs", .ref "Array" pa)], heap := st.heap ++ [.byteStr .binary (mIntArrBytes xs), .arr (xs.map Value.int)] })
    (v := .ref "Array" (st.heap.length + 1)) hf rfl (by
      rw [MarshalDeepCopy.Code.«deep_copy_eq»]
      have hp : MarshalDeepCopy.«deep_copy».params = ["xs"] := rfl
      simp only [MarshalDeepCopy.Code.«deep_copy», hp, RubyM.bind_run, var_run, strLit_run_utf8, bindO_ok,
        List.zip_cons_cons, List.zip_nil_left]
      have hlx : Env.lookup [("xs", Value.ref "Array" pa)] "xs" = .ref "Array" pa := by simp [Env.lookup_cons]
      rw [hlx, dispatch_marshal_dump,
        marshalDumpO_ints ⟨[("xs", Value.ref "Array" pa)], st.out, st.heap, st.frames⟩ pa xs ha hx, bindO_ok]
      simp only [dispatch_marshal_load]
      rw [marshalLoadO_ints _ st.heap.length xs (by simp [marshalSrc]) hx hl]
      simp [List.append_assoc])
  rw [h]

/-- **写しは別の配列で、中身は同じ**: `deep_copy(xs)` の結果の番地は xs と違い、そこの配列は xs と同じ要素。呼んだ後も xs の
中身は変わらない（写しに `<<` しても元は変わらない）。 -/
theorem deep_copy_fresh (ms : Methods) (hf : ms.find? "deep_copy" = some MarshalDeepCopy.«deep_copy») (pa : Nat)
    (xs : List Int) (k : Nat) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map Value.int))
    (hx : ∀ x ∈ xs, MFix x) (hl : xs.length < 2 ^ 30) :
    ∃ b st', table ms (k + 2) "deep_copy" [.ref "Array" pa] c st = (.ok (.ref "Array" b), st') ∧ b ≠ pa ∧
      arrGet st'.heap b = some (xs.map Value.int) ∧ arrGet st'.heap pa = some (xs.map Value.int) := by
  have hpa : pa < st.heap.length := by
    unfold arrGet at ha; split at ha
    · rename_i h; exact (List.getElem?_eq_some_iff.mp h).1
    · cases ha
  refine ⟨_, _, deep_copy_call ms hf pa xs k c st ha hx hl, by omega, ?_, ?_⟩
  · simp [arrGet]
  · unfold arrGet at ha ⊢
    simp only [List.getElem?_append_left hpa]
    exact ha

end SpinelSem.Specs.MarshalDeepCopy
