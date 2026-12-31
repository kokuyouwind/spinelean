import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TaggedExits
import SpinelSem.FloatRangeMoreLemmas

/-!
# tests/programs/tagged_exits.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TaggedExits.Code.<メソッド名>`）と、
それが評価器と一致すること（`TaggedExits.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TaggedExits.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TaggedExits

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tagged_exits.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TaggedExits.program =
      { stdout := ":done\n[1, 2]\n4\ntrue\nfalse\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
- `allowed_iff`: 任意の整数で、`allowed(limit, n)` は `n ≤ limit` と同じ
- `throw_int`・`throw_skips`: 整数の札の `throw` は、内側から探して最初に見つかる同じ数の `catch` へ飛ぶ。違う数の `catch` は通り過ぎる
- `throw_uncaught`: 同じ数の `catch` がどこにもなければ、札と値を持つ UncaughtThrowError になる
- `catch_receives`・`catch_passes`: `catch` は、自分の深さあての印なら投げた値を返し、ほかは投げ直す
-/

/-- **`allowed(limit, n)` は `n ≤ limit`**（始まりのない Range の `cover?`）。 -/
theorem allowed_iff (ms : Methods) (hs : ms.find? "allowed" = some TaggedExits.«allowed») (limit n : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "allowed" [.int limit, .int n] c st = (.ok (.bool (decide (n ≤ limit))), st) := by
  have hb : denote (table ms k) TaggedExits.«allowed».body c { st with env := TaggedExits.«allowed».params.zip [.int limit, .int n] } =
      (.ok (.bool (decide (n ≤ limit))), { st with env := [("limit", .int limit), ("n", .int n)] }) := by
    rw [TaggedExits.Code.«allowed_eq»]
    show ((Except.ok (.bool (true && ordLe (some (compare n limit)))) : Except Error Value), _) = _
    rw [ordLe_some_compare, Bool.true_and]
    rfl
  rw [table_call hs rfl hb]

/-- **整数の札の `throw` は、いちばん内側にある同じ数の `catch` へ飛ぶ**（`ts` は外側の札。何があってもよい）。
2^62 からの整数は、同じ数でも別のオブジェクトになりうるので、札は CRuby の Fixnum に限る。 -/
theorem throw_int (m : IntMode) (ts : List Value) (t : Int) (ht : -4611686018427387904 ≤ t ∧ t < 4611686018427387904) (v : Value) (st : St) :
    throwO m (ts ++ [.int t]) (.int t) v st =
      (.error (.exc "%throw" "" (.obj "%at" [("@at", .int (ts.length + 1 : Nat)), ("@value", v)])), st) := by
  simp [throwO, throwO.find, frozenStrTie, sameObj?, ht]

/-- **違う数の `catch` は通り過ぎる**。 -/
theorem throw_skips (m : IntMode) (ts : List Value) (t u : Int) (h : t ≠ u) (v : Value) (st : St) :
    throwO m (ts ++ [.int u]) (.int t) v st = throwO m ts (.int t) v st := by
  simp [throwO, throwO.find, frozenStrTie, sameObj?, h]

/-- **同じ数の `catch` がなければ UncaughtThrowError**。例外は札と値を持つ。 -/
theorem throw_uncaught (us : List Int) (t : Int) (h : t ∉ us) (v : Value) (st : St) :
    throwO .cruby (us.map .int) (.int t) v st =
      (.error (.exc "UncaughtThrowError" s!"uncaught throw {t}" (thrownTag (.int t) v)), st) := by
  have hf : ∀ ws : List Int, t ∉ ws → throwO.find .cruby (.int t) st (ws.map .int) = .ok none := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro hw
      simp only [List.mem_cons, not_or] at hw
      simp [throwO.find, frozenStrTie, sameObj?, hw.1, ih hw.2]
  rw [throwO, ← List.map_reverse, hf us.reverse (by simpa using h)]
  rfl

/-- **`catch` は、自分の深さあての印なら投げた値を返す**。 -/
theorem catch_receives (m : IntMode) (w v : Value) (n : Nat) :
    evalSend m (.exc "%throw" "" (.obj "%at" [("@at", .int n), ("@value", v)])) "%catch" [w, .int n] = .ok v := by
  show (if Value.int n = Value.int n then _ else _) = _
  simp

/-- **ほかの深さあての印は、そのまま投げ直す**。 -/
theorem catch_passes (m : IntMode) (w v : Value) (n k : Nat) (h : k ≠ n) :
    evalSend m (.exc "%throw" "" (.obj "%at" [("@at", .int n), ("@value", v)])) "%catch" [w, .int k] =
      .error (.exc "%throw" "" (.obj "%at" [("@at", .int n), ("@value", v)])) := by
  show (if Value.int k = Value.int n then _ else _) = _
  have h' : (k : Int) ≠ n := by omega
  simp [h']

end SpinelSem.Specs.TaggedExits
