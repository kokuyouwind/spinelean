import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RateCard
import SpinelSem.KernelRfl

/-!
# tests/programs/rate_card.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RateCard.Code.<メソッド名>`）と、
それが評価器と一致すること（`RateCard.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RateCard.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RateCard

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rate_card.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RateCard.program =
      { stdout := "[250, 2]\n[100, 3]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 名前で引いた定数

`rate` は、受け取った名前の定数を `Rates.const_get` で引く。意味論に `const_get` はないので、読む前の書き換え
（docs/decisions/2026-12-27-constant-lookups.md）が、名前で選ぶ関数 `__sr_lookup_1` の呼び出しに直した。その形について、どんな Integer の
`count` でも次が成り立つことを示す。

- `gift_by_string`・`gift_by_symbol`: `GIFT` を文字列で渡しても Symbol で渡しても、同じ 250 が返る
- `base_by_string`: `BASE` なら 100 が返る

前提: このファイルのトップレベルを `quote` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 12 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  RateCard.«quote» :: RateCard.«rate» :: (RateCard.«Rates».methodsIn [RateCard.«__sr_lookup_1»] ++ [RateCard.«__sr_lookup_1»])

/-- `quote` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (RateCard.program.take 6) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `quote` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (RateCard.program.take 6 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  cases m <;> rfl

/-- `quote(name, c)` の結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (name : Value) (c : Int) : Outcome Value :=
  table methods (d + 12) "quote" [name, .int c] { mode := m, fuel := n + 12 } (ready m out)

/-- 結果の配列の中身。 -/
def items : Outcome Value → Option (List Value)
  | (.ok (.ref "Array" i), st) => arrGet st.heap i
  | _ => none

/-- **`quote("GIFT", c)` は `[250, c]` を返す。** -/
theorem gift_by_string (m : IntMode) (d n : Nat) (out : List String) (c : Int) :
    items (run m d n out (.str "GIFT") c) = some [.int 250, .int c] := by
  have h : (fun d n out c => items (run .cruby d n out (.str "GIFT") c)) =
      fun _ _ _ c => some [.int 250, .int c] := by kernel_rfl
  have h' : (fun d n out c => items (run .spinel d n out (.str "GIFT") c)) =
      fun _ _ _ c => some [.int 250, .int c] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) c
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) c

/-- **`quote(:GIFT, c)` も `[250, c]` を返す。** -/
theorem gift_by_symbol (m : IntMode) (d n : Nat) (out : List String) (c : Int) :
    items (run m d n out (.sym "GIFT") c) = some [.int 250, .int c] := by
  have h : (fun d n out c => items (run .cruby d n out (.sym "GIFT") c)) =
      fun _ _ _ c => some [.int 250, .int c] := by kernel_rfl
  have h' : (fun d n out c => items (run .spinel d n out (.sym "GIFT") c)) =
      fun _ _ _ c => some [.int 250, .int c] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) c
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) c

/-- **`quote("BASE", c)` は `[100, c]` を返す。** -/
theorem base_by_string (m : IntMode) (d n : Nat) (out : List String) (c : Int) :
    items (run m d n out (.str "BASE") c) = some [.int 100, .int c] := by
  have h : (fun d n out c => items (run .cruby d n out (.str "BASE") c)) =
      fun _ _ _ c => some [.int 100, .int c] := by kernel_rfl
  have h' : (fun d n out c => items (run .spinel d n out (.str "BASE") c)) =
      fun _ _ _ c => some [.int 100, .int c] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) c
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) c

end SpinelSem.Specs.RateCard
