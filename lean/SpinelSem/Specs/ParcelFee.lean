import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ParcelFee
import SpinelSem.KernelRfl

/-!
# tests/programs/parcel_fee.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ParcelFee.Code.<メソッド名>`）と、
それが評価器と一致すること（`ParcelFee.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ParcelFee.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ParcelFee

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/parcel_fee.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ParcelFee.program =
      { stdout := "[500, 20, 3]\n[500, 20, 9]\n[500]\nunknown keyword: :rate\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 呼び先が動かすまで決まらないキーワード引数

`quote`・`express` は、受け取った送り方 `way` の `parts` にキーワードを渡す。`ByWeight#parts` と `Flat#parts` は、受け取るキーワードが違う。
読む前の書き換え（docs/decisions/2026-12-24-keyword-box.md）が、キーワードを1つの目印のオブジェクトにまとめて渡し、受け取った側で引数に分ける形に
直した。その形について、どんな Integer でも次が成り立つことを示す。

- `quote_weight`・`express_weight`: `rate:` を省けば既定値の 3、`rate: r, base: b` と逆の順に渡しても、`base` に b、`rate` に r が入る
- `quote_flat`: 同じ呼び出しが `Flat` に届けば、`base` だけを受け取る
- `express_flat`: `Flat` は `rate:` を知らないので、CRuby と同じ文面の ArgumentError になる
- `express_agrees`: `rate` に 3 を渡した `express` と、省いた `quote` は、同じ内訳を返す

前提: このファイルのトップレベルを `try` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ParcelFee.«try», ParcelFee.«express», ParcelFee.«quote»] ++ ParcelFee.«Flat».methodsIn [] ++ ParcelFee.«ByWeight».methodsIn [] ++
    [ParcelFee.«__sr_missing», ParcelFee.«__sr_arity», ParcelFee.«__sr_positional», ParcelFee.«__sr_keywords»] ++
    ParcelFee.«Keywords__sr_box».methodsIn []

/-- `try` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (ParcelFee.program.take 10) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `try` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (ParcelFee.program.take 10 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (ParcelFee.program.take 10 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (ParcelFee.program.take 10 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- `ByWeight.new`・`Flat.new`。 -/
abbrev way (name : String) : Value := .obj name []

/-- メソッド f を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Outcome Value :=
  table methods (d + 9) f args { mode := m, fuel := n + 9 } (ready m out)

/-- 結果: 返した配列の中身か、例外のクラスとメッセージ。 -/
def answer : Outcome Value → Option (Except (String × String) (List Value))
  | (.ok (.ref "Array" i), st) => (arrGet st.heap i).map .ok
  | (.error (.exc c msg _), _) => some (.error (c, msg))
  | _ => none

/-- **`quote(ByWeight.new, grams, base)` は、省いた `rate:` を 3 にして `[base, grams, 3]` を返す。** -/
theorem quote_weight (m : IntMode) (d n : Nat) (out : List String) (g b : Int) :
    answer (run m d n out "quote" [way "ByWeight", .int g, .int b]) = some (.ok [.int b, .int g, .int 3]) := by
  have h : (fun d n out g b => answer (run .cruby d n out "quote" [way "ByWeight", .int g, .int b])) =
      fun _ _ _ g b => some (.ok [.int b, .int g, .int 3]) := by kernel_rfl
  have h' : (fun d n out g b => answer (run .spinel d n out "quote" [way "ByWeight", .int g, .int b])) =
      fun _ _ _ g b => some (.ok [.int b, .int g, .int 3]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) g) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) g) b

/-- **`quote(Flat.new, grams, base)` は `[base]` を返す。** -/
theorem quote_flat (m : IntMode) (d n : Nat) (out : List String) (g b : Int) :
    answer (run m d n out "quote" [way "Flat", .int g, .int b]) = some (.ok [.int b]) := by
  have h : (fun d n out g b => answer (run .cruby d n out "quote" [way "Flat", .int g, .int b])) =
      fun _ _ _ _ b => some (.ok [.int b]) := by kernel_rfl
  have h' : (fun d n out g b => answer (run .spinel d n out "quote" [way "Flat", .int g, .int b])) =
      fun _ _ _ _ b => some (.ok [.int b]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) g) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) g) b

/-- **`express(ByWeight.new, grams, base, rate)` は、キーワードを書いた順によらず `[base, grams, rate]` を返す。** -/
theorem express_weight (m : IntMode) (d n : Nat) (out : List String) (g b r : Int) :
    answer (run m d n out "express" [way "ByWeight", .int g, .int b, .int r]) = some (.ok [.int b, .int g, .int r]) := by
  have h : (fun d n out g b r => answer (run .cruby d n out "express" [way "ByWeight", .int g, .int b, .int r])) =
      fun _ _ _ g b r => some (.ok [.int b, .int g, .int r]) := by kernel_rfl
  have h' : (fun d n out g b r => answer (run .spinel d n out "express" [way "ByWeight", .int g, .int b, .int r])) =
      fun _ _ _ g b r => some (.ok [.int b, .int g, .int r]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) g) b) r
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) g) b) r

/-- **`express(Flat.new, …)` は、`Flat#parts` にないキーワード `rate:` の ArgumentError になる。** -/
theorem express_flat (m : IntMode) (d n : Nat) (out : List String) (g b r : Int) :
    answer (run m d n out "express" [way "Flat", .int g, .int b, .int r]) = some (.error ("ArgumentError", "unknown keyword: :rate")) := by
  have h : (fun d n out g b r => answer (run .cruby d n out "express" [way "Flat", .int g, .int b, .int r])) =
      fun _ _ _ _ _ _ => some (.error ("ArgumentError", "unknown keyword: :rate")) := by kernel_rfl
  have h' : (fun d n out g b r => answer (run .spinel d n out "express" [way "Flat", .int g, .int b, .int r])) =
      fun _ _ _ _ _ _ => some (.error ("ArgumentError", "unknown keyword: :rate")) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) g) b) r
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) g) b) r

/-- **`rate` に既定値の 3 を渡した `express` と、`rate:` を省いた `quote` は、同じ内訳を返す。** -/
theorem express_agrees (m : IntMode) (d n : Nat) (out : List String) (g b : Int) :
    answer (run m d n out "express" [way "ByWeight", .int g, .int b, .int 3]) = answer (run m d n out "quote" [way "ByWeight", .int g, .int b]) := by
  rw [express_weight, quote_weight]

end SpinelSem.Specs.ParcelFee
