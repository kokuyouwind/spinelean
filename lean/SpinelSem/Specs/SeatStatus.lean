import SpinelSem.SpecSupport
import SpinelSem.ExcLemmas
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.SeatStatus

/-!
# tests/programs/seat_status.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SeatStatus.Code.<メソッド名>`）と、
それが評価器と一致すること（`SeatStatus.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SeatStatus.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SeatStatus

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/seat_status.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SeatStatus.program =
      { stdout := "3\n409\nFullError\n\"full\"\n409\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 中身のないクラスを間にはさんだ例外

`FullError < SeatError < BookingError` で、メソッド `code` を持つのは `BookingError` だけ。`SeatError` と `FullError` は中身がない。
席が足りないときに投げた `FullError` は `rescue BookingError` で受け取られ、`e.code` は `BookingError` の `code` に届いて 409 を返す。

- `reserve_ok`・`reserve_full`: 足りれば残りの席、足りなければ `FullError`（メッセージは "full"）
- `status_spec`: `status(seats, wanted)` は、足りれば `seats - wanted`、足りなければ 409

前提: Spinel モードでは引き算が int64 に収まる（`Fits`）。ヒープは、クラスの定義がすんだ直後の `classes`。
-/

/-- 例外クラスの印と、例外の土台のメソッド（後に定義したものが先頭）。 -/
abbrev base : Methods :=
  [SeatStatus.«__sr_error_of_code», SeatStatus.«__sr_error_body», SeatStatus.«__sr_error_with»] ++ SeatStatus.«Exception__sr_error».toMethods ++
    ["FullError", "SeatError", "BookingError"].map fun c => { name := excMarker c, params := [], body := .nil }

/-- クラス up に書いてあるメソッドを、クラス name のメソッドにしたもの（name が up 自身か、その下のクラス）。 -/
abbrev membersOf (name : String) (up : ClassDef) : Methods := up.members.reverse.map (ClassMember.toMethod name)

/-- 値を持つ側の3つのクラスのメソッド。`code` は `BookingError__sr_error` にだけ書いてある。 -/
abbrev booking : Methods := membersOf "BookingError__sr_error" SeatStatus.«BookingError__sr_error» ++ membersOf "BookingError__sr_error" SeatStatus.«Exception__sr_error»
abbrev seat : Methods :=
  membersOf "SeatError__sr_error" SeatStatus.«SeatError__sr_error» ++ membersOf "SeatError__sr_error" SeatStatus.«BookingError__sr_error» ++
    membersOf "SeatError__sr_error" SeatStatus.«Exception__sr_error»
abbrev fullSeat : Methods :=
  membersOf "FullError__sr_error" SeatStatus.«FullError__sr_error» ++ membersOf "FullError__sr_error" SeatStatus.«SeatError__sr_error» ++
    membersOf "FullError__sr_error" SeatStatus.«BookingError__sr_error» ++ membersOf "FullError__sr_error" SeatStatus.«Exception__sr_error»

/-- 上の3つは、意味論がクラスの定義を実行したときに足すメソッドそのもの。 -/
theorem booking_eq : SeatStatus.«BookingError__sr_error».methodsIn base = booking := by kernel_rfl
theorem seat_eq : SeatStatus.«SeatError__sr_error».methodsIn (booking ++ base) = seat := by kernel_rfl
theorem fullSeat_eq : SeatStatus.«FullError__sr_error».methodsIn (seat ++ (booking ++ base)) = fullSeat := by kernel_rfl

/-- 定義が全部すんだ後のメソッド表。 -/
def methods : Methods := [SeatStatus.«status», SeatStatus.«reserve»] ++ fullSeat ++ (seat ++ (booking ++ base))

/-- クラスの定義がすんだ後のヒープ（クラスの継承の印）。 -/
def classes : Heap :=
  [.cls "BookingError" "StandardError", .cls "SeatError" "BookingError", .cls "FullError" "SeatError",
    .cls "BookingError__sr_error" "Exception__sr_error", .cls "SeatError__sr_error" "BookingError__sr_error",
    .cls "FullError__sr_error" "SeatError__sr_error"]

/-- 投げる例外が持つ値（`FullError__sr_error` のオブジェクト）。 -/
def state : Value := .obj "FullError__sr_error" [("@__sr_error_text", .str "full")]

/-- 投げる例外。3つ目の成分（Ruby の `cause` の場所）に、持つ値が入る。 -/
def full : Value := .exc "FullError" "full" (excMark state true .nil)

/-- **足りるとき、`reserve(seats, wanted)` は残りの席 `seats - wanted`**。 -/
theorem reserve_ok {s w : Int} (h : w ≤ s) (k : Nat) (c : Ctx) (st : St) (hf : Fits c.mode (s - w)) :
    table methods (k + 1) "reserve" [.int s, .int w] c st = (.ok (.int (s - w)), st) := by
  refine table_call_pure { st with env := [("seats", .int s), ("wanted", .int w)] } (m := SeatStatus.«reserve») rfl rfl ?_ rfl rfl
  rw [SeatStatus.Code.«reserve_eq»]
  change SeatStatus.Code.«reserve» _ c { st with env := [("seats", .int s), ("wanted", .int w)] } = _
  simp [SeatStatus.Code.«reserve», rubym, evalBinOp_gt, evalBinOp_sub hf, Int.not_lt.mpr h]

section
variable (k : Nat) (c : Ctx) (env : Env) (out : List String) (fr : List Env)

/-- 投げる前に作る値と例外。 -/
theorem new_full (st : St) : newObj (table methods (k + 2)) "FullError__sr_error" [.str "full"] c st = (.ok state, st) := by
  rfl

theorem to_error :
    dispatch (table methods (k + 4)) state "__sr_error" [] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok full, { env := env, out := out, heap := classes, frames := fr }) := by
  rfl

/-- 投げた例外の `code` は、2つ上の `BookingError__sr_error` に書いた本体を動かす。 -/
theorem code_state :
    table methods (k + 4) "FullError__sr_error#code" [state] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.int 409), { env := env, out := out, heap := classes, frames := fr }) := by
  refine table_call_pure { env := [(selfKey, state)], out := out, heap := classes, frames := fr }
    (m := ClassMember.toMethod "FullError__sr_error" (.defn SeatStatus.BookingError__sr_error.«code»)) rfl rfl ?_ rfl rfl
  simp [ClassMember.toMethod, SeatStatus.BookingError__sr_error.«code», rubym, denote]

/-- 捕まえた例外の `e.code` は 409。 -/
theorem code_of :
    (do dispatch (table methods (k + 4)) (← table methods (k + 4) "__sr_error_of_code" [full]) "code" [] : RubyM Value) c
        { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.int 409), { env := env, out := out, heap := classes, frames := fr }) := by
  change table methods (k + 4) "FullError__sr_error#code" [state] c _ = _
  exact code_state k c env out fr

/-- **足りないとき、`reserve(seats, wanted)` は `FullError` を投げる**。 -/
theorem reserve_full {s w : Int} (h : s < w) :
    table methods (k + 5) "reserve" [.int s, .int w] c { env := env, out := out, heap := classes, frames := fr } =
      (.error (.exc "FullError" "full" (excMark state true .nil)), { env := env, out := out, heap := classes, frames := fr }) := by
  refine (table_call_error (st2 := { env := [("seats", .int s), ("wanted", .int w)], out := out, heap := classes, frames := fr })
    (m := SeatStatus.«reserve») rfl rfl ?_).trans rfl
  rw [SeatStatus.Code.«reserve_eq»]
  change SeatStatus.Code.«reserve» _ c { env := [("seats", .int s), ("wanted", .int w)], out := out, heap := classes, frames := fr } = _
  simp [SeatStatus.Code.«reserve», rubym, evalBinOp_gt, h, new_full, to_error]
  rfl

/-- **`status(seats, wanted)` は、足りれば残りの席、足りなければ 409**。 -/
theorem status_spec (s w : Int) (hf : Fits c.mode (s - w)) :
    table methods (k + 6) "status" [.int s, .int w] c { env := env, out := out, heap := classes, frames := fr } =
      (.ok (.int (if w ≤ s then s - w else 409)), { env := env, out := out, heap := classes, frames := fr }) := by
  by_cases h : w ≤ s
  · rw [ite_eq_left h]
    refine table_call_pure { env := [("seats", .int s), ("wanted", .int w)], out := out, heap := classes, frames := fr }
      (m := SeatStatus.«status») rfl rfl ?_ rfl rfl
    rw [SeatStatus.Code.«status_eq»]
    refine rescueM_ok ?_
    exact reserve_ok h (k + 4) c _ hf
  · rw [ite_eq_right h]
    refine table_call_pure { env := [("e", full), ("seats", .int s), ("wanted", .int w)], out := out, heap := classes, frames := fr }
      (m := SeatStatus.«status») rfl rfl ?_ rfl rfl
    rw [SeatStatus.Code.«status_eq»]
    refine (rescueM_caught_var (cls := "FullError") (msg := "full") (x := "e") (i := 0) (rv := excMark state true .nil)
      (s := { env := [("seats", .int s), ("wanted", .int w)], out := out, heap := classes, frames := fr }) ?_ rfl (by simp)).trans ?_
    · exact reserve_full k c _ out fr (by omega)
    · change (do dispatch (table methods (k + 5)) (← table methods (k + 5) "__sr_error_of_code" [← var "e"]) "code" [] : RubyM Value) c _ = _
      exact code_of (k + 1) c [("e", full), ("seats", .int s), ("wanted", .int w)] out fr

end

end SpinelSem.Specs.SeatStatus
