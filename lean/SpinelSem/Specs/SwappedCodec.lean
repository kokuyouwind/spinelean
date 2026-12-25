import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SwappedCodec
import SpinelSem.ClassFunctionLemmas

/-!
# tests/programs/swapped_codec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SwappedCodec.Code.<メソッド名>`）と、
それが評価器と一致すること（`SwappedCodec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SwappedCodec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SwappedCodec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/swapped_codec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SwappedCodec.program =
      { stdout := "ShiftCodec Module 8 5\nMirrorCodec Module -2 5\ntrue\n3\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値として渡すモジュール

`ShiftCodec` と `MirrorCodec` はモジュールで、読む前の書き換えでクラスになる（`harness/source_rewrite_module_values.rb`、
docs/decisions/2026-12-25-module-values.md）。`round_trip(codec, n, key)` は、受け取ったモジュールの `encode` と `decode` を続けて呼ぶ。
前提 `hw` は、`Class` という名前の Struct を作っていないこと。

- `encode_call`・`decode_call`: 変数に入れたモジュールへの呼び出しは、そのモジュールの関数を呼ぶ
- `round_trip_call`: どちらのモジュールを渡しても、`round_trip` は `n` をそのまま返す
-/

/-- `round_trip` を定義した後のメソッド表。 -/
def methods : Methods := SwappedCodec.«round_trip» :: SwappedCodec.«MirrorCodec».methodsIn [] ++ SwappedCodec.«ShiftCodec».methodsIn []

/-- `round_trip` に渡すモジュール。 -/
inductive Codec
  | shift
  | mirror

/-- モジュールの名前。 -/
def Codec.name : Codec → String
  | .shift => "ShiftCodec"
  | .mirror => "MirrorCodec"

/-- モジュールの値。 -/
def Codec.val (d : Codec) : Value := classVal d.name

/-- `encode` の結果。 -/
def Codec.coded : Codec → Int → Int → Int
  | .shift, n, key => n + key
  | .mirror, n, key => key - n

/-- 変数に入れたモジュールの関数の呼び出しは、そのモジュールの関数の呼び出しになる。 -/
theorem codec_call (d : Codec) {f : String} (hf : f = "encode" ∨ f = "decode") (args : List Value) (k : Nat) (c : Ctx) (st : St)
    (hw : hashObjKeyOk st.heap "Class" = true) :
    dispatch (table methods (k + 1)) d.val f args c st = table methods (k + 1) (d.name ++ "." ++ f) args c st := by
  rcases hf with rfl | rfl <;> cases d <;>
    exact class_function_call (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      (by decide) (by with_unfolding_all rfl) hw (by decide) (by decide) (by decide) (by decide)

/-- 変数に入れたモジュールの `encode`。 -/
theorem encode_call (d : Codec) (n key : Int) (k : Nat) (c : Ctx) (st : St) (hw : hashObjKeyOk st.heap "Class" = true)
    (hm : Fits c.mode (d.coded n key)) :
    dispatch (table methods (k + 1)) d.val "encode" [.int n, .int key] c st = (.ok (.int (d.coded n key)), st) := by
  cases d
  · refine (codec_call _ (by simp) _ k c st hw).trans ?_
    show table methods (k + 1) "ShiftCodec.encode" [.int n, .int key] c st = _
    rw [table_call (m := { SwappedCodec.ShiftCodec.«self.encode» with name := "ShiftCodec.encode" }) (st2 := { st with env := [("n", .int n), ("key", .int key)] })
      (by with_unfolding_all rfl) rfl ?_ rfl]
    show denote _ SwappedCodec.ShiftCodec.«self.encode».body c { st with env := [("n", .int n), ("key", .int key)] } = _
    rw [SwappedCodec.Code.ShiftCodec.«self.encode_eq»]
    simp [SwappedCodec.Code.ShiftCodec.«self.encode», rubym, Env.lookup_cons, Codec.coded, evalBinOp_add hm, liftE_ok]
  · refine (codec_call _ (by simp) _ k c st hw).trans ?_
    show table methods (k + 1) "MirrorCodec.encode" [.int n, .int key] c st = _
    rw [table_call (m := { SwappedCodec.MirrorCodec.«self.encode» with name := "MirrorCodec.encode" }) (st2 := { st with env := [("n", .int n), ("key", .int key)] })
      (by with_unfolding_all rfl) rfl ?_ rfl]
    show denote _ SwappedCodec.MirrorCodec.«self.encode».body c { st with env := [("n", .int n), ("key", .int key)] } = _
    rw [SwappedCodec.Code.MirrorCodec.«self.encode_eq»]
    simp [SwappedCodec.Code.MirrorCodec.«self.encode», rubym, Env.lookup_cons, Codec.coded, evalBinOp_sub hm, liftE_ok]

/-- 変数に入れたモジュールの `decode` は、`encode` の結果を元に戻す。 -/
theorem decode_call (d : Codec) (n key : Int) (k : Nat) (c : Ctx) (st : St) (hw : hashObjKeyOk st.heap "Class" = true) (hn : Fits c.mode n) :
    dispatch (table methods (k + 1)) d.val "decode" [.int (d.coded n key), .int key] c st = (.ok (.int n), st) := by
  cases d
  · have he : n + key - key = n := by omega
    have hm : Fits c.mode (n + key - key) := by rw [he]; exact hn
    refine (codec_call _ (by simp) _ k c st hw).trans ?_
    show table methods (k + 1) "ShiftCodec.decode" [.int (n + key), .int key] c st = _
    rw [table_call (m := { SwappedCodec.ShiftCodec.«self.decode» with name := "ShiftCodec.decode" }) (st2 := { st with env := [("n", .int (n + key)), ("key", .int key)] })
      (by with_unfolding_all rfl) rfl ?_ rfl]
    show denote _ SwappedCodec.ShiftCodec.«self.decode».body c { st with env := [("n", .int (n + key)), ("key", .int key)] } = _
    rw [SwappedCodec.Code.ShiftCodec.«self.decode_eq»]
    simp [SwappedCodec.Code.ShiftCodec.«self.decode», rubym, Env.lookup_cons, evalBinOp_sub hm, liftE_ok, he]
  · have he : key - (key - n) = n := by omega
    have hm : Fits c.mode (key - (key - n)) := by rw [he]; exact hn
    refine (codec_call _ (by simp) _ k c st hw).trans ?_
    show table methods (k + 1) "MirrorCodec.decode" [.int (key - n), .int key] c st = _
    rw [table_call (m := { SwappedCodec.MirrorCodec.«self.decode» with name := "MirrorCodec.decode" }) (st2 := { st with env := [("n", .int (key - n)), ("key", .int key)] })
      (by with_unfolding_all rfl) rfl ?_ rfl]
    show denote _ SwappedCodec.MirrorCodec.«self.decode».body c { st with env := [("n", .int (key - n)), ("key", .int key)] } = _
    rw [SwappedCodec.Code.MirrorCodec.«self.decode_eq»]
    simp [SwappedCodec.Code.MirrorCodec.«self.decode», rubym, Env.lookup_cons, evalBinOp_sub hm, liftE_ok, he]

/-- **round_trip の仕様**: どちらのモジュールを渡しても、`round_trip(codec, n, key)` は `n` を返し、ほかは何も変えない
（Spinel モードでは、`n` と、途中の `encode` の結果が 64 ビットに収まるとき）。 -/
theorem round_trip_call (d : Codec) (n key : Int) (k : Nat) (c : Ctx) (st : St) (hw : hashObjKeyOk st.heap "Class" = true)
    (hn : Fits c.mode n) (hm : Fits c.mode (d.coded n key)) :
    table methods (k + 2) "round_trip" [d.val, .int n, .int key] c st = (.ok (.int n), st) := by
  let S : St := { st with env := [("codec", d.val), ("n", .int n), ("key", .int key)] }
  rw [table_call (m := SwappedCodec.«round_trip») (st2 := S) (by with_unfolding_all rfl) rfl ?_ rfl]
  show denote (table methods (k + 1)) SwappedCodec.«round_trip».body c S = _
  rw [SwappedCodec.Code.«round_trip_eq»]
  have h1 := encode_call d n key k c S hw hm
  have h2 := decode_call d n key k c S hw hn
  simp only [S] at h1 h2
  simp [SwappedCodec.Code.«round_trip», rubym, S, Env.lookup_cons, h1, h2]

end SpinelSem.Specs.SwappedCodec
