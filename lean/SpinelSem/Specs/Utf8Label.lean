import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Utf8Label
import SpinelSem.ExcLemmas
import SpinelSem.StringEncodingLemmas

/-!
# tests/programs/utf8_label.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Utf8Label.Code.<メソッド名>`）と、
それが評価器と一致すること（`Utf8Label.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Utf8Label.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Utf8Label

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/utf8_label.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Utf8Label.program =
      { stdout := "hello\n\n日本語\ncafé!\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `label` の本体が調べる `s.encoding`（読み込みで UTF-8 と言い切れた String）は、どんな String にも UTF-8 を返す。 -/
theorem encoding_run (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%string_encoding", .str "UTF-8", .str s] c st = (.ok (encodingVal "UTF-8"), st) :=
  dispatchO_encoding_utf8 c.mode _ s st

/-- 定数 `Encoding::UTF_8`。 -/
theorem utf8_const_run (call : Callee) (c : Ctx) (st : St) :
    dispatch call .nil "%conv" [.str "%encoding", .str "UTF-8"] c st = (.ok (encodingVal "UTF-8"), st) :=
  dispatchO_encoding_const c.mode _ "UTF-8" st

/-- **label の仕様**: どんな String `s` にも `s` そのものを返し、状態を変えない（どちらのモードでも）。`[US-ASCII]` のような
encoding の名前を返す枝には入らない。 -/
theorem label_call (ms : Methods) (hf : ms.find? "label" = some Utf8Label.«label») (s : String) (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "label" [.str s] c st = (.ok (.str s), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [Utf8Label.Code.«label_eq»]
  have hs : isAVH st.heap (.str s) "String" = true := by rw [isAVH_reserved _ _ (by decide)]; rfl
  have he : evalBinOp c.mode .eq (encodingVal "UTF-8") (encodingVal "UTF-8") = .ok (.bool true) := by
    simp [evalBinOp, encodingVal, objEq, Except.map]
  have hl (t : String) (st : St) : strLit t c st = (.ok (.str t), st) := rfl
  simp [Utf8Label.Code.«label», Utf8Label.«label», List.zip, List.zipWith, RubyM.bind_run, var_run, isAM_run, hs,
    Env.lookup, List.lookup, bindO_ok, hl, encoding_run, utf8_const_run, Value.truthy]
  rw [show encodingVal "UTF-8" = .obj "Encoding" [("@name", .str "UTF-8")] from rfl] at he ⊢
  simp [binop_obj, he, liftE, bindO_ok, var_run, Env.lookup]

end SpinelSem.Specs.Utf8Label
