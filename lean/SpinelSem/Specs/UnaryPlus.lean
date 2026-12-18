import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UnaryPlus

/-!
# tests/programs/unary_plus.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UnaryPlus.Code.<メソッド名>`）と、
それが評価器と一致すること（`UnaryPlus.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UnaryPlus.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UnaryPlus

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/unary_plus.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UnaryPlus.program =
      { stdout := "ab\nlit\nn=3\n7\n7\n2.5\n-1.5\n-1\n-6\n5\n42\n0\n<x>\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-! ### 単項の演算子の組み込みのメソッド（docs/decisions/2026-12-07-unary-plus.md） -/

theorem evalSend_int_tilde (mode : IntMode) (n : Int) : evalSend mode (.int n) "~" [] = .ok (.int (-n - 1)) := rfl
theorem evalSend_int_pos (mode : IntMode) (n : Int) : evalSend mode (.int n) "+@" [] = .ok (.int n) := rfl
theorem evalSend_str_pos (mode : IntMode) (s : String) : evalSend mode (.str s) "+@" [] = .ok (.str s) := rfl

/-! ### flip（`~n`） -/

/-- **flip の仕様**: `flip(n)` は `-n - 1` を返し、状態を変えない（どちらのモードでも。int64 の n の反転は int64 に収まる）。 -/
theorem flip_call (ms : Methods) (hf : ms.find? "flip" = some UnaryPlus.«flip») (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "flip" [.int n] c st = (.ok (.int (-n - 1)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } hf rfl ?_ rfl
  rw [UnaryPlus.Code.«flip_eq»]
  simp only [UnaryPlus.Code.«flip», UnaryPlus.«flip», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, bindO_ok]
  rw [dispatch_int (hb := by decide), evalSend_int_tilde]
  rfl

/-- `flip` を2回呼ぶと元に戻る（`~~n = n`）。 -/
theorem flip_flip (ms : Methods) (hf : ms.find? "flip" = some UnaryPlus.«flip») (n : Int) (k : Nat) (c : Ctx) (st : St) :
    (table ms (k + 1) "flip" [.int n] c st).1.bind (fun v => (table ms (k + 1) "flip" [v] c st).1) = .ok (.int n) := by
  rw [flip_call ms hf n k c st]
  show (table ms (k + 1) "flip" [.int (-n - 1)] c st).1 = _
  rw [flip_call ms hf]
  show Except.ok (Value.int (-(-n - 1) - 1)) = _
  congr 2; omega

/-! ### mag（`x < 0 ? -x : +x`） -/

/-- **mag の仕様**: `mag(x)` は x の絶対値を返し、状態を変えない（Spinel モードでは `-x` が int64 に収まる前提 `hfit`。
x が int64 の最小値のときだけ収まらない）。 -/
theorem mag_call (ms : Methods) (hf : ms.find? "mag" = some UnaryPlus.«mag») (x : Int) (k : Nat) (c : Ctx) (st : St)
    (hfit : Fits c.mode (-x)) :
    table ms (k + 1) "mag" [.int x] c st = (.ok (.int (x.natAbs : Int)), st) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  refine table_call_pure { st with env := [("x", .int x)] } hf rfl ?_ rfl
  rw [UnaryPlus.Code.«mag_eq»]
  simp only [UnaryPlus.Code.«mag», UnaryPlus.«mag», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, bindO_ok, lit_run h0, binop_int, evalBinOp_lt, liftE_ok, truthy_bool]
  by_cases hx : x < 0
  · simp only [hx, decide_true, ite_true, RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok,
      neg, negO_int, evalNeg, checkArgs_of_fits hfit, liftE_ok]
    congr 3; omega
  · simp only [hx, decide_false, Bool.false_eq_true, ite_false, RubyM.bind_run, var_run, Env.lookup, List.lookup,
      beq_self_eq_true, bindO_ok]
    rw [dispatch_int (hb := by decide), evalSend_int_pos]
    simp only [liftE_ok]
    congr 3; omega

/-! ### tag（`+"<" + s + ">"`） -/

/-- **tag の仕様**: `tag(s)` は s を `<` と `>` で囲んだ文字列を返す。`+"<"` は書き換えできる String をヒープの末尾に1つ作る
（docs/decisions/2026-12-07-mutable-string.md）。ほかの状態は変えない。 -/
theorem tag_call (ms : Methods) (hf : ms.find? "tag" = some UnaryPlus.«tag») (s : String) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "tag" [.str s] c st =
      (.ok (.str ("<" ++ s ++ ">")), { st with heap := st.heap ++ [.strBuf "<"] }) := by
  rw [table_call (st2 := { env := [("s", .str s)], out := st.out, heap := st.heap ++ [.strBuf "<"], frames := st.frames })
    hf rfl ?_]
  rw [UnaryPlus.Code.«tag_eq»]
  simp only [UnaryPlus.Code.«tag», UnaryPlus.«tag», RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
    bindO_ok, strLit, evalStr]
  simp [dispatch, dispatchO_str_new, allocO, binop, binopO, strDeref, strGet, Value.isStrRef, evalBinOp, strBinOp, liftE,
    isAscii, String.append_assoc]

end SpinelSem.Specs.UnaryPlus
