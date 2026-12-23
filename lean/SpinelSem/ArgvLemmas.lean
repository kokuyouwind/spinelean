import SpinelSem.HeapLemmas
import SpinelSem.SpecSupport

/-!
# 任意の引数で起動したプログラムの補題（docs/decisions/2026-12-23-argv-theorems.md）

`ARGV` を使うプログラムの AST は、引数の列を受け取る関数 `programWith args` で、最初の文の先頭で定数 `ARGV` に引数の文字列の配列を
代入する。

- `ProgramOutputArgs`: 任意の引数での全体の出力の主張の形
- `denote_argvSet`・`denote_argvSet_seq`: `ARGV` に引数の列を置く式。`denote_argv`: `ARGV` の参照、
  `denote_argv_send`: `ARGV.size` など、引数のない組み込みのメソッドの呼び出し
- `hasHandlerList_strs`・`hasWhileList_strs`: 引数の列は `rescue`・`while` を含まない（`simp` が使う）
-/

namespace SpinelSem

/-- **任意の引数での全体の出力**: 前提 `ok` を満たすどんな引数の列 `args` で起動しても、プログラム全体の結果は `out m args`。 -/
def ProgramOutputArgs (p : List String → Program) (ok : IntMode → List String → Prop) (out : IntMode → List String → RunResult) : Prop :=
  ∀ m args, ok m args → ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (p args) = out m args

/-- プログラムの先頭で引数の列を置いた後のヒープ。`ARGV` は番地 0 の配列。 -/
def argvHeap (args : List String) : Heap := [.arr (args.map .str), .const "ARGV" (.ref "Array" 0)]

@[simp] theorem hasHandlerList_strs (args : List String) : Expr.hasHandlerList (args.map .str) = false := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [Expr.hasHandlerList, Expr.hasHandler, ih]

@[simp] theorem hasWhileList_strs (args : List String) : Expr.hasWhileList (args.map .str) = false := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [Expr.hasWhileList, Expr.hasWhile, ih]

theorem constGet_append (h g : Heap) (x : String) : constGet (h ++ g) x = (constGet h x).or (constGet g x) := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    cases o <;> simp only [List.cons_append, constGet, ih]
    split <;> rfl

variable {call : Callee} {c : Ctx} {st : St}

theorem denoteArgs_strs : ∀ args : List String, denoteArgs call (args.map Expr.str) c st = (.ok (args.map Value.str), st)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, denoteArgs_cons, denote_str, evalStr, liftE_ok, bindO_ok, denoteArgs_strs xs]

/-- `ARGV` に引数の列を置く式は、ヒープの末尾に、文字列の配列と、それを指す定数 `ARGV` を足す。 -/
theorem denote_argvSet (args : List String) (h : constGet st.heap "ARGV" = none) :
    denote call (.constSet "ARGV" (.arr (args.map .str))) c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (args.map .str), .const "ARGV" (.ref "Array" st.heap.length)] }) := by
  rw [denote_constSet, denote_arr, denoteArgs_strs]
  simp [allocO, constSetO, constGet_append, h, constGet]

/-- 最初の文 `ARGV = [...]; e` は、ヒープに `ARGV` を置いた状態で `e` を実行する。 -/
theorem denote_argvSet_seq (args : List String) (e : Expr) (env : Env) (out : List String) :
    denote call (.seq (.constSet "ARGV" (.arr (args.map .str))) e) c { env, out } =
      denote call e c { env, out, heap := argvHeap args } := by
  rw [denote_seq, denote_argvSet args rfl]
  rfl

/-- `ARGV` の参照。 -/
theorem denote_argv {v : Value} (h : constGet st.heap "ARGV" = some v) : denote call (.const "ARGV") c st = (.ok v, st) := by
  rw [denote_const, constO, h]

instance instEnumBuiltinArrayShift : EnumBuiltin "Array" "shift" false := ⟨by decide, by decide⟩

/-- `ARGV.f`（`size`・`empty?`・`first`・`shift` など、引数のない組み込みのメソッド）は、`ARGV` が指す配列の呼び出し。 -/
theorem denote_argv_send {a : Nat} (f : String) [EnumBuiltin "Array" f false] (h : constGet st.heap "ARGV" = some (.ref "Array" a)) :
    denote call (.send (.const "ARGV") f []) c st = arraySendO c.mode a f [] st := by
  rw [denote_send, denote_argv h, bindO_ok, denoteArgs_nil, bindO_ok]
  exact dispatch_array call a f []

end SpinelSem
