import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntArrays
import SpinelSem.Specs.IntGcdOpen
import SpinelSem.EnumPeekLemmas

/-!
# tests/programs/int_arrays.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntArrays.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntArrays.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntArrays.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntArrays

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_arrays.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntArrays.program =
      { stdout := "[4, 3, 2, 1]\n[15, 15]\n[0]\n[10]\n30\nStandardError: out of domain\nArgumentError: invalid radix 1\nArgumentError: negative radix\n30\n[3, 1]\n[-4, 1]\n[-4, -1]\n[2, 2.0]\n[-3, 0.5]\n[9, 0.09999999999999995]\n17\nZeroDivisionError: divided by 0\nZeroDivisionError: divided by 0\nTypeError: String can't be coerced into Integer\n[2, 1]\n[2.5, 1.0]\nTypeError: can't convert nil into Float\n6\n6\n7\n12\n12\n0\n[6, 36]\nTypeError: not an integer\nTypeError: not an integer\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! ### 組み込みの `gcd`（docs/decisions/2026-12-13-int-arrays.md）

組み込みの `Integer#gcd` は、本体を意味論の式で書いて組み込みのメソッドの表（`builtinEnumTable`）に置いた。本体は Spinel の
builtins/integer.rb の `gcd` と同じ式なので、`class Integer` で定義し直したときの仕様 `Specs.IntGcdOpen.gcd_body` がそのまま使える。

- `int_gcd_send`: プログラムが `Integer#gcd` を定義していなければ、`x.gcd(y)` は組み込みの本体を動かして `Int.gcd x y` を返す
- 定義していれば（int_gcd_open.rb）プログラムのほうが呼ばれ、同じく `Int.gcd x y` を返す（`Specs.IntGcdOpen.gcd_send`）。
  どちらでも結果は変わらない -/

/-- 組み込みの `Integer#gcd` は、int_gcd_open.rb の `class Integer` の `gcd` をメソッド表に入れたものと同じ。 -/
theorem intGcdM_eq : enumMethod "Integer" "gcd" [intArgO] [] intGcdE = Specs.IntGcdOpen.gcdM := rfl

theorem builtinEnumTarget_intGcd :
    builtinEnumTarget? (methodKey "Integer" "gcd") = some (Specs.IntGcdOpen.gcdM, false) := by
  with_unfolding_all rfl

/-- 組み込みのメソッドの表のメソッドの呼び出しを本体の実行に書き換える（`table_call_pure` の、プログラムのメソッド表に
その名前がないときの形）。本体が出力とヒープを変えずに値 `v` を返すなら、呼び出しは状態を変えずに `v` を返す。 -/
theorem table_builtin_call_pure {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} (st2 : St) {v : Value} (hnd : NoDef ms f) (hf : builtinEnumTarget? f = some (m, false))
    (hpc : f ≠ procCallName) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2))
    (hout : st2.out = st.out) (hheap : st2.heap = st.heap := by rfl)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, st) := by
  obtain ⟨h1, h2, h3⟩ := hnd
  rw [table_succ]
  simp [invokeO, h1, h2, h3, hpc, hf, invokeBuiltinO, invokeDefO, hl, hb, hp]
  cases st; cases st2; simp_all

/-- **組み込みの `x.gcd(y)` の仕様**: プログラムが `Integer#gcd` を定義していなければ、`x.gcd(y)` は `Int.gcd x y` を返し、
状態を変えない（|x|, |y| がモードの範囲に収まり、|y| が while の上限 `c.fuel` より小さい。`Specs.IntGcdOpen.gcd_send` と同じ前提）。 -/
theorem int_gcd_send (ms : Methods) (hnd : NoDef ms (methodKey "Integer" "gcd")) (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hfuel : y.natAbs < c.fuel) :
    dispatch (table ms (k + 1)) (.int x) "gcd" [.int y] c st = (.ok (.int (Int.gcd x y : Int)), st) := by
  rw [dispatch_int_open (f := "gcd") (hb := by decide)]
  obtain ⟨_, hb⟩ := Specs.IntGcdOpen.gcd_body ms k x y c st hx hy hfuel
  exact table_builtin_call_pure _ hnd builtinEnumTarget_intGcd (by decide) rfl hb rfl

/-! ### `divmod` の商 -/

/-- Integer の w なら、`divmod` の商は `div`（床除算）と同じ。 -/
theorem evalSend_divmod_q_int (mode : IntMode) (n b : Int) :
    evalSend mode (.int n) "%divmod_q" [.int b] = intBinOp mode .div n b := rfl

/-- Float の w なら、`divmod` の商は CRuby の `flodivmod` の商（`floDivmodQ`）を Integer にしたもの。 -/
theorem evalSend_divmod_q_float (mode : IntMode) (n : Int) (y q : Float.Model)
    (h : floDivmodQ (decide (mode = .cruby)) (intToFloat n) y = some q) :
    evalSend mode (.int n) "%divmod_q" [.float y] = floatToInt mode .trunc q := by
  show intDivmodQE mode n (.float y) = _
  simp [intDivmodQE, h]

end SpinelSem.Specs.IntArrays
