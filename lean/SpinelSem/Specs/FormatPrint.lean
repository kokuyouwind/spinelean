import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FormatPrint
import SpinelSem.FormatLemmas

/-!
# tests/programs/format_print.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FormatPrint.Code.<メソッド名>`）と、
それが評価器と一致すること（`FormatPrint.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FormatPrint.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FormatPrint

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/format_print.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FormatPrint.program =
      { stdout := "apple   |   3|    1.50\nmelon   |  12|   10.12\nkiwi    |  -2|    0.01\n00ff\n1000\n22/7 = 3.143\n+0042 -0042  7\n 12.3%\n[   ab][ab   ][ab]\n1010 100 BEEF beef\n0 2 2 4\n2.68 1.00 0.12\n3 -3\n true 1.5\n100%\na12.5\nno newline then puts\nx\ny\n007|seven\n0,1,2\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `hex(n)`（`"%04x" % n`）の値: 16 進の数字を、4 桁に満たなければ左を 0 で埋めたもの。 -/
def hexSpec (n : Nat) : String := padField false true (some 4) "" (natDigits 16 n)

/-- 書式 `"%04x"` の読み方（0 で埋める・幅 4・16 進）。 -/
theorem parse_04x : parseFmt "%04x" = .ok [.spec { zero := true, width := some 4, conv := 'x' }] := by rfl

/-- **`hex(n)` の仕様**: 0 以上のどんな整数 `n` でも（どちらのモードでも）、`hexSpec n` を返し、状態を変えない。 -/
theorem hex_call (ms : Methods) (hms : ms.find? "hex" = some FormatPrint.«hex») (n k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "hex" [.int n] c st = (.ok (.str (hexSpec n)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := FormatPrint.«hex») hms rfl ?_ rfl
  rw [FormatPrint.Code.«hex_eq»]
  have hf : formatE "%04x" [.int n] = .ok (.str (hexSpec n)) :=
    formatE_one parse_04x (fmtOne_int (by decide) (by decide) (by
      rw [fmtInt_nonneg _ (by omega)]; rfl))
  simp [FormatPrint.Code.«hex», FormatPrint.«hex», RubyM.bind_run, strLit_run (show isAscii "%04x" = true by decide),
    var_run, Env.lookup_cons, binop_str, strDeref_str, strDeref_int, evalBinOp, strBinOp, hf, liftE_ok]

/-- `hex(n)` の長さは 4 と 16 進の桁数の大きい方（n < 16^4 なら、ちょうど 4 文字）。 -/
theorem hexSpec_length (n : Nat) : (hexSpec n).length = max 4 (natDigits 16 n).length := by
  simp [hexSpec, padField_length]

end SpinelSem.Specs.FormatPrint
