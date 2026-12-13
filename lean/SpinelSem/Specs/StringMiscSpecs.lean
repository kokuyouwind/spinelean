import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringMiscSpecs
import SpinelSem.StrMiscLemmas

/-!
# tests/programs/string_misc_specs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringMiscSpecs.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringMiscSpecs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringMiscSpecs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringMiscSpecs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_misc_specs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringMiscSpecs.program =
      { stdout := "\"\\\"hello world\\\"\"\n\"\\\"a\\\\tb\\\\\\\"c\\\"\"\n\"\\\"1 \\\\\\#{x}\\\"\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **literal の仕様**: ASCII の `s` について、`literal(s)` は `s.dump`（`strDump s`）を返し、状態を変えない（どちらのモードでも）。 -/
theorem literal_call (ms : Methods) (hf : ms.find? "literal" = some StringMiscSpecs.«literal») (s : String)
    (hs : isAscii s = true) (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "literal" [.str s] c st = (.ok (.str (strDump s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [StringMiscSpecs.Code.«literal_eq»]
  simp only [StringMiscSpecs.Code.«literal», StringMiscSpecs.«literal», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp), evalSend_str_dump _ _ hs]
  simp [liftE_ok]

/-- **literal の結果はいつも ASCII**、英数字と空白だけの `s` なら引用符で囲んだだけ。 -/
theorem literal_ascii (ms : Methods) (hf : ms.find? "literal" = some StringMiscSpecs.«literal») (s : String)
    (hs : isAscii s = true) (n : Nat) (c : Ctx) (st : St) :
    ∃ t, table ms (n + 1) "literal" [.str s] c st = (.ok (.str t), st) ∧ isAscii t = true ∧
      (s.toList.all plainChar = true → t = "\"" ++ s ++ "\"") :=
  ⟨_, literal_call ms hf s hs n c st, isAscii_strDump s hs, strDump_plain s⟩

end SpinelSem.Specs.StringMiscSpecs
