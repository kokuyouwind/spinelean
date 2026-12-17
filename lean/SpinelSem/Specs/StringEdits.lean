import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringEdits
import SpinelSem.StrEditLemmas

/-!
# tests/programs/string_edits.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringEdits.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringEdits.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringEdits.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringEdits

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_edits.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringEdits.program =
      { stdout := "3\n\"hll wrld\"\n\"Uryyb, Jbeyq\"\n\"Hello, World\"\n\"a_b_c\"\n255\n31\n5\n[\"a\\n\", \"b\\n\"]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 母音の集合（`"aeiou"` を読んだもの）。 -/
abbrev vowelSet : List (Bool × List Char) := [(false, "aeiou".toList)]

/-- **vowels の仕様**: `vowels(s)` は `a`・`e`・`i`・`o`・`u` の数を返し、状態を変えない（どちらのモードでも）。`s` は ASCII でない
文字を含んでもよい（docs/decisions/2026-12-17-utf8-args.md）。 -/
theorem vowels_call_utf8 (ms : Methods) (hf : ms.find? "vowels" = some StringEdits.«vowels») (s : String)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "vowels" [.str s] c st = (.ok (.int (s.toList.filter (selsMem vowelSet)).length), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [StringEdits.Code.«vowels_eq»]
  simp only [StringEdits.Code.«vowels», StringEdits.«vowels», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, strLit_run (show isAscii "aeiou" = true by decide)]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp),
    evalSend_str_count_utf8 _ _ vowelSet (by decide) rfl]
  simp [liftE_ok]

/-- **vowels の仕様**（ASCII の `s`。`vowels_call_utf8` の系）。 -/
theorem vowels_call (ms : Methods) (hf : ms.find? "vowels" = some StringEdits.«vowels») (s : String) (_hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "vowels" [.str s] c st = (.ok (.int (s.toList.filter (selsMem vowelSet)).length), st) :=
  vowels_call_utf8 ms hf s n c st

/-- **consonants の仕様**: `consonants(s)` は母音を除いた文字列を返し、状態を変えない（どちらのモードでも）。`s` は ASCII でない
文字を含んでもよい。 -/
theorem consonants_call_utf8 (ms : Methods) (hf : ms.find? "consonants" = some StringEdits.«consonants») (s : String)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "consonants" [.str s] c st =
      (.ok (.str (String.ofList (s.toList.filter (fun x => !selsMem vowelSet x)))), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [StringEdits.Code.«consonants_eq»]
  simp only [StringEdits.Code.«consonants», StringEdits.«consonants», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, strLit_run (show isAscii "aeiou" = true by decide)]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp),
    evalSend_str_delete_utf8 _ _ vowelSet (by decide) rfl]
  simp [liftE_ok]

/-- **consonants の仕様**（ASCII の `s`。`consonants_call_utf8` の系）。 -/
theorem consonants_call (ms : Methods) (hf : ms.find? "consonants" = some StringEdits.«consonants») (s : String)
    (_hs : isAscii s = true) (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "consonants" [.str s] c st =
      (.ok (.str (String.ofList (s.toList.filter (fun x => !selsMem vowelSet x)))), st) :=
  consonants_call_utf8 ms hf s n c st

/-- **母音の数と、母音を除いた文字列の長さの和は、元の長さ**: `vowels(s) + consonants(s).length == s.length`。 -/
theorem vowels_add_consonants (s : String) :
    (s.toList.filter (selsMem vowelSet)).length +
      (String.ofList (s.toList.filter (fun x => !selsMem vowelSet x))).length = s.length := by
  rw [String.length_ofList, ← String.length_toList]
  exact filter_length_add_not _ _

/-- **rot13 の仕様**: `rot13(s)` は英字を13文字ずらした文字列を返し、状態を変えない（どちらのモードでも）。`s` は ASCII でない
文字を含んでもよい（その文字は変わらない）。 -/
theorem rot13_call_utf8 (ms : Methods) (hf : ms.find? "rot13" = some StringEdits.«rot13») (s : String)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "rot13" [.str s] c st =
      (.ok (.str (String.ofList (charsTr false rot13Src rot13Repl s.toList))), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [StringEdits.Code.«rot13_eq»]
  simp only [StringEdits.Code.«rot13», StringEdits.«rot13», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, strLit_run (show isAscii "A-Za-z" = true by decide),
    strLit_run (show isAscii "N-ZA-Mn-za-m" = true by decide)]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp),
    evalSend_str_tr_utf8 _ _ _ _ _ false (by decide) (by decide) (by decide) parseSel_rot13 trExpand_rot13]
  simp [liftE_ok]

/-- **rot13 の仕様**（ASCII の `s`。`rot13_call_utf8` の系）。 -/
theorem rot13_call (ms : Methods) (hf : ms.find? "rot13" = some StringEdits.«rot13») (s : String) (_hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "rot13" [.str s] c st =
      (.ok (.str (String.ofList (charsTr false rot13Src rot13Repl s.toList))), st) :=
  rot13_call_utf8 ms hf s n c st

/-- **rot13 を2回呼ぶと元の文字列**（どの文字列でも）: `rot13(s)` の結果 `t` について `rot13(t)` は `s` を返す
（どちらのモードでも、状態を変えない。`"こんにちは Hello"` のような ASCII でない文字も変わらずに戻る）。 -/
theorem rot13_rot13_utf8 (ms : Methods) (hf : ms.find? "rot13" = some StringEdits.«rot13») (s : String)
    (n : Nat) (c : Ctx) (st : St) :
    ∃ t, table ms (n + 1) "rot13" [.str s] c st = (.ok (.str t), st) ∧
      table ms (n + 1) "rot13" [.str t] c st = (.ok (.str s), st) := by
  refine ⟨_, rot13_call_utf8 ms hf s n c st, ?_⟩
  rw [rot13_call_utf8 ms hf, String.toList_ofList, charsTr_rot13_rot13_utf8, String.ofList_toList]

/-- **rot13 を2回呼ぶと元の文字列**: ASCII の `s` について、`rot13(s)` の結果 `t` も ASCII で、`rot13(t)` は `s` を返す
（どちらのモードでも、状態を変えない）。 -/
theorem rot13_rot13 (ms : Methods) (hf : ms.find? "rot13" = some StringEdits.«rot13») (s : String) (hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    ∃ t, table ms (n + 1) "rot13" [.str s] c st = (.ok (.str t), st) ∧ isAscii t = true ∧
      table ms (n + 1) "rot13" [.str t] c st = (.ok (.str s), st) := by
  obtain ⟨t, h1, h2⟩ := rot13_rot13_utf8 ms hf s n c st
  refine ⟨t, h1, ?_, h2⟩
  rw [rot13_call ms hf s hs n c st] at h1
  cases h1
  exact isAscii_rot13 hs

/-- **snake の仕様**: `snake(s)` は `-` をみな `_` にした文字列を返し、状態を変えない（どちらのモードでも）。`s` は ASCII でない
文字を含んでもよい。 -/
theorem snake_call_utf8 (ms : Methods) (hf : ms.find? "snake" = some StringEdits.«snake») (s : String)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "snake" [.str s] c st = (.ok (.str (String.ofList (charsGsub ['-'] ['_'] s.toList))), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [StringEdits.Code.«snake_eq»]
  simp only [StringEdits.Code.«snake», StringEdits.«snake», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, strLit_run (show isAscii "-" = true by decide),
    strLit_run (show isAscii "_" = true by decide)]
  rw [dispatch_str_gsub _ _ _ (by decide),
    evalSend_str_gsub_utf8 _ _ _ (by decide)]
  simp [liftE_ok]

/-- **snake の仕様**（ASCII の `s`。`snake_call_utf8` の系）。 -/
theorem snake_call (ms : Methods) (hf : ms.find? "snake" = some StringEdits.«snake») (s : String) (_hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "snake" [.str s] c st = (.ok (.str (String.ofList (charsGsub ['-'] ['_'] s.toList))), st) :=
  snake_call_utf8 ms hf s n c st

end SpinelSem.Specs.StringEdits
