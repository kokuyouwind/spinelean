import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TextKey
import SpinelSem.SymConstLemmas
import SpinelSem.UnicodeNormLemmas

/-!
# tests/programs/text_key.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TextKey.Code.<メソッド名>`）と、
それが評価器と一致すること（`TextKey.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TextKey.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TextKey

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/text_key.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TextKey.program =
      { stdout := "true\ntrue\ntrue\nfalse\nfile\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `text_key(s)` が返す見出し: NFKD（ASCII だけの文字列はそのまま）。 -/
def key (s : String) : String := if isAscii s then s else strNormalize .nfkd s

/-- **text_key の仕様**: `text_key(s)` は `s` の NFKD を返し、状態を変えない（どちらのモードでも）。 -/
theorem text_key_call (ms : Methods) (hf : ms.find? "text_key" = some TextKey.«text_key») (s : String) (n : Nat) (c : Ctx)
    (st : St) : table ms (n + 1) "text_key" [.str s] c st = (.ok (.str (key s)), st) := by
  refine table_call_pure { st with env := [("s", .str s)] } hf rfl ?_ rfl
  rw [TextKey.Code.«text_key_eq»]
  simp only [TextKey.Code.«text_key», TextKey.«text_key», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, symLit_run]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp), evalSend_unicode_normalize _ _ _ .nfkd rfl]
  simp [liftE_ok, key]

/-- **same_text? の仕様**: 2つの文字列の見出しが同じときだけ true。 -/
theorem same_text_call (ms : Methods) (hf : ms.find? "text_key" = some TextKey.«text_key»)
    (hg : ms.find? "same_text?" = some TextKey.«same_text?») (a b : String) (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 2) "same_text?" [.str a, .str b] c st = (.ok (.bool (key a == key b)), st) := by
  refine table_call_pure { st with env := [("a", .str a), ("b", .str b)] } hg rfl ?_ rfl
  rw [TextKey.Code.«same_text?_eq»]
  simp only [TextKey.Code.«same_text?», TextKey.«same_text?», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, text_key_call ms hf, show ("b" == "a") = false from rfl, binop_str]
  simp only [strDeref_str, evalBinOp]
  exact congrArg (fun x => (Except.ok (Value.bool x), _)) (Bool.eq_iff_iff.mpr (by simp))

/-- 見出しの見出しは、同じ見出し（`ucSplitVowels`・`ucSplitVowelsK` の5文字を含まない文字列。含むと違うことがある。
`UnicodeNormLemmas.lean` の `nfd_twice_ne`）。 -/
theorem key_idem (s : String) (h : NormForm.nfkd.settles s) : key (key s) = key s := by
  unfold key
  by_cases hs : isAscii s = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ite_false]
    split
    · rfl
    · exact strNormalize_idem .nfkd (.inr rfl) s h

/-- **見出しにしても、同じ文字列とみなす**: `same_text?(s, text_key(s))` は true。見出しを保存しておいて、あとで元の文字列と比べてよい。 -/
theorem same_text_key (ms : Methods) (hf : ms.find? "text_key" = some TextKey.«text_key»)
    (hg : ms.find? "same_text?" = some TextKey.«same_text?») (s : String) (h : NormForm.nfkd.settles s) (n : Nat) (c : Ctx)
    (st : St) : table ms (n + 2) "same_text?" [.str s, .str (key s)] c st = (.ok (.bool true), st) := by
  rw [same_text_call ms hf hg, key_idem s h]
  simp

end SpinelSem.Specs.TextKey
