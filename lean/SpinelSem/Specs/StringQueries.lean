import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringQueries
import SpinelSem.StrQueryLemmas
import SpinelSem.StringLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/string_queries.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringQueries.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringQueries.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringQueries.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringQueries

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_queries.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringQueries.program =
      { stdout := "\"hello world\"\nnil\n\"00042\"\n\"12345\"\n\"User_name\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- `strip` の文字の並び。 -/
abbrev stripChars (s : String) : List Char := charsRstrip (charsLstrip s.toList)

/-- **clean の仕様**: ASCII の行 `line` について、`clean(line)` は前後の空白・NUL を取った文字列が `#` で始まれば nil、
そうでなければその文字列を返し、状態を変えない（どちらのモードでも）。 -/
theorem clean_call (ms : Methods) (hf : ms.find? "clean" = some StringQueries.«clean») (s : String) (hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "clean" [.str s] c st =
      (.ok (if ['#'].isPrefixOf (stripChars s) then .nil else .str (String.ofList (stripChars s))), st) := by
  refine table_call_pure' hf rfl ⟨{ st with env := [("t", .str (String.ofList (stripChars s))), ("line", .str s)] }, ?_, rfl, rfl⟩
  rw [StringQueries.Code.«clean_eq»]
  have ha := isAscii_strip hs
  simp only [StringQueries.Code.«clean», StringQueries.«clean», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp), evalSend_str_strip _ hs]
  simp only [liftE_ok, bindO_ok, assign_run, Env.set, List.lookup, List.filter,
    beq_self_eq_true, strLit_run (show isAscii "#" = true by decide), show ("line" != "t") = true by decide]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp),
    evalSend_str_start_with _ _ ha (by decide)]
  simp only [String.toList_ofList, liftE_ok, bindO_ok]
  rw [show "#".toList = ['#'] by decide]
  cases h : ['#'].isPrefixOf (charsRstrip (charsLstrip s.toList)) <;>
    simp [Value.truthy, var_run, Env.lookup, List.lookup, stripChars]

/-- **clean の返す文字列は前後に空白・NUL を持たない**: `clean(line)` が String `t` を返すなら、t の先頭も最後の文字も
空白・NUL でなく、t は `#` で始まらない。 -/
theorem clean_trimmed (ms : Methods) (hf : ms.find? "clean" = some StringQueries.«clean») (s : String) (hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st st' : St) (t : String)
    (h : table ms (n + 1) "clean" [.str s] c st = (.ok (.str t), st')) :
    (∀ x, t.toList.head? = some x → isStripChar x = false) ∧ (∀ x, t.toList.getLast? = some x → isStripChar x = false) ∧
      ¬ ['#'].isPrefixOf t.toList := by
  rw [clean_call ms hf s hs] at h
  split at h
  · cases h
  · rename_i hp
    injection h with h1 _
    injection h1 with h2
    injection h2 with h3
    subst h3
    simp only [String.toList_ofList]
    exact ⟨fun x hx => strip_head hx, fun x hx => strip_last hx, by simpa using hp⟩

/-- **pad_num の仕様**: ASCII の `s` と Integer の幅 `w` について、`pad_num(s, w)` は `s` の前を `0` で埋めて幅 w にした文字列を返し、
状態を変えない（どちらのモードでも）。 -/
theorem pad_num_call (ms : Methods) (hf : ms.find? "pad_num" = some StringQueries.«pad_num») (s : String) (hs : isAscii s = true)
    (w : Int) (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "pad_num" [.str s, .int w] c st = (.ok (.str (String.ofList (charsJust 1 s.toList w ['0']))), st) := by
  refine table_call_pure { st with env := [("s", .str s), ("w", .int w)] } hf rfl ?_ rfl
  rw [StringQueries.Code.«pad_num_eq»]
  simp only [StringQueries.Code.«pad_num», StringQueries.«pad_num», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, show ("w" == "s") = false by decide,
    strLit_run (show isAscii "0" = true by decide)]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp),
    evalSend_str_rjust _ _ _ hs (by decide) (by decide)]
  simp [show "0".toList = ['0'] by decide, liftE_ok]

/-- **pad_num の結果の長さと末尾**: `pad_num(s, w)` の長さは、w が `s` の長さ以下なら `s` の長さ、そうでなければ w で、
結果は `s` で終わり、前に足した部分は `0` だけ。 -/
theorem pad_num_shape (s : String) (w : Int) :
    (charsJust 1 s.toList w ['0']).length = (if w ≤ s.toList.length then s.toList.length else w.toNat) ∧
      s.toList <:+ charsJust 1 s.toList w ['0'] ∧
      ∀ x ∈ (charsJust 1 s.toList w ['0']).take ((charsJust 1 s.toList w ['0']).length - s.toList.length), x = '0' := by
  refine ⟨by simpa using rjust_length s.toList w (p := ['0']) (by simp), rjust_suffix _ _ _, fun x hx => ?_⟩
  simpa using rjust_pad_mem _ _ _ hx

/-- **label の仕様**: 名前が ASCII の Symbol `sym` について、`label(sym)` は名前の先頭を大文字、残りを小文字にした文字列を返し、
状態を変えない（どちらのモードでも）。 -/
theorem label_call (ms : Methods) (hf : ms.find? "label" = some StringQueries.«label») (s : String) (hs : isAscii s = true)
    (n : Nat) (c : Ctx) (st : St) :
    table ms (n + 1) "label" [.sym s] c st = (.ok (.str (String.ofList (charsCapitalize s.toList))), st) := by
  refine table_call_pure { st with env := [("sym", .sym s)] } hf rfl ?_ rfl
  rw [StringQueries.Code.«label_eq»]
  simp only [StringQueries.Code.«label», StringQueries.«label», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  have hd : dispatch (table ms n) (.sym s) "name" [] c { st with env := [("sym", .sym s)] } =
      liftE { st with env := [("sym", .sym s)] } (evalSend c.mode (.sym s) "name" []) := by
    simp [dispatch, dispatchO, primSendO]
  rw [hd, evalSend_sym_name]
  simp only [liftE_ok, bindO_ok]
  rw [dispatch_str _ _ _ _ (by simp) (by simp) (by decide) (by simp) (by simp), evalSend_str_capitalize _ hs]
  simp [liftE_ok]

end SpinelSem.Specs.StringQueries
