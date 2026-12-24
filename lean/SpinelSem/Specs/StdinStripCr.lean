import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StdinStripCr
import SpinelSem.UnshiftInsertLemmas

/-!
# tests/programs/stdin_strip_cr.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StdinStripCr.Code.<メソッド名>`）と、
それが評価器と一致すること（`StdinStripCr.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StdinStripCr.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StdinStripCr

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/stdin_strip_cr.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StdinStripCr.program =
      { stdout := "", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 行 `c :: cs` から1文字読んだ後に残る行。`cs` が空なら、その行は残らない。 -/
def putBack (cs : List Char) (ls : List String) : List String :=
  if cs = [] then ls else String.ofList cs :: ls

/-- `s[i, len]` は、`i` と `len` が `long` に収まるか文字列の長さ以下なら、文字で切る。 -/
theorem slice_run (call : Callee) (s : String) (i l : Int) (c : Ctx) (st : St) (hi : cntLong s.toList.length i = true)
    (hl : cntLong s.toList.length l = true) :
    dispatch call (.str s) "[]" [.int i, .int l] c st =
      (.ok (match charsSlice2 s.toList i l with | some r => .str (String.ofList r) | none => .nil), st) := by
  rw [dispatch_str call s "[]" [.int i, .int l]]
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, liftE, hi, hl]
  cases charsSlice2 s.toList i l <;> rfl

/-- 先頭の1文字の後ろ。長さは、文字列全体の長さでも足りる。 -/
theorem slice_tail (c : Char) (cs : List Char) : charsSlice2 (c :: cs) 1 (cs.length + 1 : Nat) = some cs := by
  have h : (1 : Int) ≤ cs.length + 1 ∧ (0 : Int) ≤ cs.length + 1 := by omega
  simp [charsSlice2, h, List.take_of_length_le]

/-- 先頭の1文字。 -/
theorem slice_head (c : Char) (cs : List Char) : charsSlice2 (c :: cs) 0 1 = some [c] := by
  have h : (0 : Int) ≤ cs.length + 1 := by omega
  simp [charsSlice2, h]

/-- 小さい整数のリテラル。 -/
theorem lit_run {call : Callee} (c : Ctx) (st : St) {n : Int} (h : n = 0 ∨ n = 1) : denote call (.int n) c st = (.ok (.int n), st) := by
  rw [denote_int]
  rcases h with rfl | rfl <;> cases c.mode <;> rfl

/-- まだ読んでいない行が `ls` のヒープ。行の配列は番地 0。 -/
def stdinHeap (ls : List String) : Heap := [.arr (ls.map .str), .const "STDIN" (.ref "Array" 0)]

/-- `__sr_get_char` は、残りの標準入力の先頭の1文字を取り出して返す。残っていなければ nil。 -/
theorem get_char_nil (k : Nat) (c : Ctx) (st : St) :
    table [StdinStripCr.«__sr_get_char»] (k + 1) "__sr_get_char" [] c { st with heap := stdinHeap [] } = (.ok .nil, { st with heap := stdinHeap [] }) :=
  table_call (m := StdinStripCr.«__sr_get_char») (st2 := { st with heap := stdinHeap [], env := [("s", .nil)] }) (v := .nil) rfl rfl rfl

theorem get_char_cons (k : Nat) (c : Ctx) (st : St) (ch : Char) (cs : List Char) (ls : List String) :
    table [StdinStripCr.«__sr_get_char»] (k + 1) "__sr_get_char" [] c { st with heap := stdinHeap (String.ofList (ch :: cs) :: ls) } =
      (.ok (.str (String.ofList [ch])), { st with heap := stdinHeap (putBack cs ls) }) := by
  let call := table [StdinStripCr.«__sr_get_char»] k
  let s1 (v : String) (ls : List String) : St := { st with heap := stdinHeap ls, env := [("s", .str v)] }
  refine table_call (m := StdinStripCr.«__sr_get_char») (st2 := s1 (String.ofList [ch]) (putBack cs ls)) (v := .str (String.ofList [ch])) rfl rfl ?_
  show denote call _ c _ = _
  have hs : denote call (.assign "s" (.send (.const "STDIN") "shift" [])) c { st with heap := stdinHeap (String.ofList (ch :: cs) :: ls), env := [] } =
      (.ok (.str (String.ofList (ch :: cs))), s1 (String.ofList (ch :: cs)) ls) := rfl
  have hsz : denote call (.send (.var "s") "size" []) c (s1 (String.ofList (ch :: cs)) ls) = (.ok (.int (cs.length + 1 : Nat)), s1 (String.ofList (ch :: cs)) ls) := by
    show (Except.ok (Value.int ((String.ofList (ch :: cs)).length : Nat)), _) = _
    rw [String.length_ofList]; rfl
  -- 2文字以上あるか
  have hc : denote call (.andOp (.notOp (.isA (.var "s") "NilClass")) (.binop .gt (.send (.var "s") "size" []) (.int 1))) c (s1 (String.ofList (ch :: cs)) ls) =
      (.ok (.bool (decide (cs ≠ []))), s1 (String.ofList (ch :: cs)) ls) := by
    have h1 : denote call (.notOp (.isA (.var "s") "NilClass")) c (s1 (String.ofList (ch :: cs)) ls) = (.ok (.bool true), s1 (String.ofList (ch :: cs)) ls) := rfl
    rw [denote_andOp, h1, bindO_ok, show (if (Value.bool true).truthy then _ else _) = _ from ite_eq_left rfl, denote_binop, hsz, bindO_ok]
    rw [lit_run _ _ (by decide), bindO_ok]
    cases cs with
    | nil => rfl
    | cons d cs => simp [binopO, evalBinOp, intBinOp, liftE] <;> omega
  simp only [StdinStripCr.«__sr_get_char»]
  rw [denote_seq]
  refine (congrArg (bindO · _) hs).trans ?_
  rw [bindO_ok, denote_seq, denote_ite, hc, bindO_ok]
  by_cases h : cs = []
  · subst h; rfl
  · have hu : denote call (.send (.const "STDIN") "unshift" [.send (.var "s") "[]" [.int 1, .send (.var "s") "size" []]]) c
        (s1 (String.ofList (ch :: cs)) ls) = (.ok (.ref "Array" 0), s1 (String.ofList (ch :: cs)) (String.ofList cs :: ls)) := by
      have ha : denote call (.send (.var "s") "[]" [.int 1, .send (.var "s") "size" []]) c (s1 (String.ofList (ch :: cs)) ls) =
          (.ok (.str (String.ofList cs)), s1 (String.ofList (ch :: cs)) ls) := by
        rw [denote_send, show denote call (.var "s") c (s1 (String.ofList (ch :: cs)) ls) = (.ok (.str (String.ofList (ch :: cs))), _) from rfl, bindO_ok,
          denoteArgs_cons, lit_run _ _ (by decide), bindO_ok,
          denoteArgs_cons, hsz, bindO_ok, denoteArgs_nil, bindO_ok, bindO_ok, bindO_ok]
        refine (slice_run call _ _ _ c _ rfl (by
          simp only [cntLong, String.toList_ofList, List.length_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          omega)).trans ?_
        rw [String.toList_ofList, slice_tail]
      rw [denote_send, denote_const_of (v := .ref "Array" 0) rfl, bindO_ok, denoteArgs_cons, ha, bindO_ok, denoteArgs_nil, bindO_ok, bindO_ok]
      rfl
    have ht : denote call (.assign "s" (.send (.var "s") "[]" [.int 0, .int 1])) c (s1 (String.ofList (ch :: cs)) (String.ofList cs :: ls)) =
        (.ok (.str (String.ofList [ch])), s1 (String.ofList [ch]) (String.ofList cs :: ls)) := by
      rw [denote_assign, denote_send, show denote call (.var "s") c (s1 (String.ofList (ch :: cs)) (String.ofList cs :: ls)) = (.ok (.str (String.ofList (ch :: cs))), _) from rfl,
        bindO_ok, denoteArgs_cons, lit_run _ _ (by decide), bindO_ok, denoteArgs_cons, lit_run _ _ (by decide), bindO_ok, denoteArgs_nil, bindO_ok, bindO_ok, bindO_ok]
      refine (congrArg (bindO · _) (slice_run call _ _ _ c _ rfl rfl)).trans ?_
      rw [String.toList_ofList, slice_head]
      simp [bindO, s1, Env.set]
    rw [show (if (Value.bool (decide (cs ≠ []))).truthy then _ else _) = _ from ite_eq_left (by simp [h, Value.truthy]), denote_seq, hu, bindO_ok, ht, bindO_ok]
    simp only [putBack, h, ite_false]; rfl

/-! ### 任意の入力で起動したとき -/

/-- 前提はない。`$stdin.getc` は、引数があっても標準入力を読む。 -/
def InputOk (_m : IntMode) (_i : ProgramInput) : Prop := True

/-- 標準入力から決まる、プログラム全体の出力: 標準入力から `"\r"` を除いたもの。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := String.ofList (i.stdin.toList.filter (· ≠ '\r')), error := none }

/-- 行 `ls` が残っていて、これまでの出力が `out` の状態。`v` は変数 `c`（まだなければ none）。 -/
def state (v : Option Value) (out ls : List String) : St :=
  { env := (v.map (("c", ·))).toList, out, heap := stdinHeap ls }

/-- **任意の入力での tests/programs/stdin_strip_cr.rb 全体の出力**。 -/
theorem program_output_input : ProgramOutputInput StdinStripCr.programWith InputOk inputOutput := by
  intro m i _
  refine program_output_of_top (D := 1) (ms := [StdinStripCr.«__sr_get_char»]) (fun k c st => ?_)
    ⟨i.stdin.toList.length + 2, fun k hk => ?_⟩ (by simp [inputOutput])
  · rw [StdinStripCr.programWith, denoteTop_defn _ _ _ _ (by decide +kernel)]; rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [RunResult.adjust_of_safe (.inl (by
    simp [StdinStripCr.programWith, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, StdinStripCr.«__sr_get_char»,
      Expr.hasHandler, Expr.hasHandlerList]))]
  let call := table [StdinStripCr.«__sr_get_char»] (k + 1)
  let c : Ctx := { mode := m, fuel := k + 1 }
  let cond : Expr := .assign "c" (.call "__sr_get_char" [])
  let body : Expr := .ite (.binop .eq (.var "c") (.str "\x0d")) .nil (.printOut [.var "c"])
  -- 条件: 次の文字を `c` に入れる
  have hnil : ∀ v out, denote call cond c (state v out []) = (.ok .nil, state (some .nil) out []) := by
    intro v out
    rw [denote_assign, denote_call, denoteArgs_nil, bindO_ok, show call "__sr_get_char" [] c (state v out []) = _ from
      get_char_nil k c (state v out [])]
    cases v <;> simp [state, bindO, Env.set]
  have hcons : ∀ v out ch cs ls, denote call cond c (state v out (String.ofList (ch :: cs) :: ls)) =
      (.ok (.str (String.ofList [ch])), state (some (.str (String.ofList [ch]))) out (putBack cs ls)) := by
    intro v out ch cs ls
    rw [denote_assign, denote_call, denoteArgs_nil, bindO_ok, show call "__sr_get_char" [] c (state v out (String.ofList (ch :: cs) :: ls)) = _ from
      get_char_cons k c (state v out ls) ch cs ls]
    cases v <;> simp [state, bindO, Env.set]
  -- 本体: `"\r"` でなければ出す
  have hbody : ∀ ch out ls, ∃ v, denote call body c (state (some (.str (String.ofList [ch]))) out ls) =
      (.ok v, state (some (.str (String.ofList [ch]))) (if ch = '\r' then out else String.ofList [ch] :: out) ls) := by
    intro ch out ls
    refine ⟨.nil, ?_⟩
    have hc : denote call (.binop .eq (.var "c") (.str "\x0d")) c (state (some (.str (String.ofList [ch]))) out ls) =
        (.ok (.bool (String.ofList [ch] == "\x0d")), state (some (.str (String.ofList [ch]))) out ls) := rfl
    have he : (String.ofList [ch] == "\x0d") = decide (ch = '\r') := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, show "\x0d" = String.ofList ['\r'] from rfl, String.ofList_inj]; simp
    rw [denote_ite, hc, bindO_ok, he]
    by_cases h : ch = '\r'
    · simp [h, Value.truthy, denote_nil]
    · simp only [h, decide_false, Value.truthy, Bool.false_eq_true, ite_false]; rfl
  -- ループ: 残りの文字の並び `rest` についての帰納法
  have hloop : ∀ rest ls v out n, (∀ l ∈ ls, l.toList ≠ []) → ls.flatMap String.toList = rest → rest.length < n →
      whileLoop (denote call cond) (denote call body) c n (state v out ls) =
        (.ok .nil, state (some .nil) (((rest.filter (· ≠ '\r')).map (String.ofList [·])).reverse ++ out) []) := by
    intro rest
    induction rest with
    | nil =>
      intro ls v out n hls hr hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
      have : ls = [] := by
        cases ls with
        | nil => rfl
        | cons l ls => simp at hr; exact absurd (by simp [hr.1]) (hls l (by simp))
      subst this
      rw [whileLoop_succ, hnil, bindO_ok]
      simp [Value.truthy]
    | cons ch rest ih =>
      intro ls v out n hls hr hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨l, ls, rfl⟩ : ∃ l ls', ls = l :: ls' := by cases ls <;> simp_all
      obtain ⟨cs, hl⟩ : ∃ cs, l.toList = ch :: cs := by
        cases h : l.toList with
        | nil => exact absurd h (hls l (by simp))
        | cons d cs => simp [h] at hr; exact ⟨cs, by rw [hr.1]⟩
      obtain rfl : l = String.ofList (ch :: cs) := by rw [← String.toList_inj, hl, String.toList_ofList]
      have hls' : ∀ l ∈ ls, l.toList ≠ [] := fun l h => hls l (by simp [h])
      obtain ⟨w, hw⟩ := hbody ch out (putBack cs ls)
      rw [whileLoop_succ, hcons v out ch cs ls, bindO_ok]
      simp only [Value.truthy, ite_true, hw, handleO]
      rw [ih _ _ _ n (by unfold putBack; split <;> simp_all) (by
        simp at hr; rw [← hr]; unfold putBack; split <;> simp_all) (by simp at hn; omega)]
      by_cases h : ch = '\r' <;> simp [h]
  rw [show (StdinStripCr.programWith i).drop 1 = [.expr (.seq (.constSet "STDIN" (.arr ((inputLines i.stdin).map .str)))
      (.whileLoop cond body))] from rfl,
    denoteTop_expr, denote_strsSet_seq "STDIN" _ _ rfl]
  simp only [List.nil_append, List.length_nil]
  have hflat : (inputLines i.stdin).flatMap String.toList = i.stdin.toList := by
    rw [← String.toList_join, inputLines_flatten]
  rw [show denote (table [StdinStripCr.«__sr_get_char»] (k + 1)) (.whileLoop cond body) { mode := m, fuel := k + 1 }
      { env := [], out := [], heap := [.arr ((inputLines i.stdin).map .str), .const "STDIN" (.ref "Array" 0)] } = _ from
    hloop _ (inputLines i.stdin) none [] (k + 1) (inputLines_ne _) hflat (by omega)]
  have hj : ∀ cs : List Char, String.join (cs.map fun x => String.singleton x) = String.ofList cs := by
    intro cs
    rw [← String.toList_inj, String.toList_join]
    simp [List.flatMap_map]
  simp [denoteTop, toRunResult, St.stdout, inputOutput, state, hj]

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { stdin := "a\x0d\nb\x0d\n\x0d\n" }, { stdin := "あ\x0d\n\x0db" }, { stdin := "no newline" }] : List ProgramInput), InputOk m i := by
  simp [InputOk]

end SpinelSem.Specs.StdinStripCr
