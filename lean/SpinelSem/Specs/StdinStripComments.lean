import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.StrQueryLemmas
import SpinelSem.FromRuby.StdinStripComments

/-!
# tests/programs/stdin_strip_comments.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StdinStripComments.Code.<メソッド名>`）と、
それが評価器と一致すること（`StdinStripComments.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StdinStripComments.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StdinStripComments

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/stdin_strip_comments.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StdinStripComments.program =
      { stdout := "", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `__sr_gets` は次の行を取り出して返す。行が残っていなければ nil。標準入力の行の配列は番地 2。 -/
theorem gets_call (k : Nat) (c : Ctx) (st : St) (ls : List String) (h1 : constGet st.heap "STDIN" = some (.ref "Array" 2))
    (h2 : arrGet st.heap 2 = some (ls.map .str)) :
    table [StdinStripComments.«__sr_gets»] (k + 1) "__sr_gets" [] c st = match ls with
      | [] => (.ok .nil, st)
      | l :: ls => (.ok (.str l), st.setHeap 2 (.arr (ls.map .str))) := by
  have hb := (denote_const_arr (call := table [StdinStripComments.«__sr_gets»] k) (c := c) (st := { st with env := [] }) (a := 2) "shift" h1).trans
    (arr_shift_run (st := { st with env := [] }) h2)
  cases ls with
  | nil => exact table_call (m := StdinStripComments.«__sr_gets») (st2 := { st with env := [] }) (v := .nil) rfl rfl hb
  | cons l ls =>
    exact table_call (f := "__sr_gets") (vs := []) (m := StdinStripComments.«__sr_gets») (st2 := { st with env := [] }.setHeap 2 (.arr (ls.map .str))) (v := .str l) rfl rfl hb

/-! ### 任意の入力で起動したとき -/

/-- 前提: 引数なしで起動する（`gets` は、引数があれば標準入力でなく、その名前のファイルを読む）。標準入力は何でもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  i.args = []

/-- `puts` が文字列 `s` を出す1行。`s` が改行で終わっていれば、改行を足さない。 -/
def line (s : String) : String :=
  if s.toList.getLast? = some '\n' then s else s ++ "\n"

/-- `#` で始まる行か。 -/
def isComment (s : String) : Bool := s.toList.head? == some '#'

/-- 標準入力から決まる、プログラム全体の出力: `#` で始まらない行を、元の順に並べたもの。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := String.join (((inputLines i.stdin).filter (!isComment ·)).map line), error := none }

theorem putsLine_line (s : String) : (Value.str s).putsLine ++ "\n" = line s := by
  simp only [Value.putsLine, line]
  split
  · next h =>
    obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 h
    rw [← String.toList_inj]
    simp [ht]
  · rfl

/-- 行 `ls` が残っていて、これまでの出力が `out` の状態。`v` は変数 `line`（まだなければ none）。 -/
def state (v : Option Value) (out ls : List String) : St :=
  { env := (v.map (("line", ·))).toList, out,
    heap := [.arr [], .const "ARGV" (.ref "Array" 0), .arr (ls.map .str), .const "STDIN" (.ref "Array" 2)] }

/-- **任意の入力での tests/programs/stdin_strip_comments.rb 全体の出力**。 -/
theorem program_output_input : ProgramOutputInput StdinStripComments.programWith InputOk inputOutput := by
  intro m i hi
  refine program_output_of_top (D := 1) (ms := [StdinStripComments.«__sr_gets»]) (fun k c st => ?_)
    ⟨(inputLines i.stdin).length + 2, fun k hk => ?_⟩ (by simp [inputOutput])
  · rw [StdinStripComments.programWith, denoteTop_defn _ _ _ _ (by decide +kernel)]; rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [RunResult.adjust_of_safe (.inl (by
    simp [StdinStripComments.programWith, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, StdinStripComments.«__sr_gets»,
      Expr.hasHandler, Expr.hasHandlerList]))]
  let call := table [StdinStripComments.«__sr_gets»] (k + 1)
  let c : Ctx := { mode := m, fuel := k + 1 }
  let cond : Expr := .assign "line" (.ite (.send (.const "ARGV") "empty?" []) (.call "__sr_gets" [])
    (.send .nil "%oom:reading the files named in ARGV" []))
  let body : Expr := .ite (.send (.var "line") "start_with?" [.str "#"]) .nil (.puts [.var "line"])
  -- 条件: 次の行を `line` に入れる
  have hcond : ∀ v out ls, denote call cond c (state v out ls) = match ls with
      | [] => (.ok .nil, state (some .nil) out [])
      | l :: ls => (.ok (.str l), state (some (.str l)) out ls) := by
    intro v out ls
    rw [denote_assign, denote_ite, denote_argv_send (a := 0) "empty?" rfl, arr_empty_run (ys := []) rfl rfl, bindO_ok]
    rw [show (if (Value.bool ([] : List Value).isEmpty).truthy then _ else _) = _ from ite_eq_left rfl]
    rw [denote_call, denoteArgs_nil, bindO_ok, show call "__sr_gets" [] c (state v out ls) = _ from gets_call k c (state v out ls) ls rfl rfl]
    cases ls <;> cases v <;> simp [state, bindO, Env.set, St.setHeap]
  -- 本体: `#` で始まらなければ出す
  have hbody : ∀ l out ls, ∃ v, denote call body c (state (some (.str l)) out ls) =
      (.ok v, state (some (.str l)) (if isComment l then out else line l :: out) ls) := by
    intro l out ls
    have hs : denote call (.send (.var "line") "start_with?" [.str "#"]) c (state (some (.str l)) out ls) =
        (.ok (.bool (isComment l)), state (some (.str l)) out ls) := by
      have : (['#'].isPrefixOf l.toList) = isComment l := by
        cases h : l.toList <;> simp [isComment, h, List.isPrefixOf, Bool.beq_comm]
      simp [denote_send, denoteArgs_cons, denoteArgs_nil, denote_var, denote_str, evalStr, liftE_ok, state, Env.lookup_cons, rubym,
        evalSend_str_start_with_utf8, this]
    refine ⟨.nil, ?_⟩
    rw [denote_ite, hs, bindO_ok]
    cases h : isComment l
    · simp [Value.truthy, denote_puts, denoteArgs_cons, denoteArgs_nil, denote_var, state, Env.lookup_cons, puts, Value.isObj, putsLine_line]
    · simp [Value.truthy, denote_nil]
  -- ループ
  have hloop : ∀ ls v out n, ls.length < n → whileLoop (denote call cond) (denote call body) c n (state v out ls) =
      (.ok .nil, state (some .nil) (((ls.filter (!isComment ·)).map line).reverse ++ out) []) := by
    intro ls
    induction ls with
    | nil =>
      intro v out n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [whileLoop_succ, hcond, bindO_ok]
      simp [Value.truthy]
    | cons l ls ih =>
      intro v out n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨w, hw⟩ := hbody l out ls
      rw [whileLoop_succ, hcond, bindO_ok]
      simp only [Value.truthy, ite_true, hw, handleO]
      rw [ih _ _ n (by simp at hn; omega)]
      cases h : isComment l <;> simp [h]
  have hw : Program.hasWhile (StdinStripComments.programWith i) = true := by
    simp [StdinStripComments.programWith, Program.hasWhile, TopStmt.hasWhile, StdinStripComments.«__sr_gets», Expr.hasWhile]
  have hargs : i.args = [] := hi
  rw [show (StdinStripComments.programWith i).drop 1 = [.expr (.seq (.constSet "ARGV" (.arr (i.args.map .str)))
      (.seq (.constSet "STDIN" (.arr ((inputLines i.stdin).map .str))) (.whileLoop cond body)))] from rfl,
    denoteTop_expr, denote_strsSet_seq "ARGV" _ _ rfl, denote_strsSet_seq "STDIN" _ _ rfl, hargs]
  simp only [List.nil_append, List.cons_append, List.map_nil, List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd]
  rw [show denote (table [StdinStripComments.«__sr_gets»] (k + 1)) (.whileLoop cond body) { mode := m, fuel := k + 1 }
      { env := [], out := [], heap := [.arr [], .const "ARGV" (.ref "Array" 0), .arr ((inputLines i.stdin).map .str),
        .const "STDIN" (.ref "Array" 2)] } = _ from hloop (inputLines i.stdin) none [] (k + 1) (by omega)]
  simp [denoteTop, toRunResult, St.stdout, inputOutput, state]

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { stdin := "a\n# b\n\n  # c\n#\nあ\n" }, { stdin := "#!/bin/sh\necho 1 # one" }, { stdin := "#" }] : List ProgramInput), InputOk m i := by
  simp [InputOk]

end SpinelSem.Specs.StdinStripComments
