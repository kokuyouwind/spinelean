import SpinelSem.ArgvLemmas
import SpinelSem.ErrinfoLemmas
import SpinelSem.ExcLemmas
import SpinelSem.SpecSupport
import SpinelSem.Specs.ArgvCommand
import SpinelSem.FromRuby.ArgvShout

/-!
# tests/programs/argv_shout.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArgvShout.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArgvShout.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArgvShout.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArgvShout

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/argv_shout.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArgvShout.program =
      { stdout := "", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.ArgvCommand (line putsLine_line)

/-- `rescue FrozenError` は FrozenError を捕まえる（ヒープによらない）。 -/
theorem rescueSelect_frozenError (h : Heap) :
    rescueSelect h "FrozenError" [{ classes := ["FrozenError"], var := none }] = some (0, none) := by
  have hc := classAncestorsH_reserved h "FrozenError" "FrozenError" (by decide) (by decide)
  simp only [rescueSelect, RescueArm.catches, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.any_cons, hc, Bool.true_or, ite_true]

/-- 凍結した String を渡した `shout(s)`: `s << "!"` の FrozenError を受け止めて `s + "!"` を返し、状態を変えない。 -/
theorem shout_frozen_call (k a : Nat) (s : String) (b : Bool) (c : Ctx) (st : St)
    (ha : st.heap[a]? = some (.frozen (.strBuf s) b)) :
    table [ArgvShout.«shout»] (k + 1) "shout" [.ref "String" a] c st = (.ok (.str (s ++ "!")), st) := by
  let S : St := { st with env := [("s", .ref "String" a)] }
  have hS : S.heap[a]? = some (.frozen (.strBuf s) b) := ha
  refine table_call_pure (m := ArgvShout.«shout») S rfl rfl ?_ rfl rfl
  rw [ArgvShout.Code.«shout_eq», ArgvShout.Code.«shout»]
  obtain ⟨m, hm⟩ := strRef_push_frozen (call := table [ArgvShout.«shout»] k) (c := c) (t := "!") hS
  show rescueM _ _ _ c S = _
  rw [rescueM_caught (st := S) (s := S) (i := 0) (cls := "FrozenError") (msg := m) (rv := .nil)
    (by simpa [S, rubym, Env.lookup_cons] using hm) (rescueSelect_frozenError _) (by simp)]
  have hg : strGetF S.heap a = some s := by simp [strGetF, strGet, hS]
  simp [-strGetF, S, pickM, rubym, Env.lookup_cons, binop, binopO, strDeref, Value.isStrRef, hg]

/-! ### 任意の引数で起動したとき -/

/-- 引数の列についての前提はない。 -/
def ArgsOk (_m : IntMode) (_args : List String) : Prop :=
  True

/-- 1つの引数について出す文字列: `!` を足したものと、変わっていない元の引数。 -/
def shoutLines (a : String) : String :=
  line (a ++ "!") ++ line a

/-- 引数の列から決まる、プログラム全体の出力: 引数ごとに `shoutLines`。 -/
def argsOutput (_m : IntMode) (args : List String) : RunResult :=
  { stdout := String.join (args.map shoutLines), error := none }

/-- ループの本体 `puts shout(a); puts a`。 -/
abbrev loopBody : Expr := .seq (.puts [.call "shout" [.var "a"]]) (.puts [.var "a"])

/-- 引数ごとに `shout` の結果と元の引数を出すループ。凍結した引数も `ARGV` も変えない。 -/
theorem each_shout (call : Callee) (args : List String) (c : Ctx) (hfuel : args.length < c.fuel)
    (hcall : ∀ a s st, st.heap[a]? = some (frozenStr s) → call "shout" [.ref "String" a] c st = (.ok (.str (s ++ "!")), st)) :
    sendBlock call (.ref "Array" args.length) "each" []
        (blockM ["a"] ["a"] (denote call loopBody)) c
        { env := [], out := [], heap := argvHeapF args } =
      (.ok (.ref "Array" args.length),
        { env := [], out := (args.flatMap fun a => [line (a ++ "!"), line a]).reverse, heap := argvHeapF args }) := by
  let S : Nat → St := fun i =>
    { env := [], out := ((args.take i).flatMap fun a => [line (a ++ "!"), line a]).reverse, heap := argvHeapF args }
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["a"] ["a"]
    (denote call loopBody)).run ws c s
  have hstep : ∀ i (hi : i < (strRefs 0 args.length).length) (s : St), s = S i → ∃ v s',
      blk [(strRefs 0 args.length)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    have hi' : i < args.length := by simpa [strRefs] using hi
    have ha := argvHeapF_str args i hi'
    have hp := fun st (h : st.heap = argvHeapF args) => putsO_frozen (st := st) (a := i) (by rw [h]; exact ha)
    have hsc := fun st (h : st.heap = argvHeapF args) =>
      hcall i args[i] st (by rw [h]; exact ha)
    refine ⟨.nil, S (i + 1), ?_, rfl⟩
    rw [strRefs_getElem, Nat.zero_add]
    simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, denote_unfold, rubym, Env.lookup_cons, puts,
      Value.isObj, hsc, hp, putsLine_line]
    rw [List.take_succ_eq_append_getElem hi', List.flatMap_append, List.reverse_append]
    simp
  obtain ⟨s', h, hs'⟩ := each_arr_inv (mode := c.mode) (blk := blk) (ys := strRefs 0 args.length) (bound := c.fuel) (st := S 0)
    (b := args.length) (fun i s => s = S i) (fun i s hs => by subst hs; exact argvHeapF_arr args) hstep (by simpa [strRefs] using hfuel) rfl
  rw [sendBlock_array]
  have : S (strRefs 0 args.length).length = { env := [], out := (args.flatMap fun a => [line (a ++ "!"), line a]).reverse, heap := argvHeapF args } := by
    simp [S, strRefs, List.take_of_length_le]
  rw [← this, ← hs']
  exact h

/-- **任意の引数での tests/programs/argv_shout.rb 全体の出力**。 -/
theorem program_output_args : ProgramOutputArgs ArgvShout.programWith ArgsOk argsOutput := by
  intro m args _
  refine program_output_of_top (D := 1) (ms := [ArgvShout.«shout»]) (fun k c st => ?_) ⟨args.length + 1, fun k hk => ?_⟩ (by simp [argsOutput])
  · rw [ArgvShout.programWith, denoteTop_defn _ _ _ _ (by decide +kernel)]
    rfl
  rw [RunResult.adjust_of_safe (.inr (by
    simp [ArgvShout.programWith, Program.hasBigLit, TopStmt.hasBigLit, MethodDef.hasBigLit, ArgvShout.«shout», Expr.hasBigLit,
      Expr.hasBigLitList]))]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [ArgvShout.programWith, List.drop_succ_cons, List.drop_zero, denoteTop_expr, denote_argvSetF_seq]
  have hB : denote (table [ArgvShout.«shout»] (n + 1)) (.sendBlock (.const "ARGV") "each" [] ["a"] ["a"] loopBody) { mode := m, fuel := n + 1 }
        { env := [], out := [], heap := argvHeapF args } =
      (.ok (.ref "Array" args.length),
        { env := [], out := (args.flatMap fun a => [line (a ++ "!"), line a]).reverse, heap := argvHeapF args }) := by
    rw [denote_sendBlock, denote_argv (v := .ref "Array" args.length) (argvHeapF_const args), bindO_ok, denoteArgs_nil, bindO_ok]
    exact each_shout _ args _ (by simp only; omega) (fun a s st h => shout_frozen_call n a s true _ st h)
  rw [hB, bindO_ok]
  have hj : ∀ xs : List String, String.join (xs.flatMap fun a => [line (a ++ "!"), line a]) = String.join (xs.map shoutLines) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [shoutLines, ih, String.append_assoc]
  simp [denoteTop, toRunResult, St.stdout, argsOutput, hj]

/-- 引数なしと、差分テストで使う引数は、前提を満たす。 -/
theorem args_ok_examples (m : IntMode) : ∀ args ∈ ([[], ["hi", "hi", "a b"], ["あ", "", "-x"]] : List (List String)), ArgsOk m args :=
  fun _ _ => trivial

end SpinelSem.Specs.ArgvShout
