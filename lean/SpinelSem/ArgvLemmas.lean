import SpinelSem.FrozenLemmas
import SpinelSem.HeapLemmas
import SpinelSem.SpecSupport

/-!
# 任意の引数で起動したプログラムの補題（docs/decisions/2026-12-23-argv-theorems.md）

`ARGV` を使うプログラムの AST は、引数の列を受け取る関数 `programWith args` で、最初の文の先頭で定数 `ARGV` に引数の文字列の配列を
代入する。

- `ProgramOutputArgs`: 任意の引数での全体の出力の主張の形
- `denote_argvSet`・`denote_argvSet_seq`: `ARGV` に引数の列を置く式。`denote_argv`: `ARGV` の参照、
  `denote_argv_send`: `ARGV.size` など、引数のない組み込みのメソッドの呼び出し
- `denote_argvSetF_seq`・`argvHeapF_*`: 凍結を調べるプログラムで、引数を凍結した String としてヒープに置く形
  （docs/decisions/2026-12-23-argv-frozen.md）。`strRef_push_frozen`: 凍結した String の `<<` は FrozenError、
  `putsO_frozen`: `puts` は文字列と同じ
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

/-! ## 凍結した引数 -/

/-- 凍結を調べるプログラムで、引数 `s` を凍結した String としてヒープに作る式。 -/
abbrev frozenArg (s : String) : Expr := .send .nil "%conv" [.str "%freeze", .send (.str s) "%str_new" []]

/-- 凍結した String。 -/
abbrev frozenStr (s : String) : HeapObj := .frozen (.strBuf s) true

/-- 番地 `b` から並ぶ `n` 個の String の参照。 -/
def strRefs (b n : Nat) : List Value := (List.range' b n).map (.ref "String" ·)

/-- 凍結した引数の列を置いた後のヒープ。引数の文字列が番地 0 から並び、その次が `ARGV` の配列。 -/
def argvHeapF (args : List String) : Heap :=
  args.map frozenStr ++ [.arr (strRefs 0 args.length), .const "ARGV" (.ref "Array" args.length)]

@[simp] theorem hasBigLitList_frozenArgs (args : List String) : Expr.hasBigLitList (args.map frozenArg) = false := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [Expr.hasBigLitList, Expr.hasBigLit, ih]

theorem denote_frozenArg (s : String) :
    denote call (frozenArg s) c st = (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [frozenStr s] }) := by
  have h : denote call (.send (.str s) "%str_new" []) c st =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf s] }) := by
    rw [denote_send, denote_str, evalStr, liftE_ok, bindO_ok, denoteArgs_nil, bindO_ok]
    exact dispatchO_str_new _ _ s "%str_new" st (.inr rfl)
  rw [frozenArg, denote_send, denote_nil, bindO_ok, denoteArgs_cons, denote_str]
  simp only [evalStr, liftE_ok, bindO_ok, denoteArgs_cons, h, denoteArgs_nil]
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, freezeO, St.setHeap, hashConvNames]

theorem denoteArgs_frozenArgs : ∀ (args : List String) (st : St), denoteArgs call (args.map frozenArg) c st =
    (.ok (strRefs st.heap.length args.length), { st with heap := st.heap ++ args.map frozenStr })
  | [], st => by simp [denoteArgs_nil, strRefs]
  | x :: xs, st => by
    rw [List.map_cons, denoteArgs_cons, denote_frozenArg, bindO_ok, denoteArgs_frozenArgs xs]
    simp [strRefs, List.range'_succ]

theorem constGet_frozenStrs (args : List String) (x : String) : constGet (args.map frozenStr) x = none := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simpa [constGet] using ih

/-- 最初の文 `ARGV = [凍結した引数...]; e` は、ヒープに引数と `ARGV` を置いた状態で `e` を実行する。 -/
theorem denote_argvSetF_seq (args : List String) (e : Expr) (env : Env) (out : List String) :
    denote call (.seq (.constSet "ARGV" (.arr (args.map frozenArg))) e) c { env, out } =
      denote call e c { env, out, heap := argvHeapF args } := by
  rw [denote_seq, denote_constSet, denote_arr, denoteArgs_frozenArgs]
  simp [allocO, constSetO, constGet_append, constGet_frozenStrs, constGet, argvHeapF]

theorem argvHeapF_const (args : List String) : constGet (argvHeapF args) "ARGV" = some (.ref "Array" args.length) := by
  simp [argvHeapF, constGet_append, constGet_frozenStrs, constGet]

theorem argvHeapF_arr (args : List String) : arrGet (argvHeapF args) args.length = some (strRefs 0 args.length) := by
  simp [argvHeapF, arrGet]

theorem argvHeapF_str (args : List String) (i : Nat) (hi : i < args.length) : (argvHeapF args)[i]? = some (frozenStr args[i]) := by
  simp [argvHeapF, List.getElem?_append_left, hi]

theorem strRefs_getElem (b n i : Nat) (hi : i < (strRefs b n).length) : (strRefs b n)[i] = .ref "String" (b + i) := by
  simp [strRefs]

/-- 文字列の `inspect` は、どんな文字列でも決まる。 -/
theorem inspectChars_isSome : ∀ cs : List Char, ∃ t, inspectChars? cs = some t
  | [] => ⟨_, rfl⟩
  | c :: cs => by
    obtain ⟨b, hb⟩ := inspectChars_isSome cs
    have h : (inspectChar? c cs.head?).isSome = true := by
      simp only [inspectChar?, apply_ite Option.isSome, Option.isSome_some, ite_self]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    exact ⟨a ++ b, by simp [inspectChars?, ha, hb]⟩

/-- **凍結した String への `s << t` は FrozenError** で、何も変えない。 -/
theorem strRef_push_frozen {a : Nat} {s t : String} {b : Bool} (h : st.heap[a]? = some (.frozen (.strBuf s) b)) :
    ∃ m, dispatch call (.ref "String" a) "<<" [.str t] c st = (.error (.exc "FrozenError" m), st) := by
  have hg : strGet st.heap a = none := by simp [strGet, h]
  have hf : strGetF st.heap a = some s := by simp [strGetF, strGet, h]
  have ht : strGet (heapThaw st.heap) a = some s := by simp [strGet, heapThaw_getElem?, h, HeapObj.thaw]
  obtain ⟨u, hu⟩ := inspectChars_isSome s.toList
  have hi : inspectTop? (heapThaw st.heap) (.ref "String" a) = some ("\"" ++ u ++ "\"") := by
    simp [inspectTop?, inspectV?, strGetF, ht, strInspect?, hu]
  have he : frozenErr st.heap (.ref "String" a) = .exc "FrozenError" ("can't modify frozen String: " ++ ("\"" ++ u ++ "\"")) := by
    simp [frozenErr, frozenInspect?, hi, Value.className, toString]
  refine ⟨"can't modify frozen String: " ++ ("\"" ++ u ++ "\""), ?_⟩
  rw [← he]
  simp [-strGetF, dispatch, dispatchO, strRefSendO, isBuiltinMethod, builtinMethodNames, hg, hf, strOwnNames, strFrozenO, strOwnO,
    strPiece, strDeref, strSetO, Value.isStrRef]

/-- 凍結した String の `puts` は、文字列と同じ1行を出す。 -/
theorem putsO_frozen {a : Nat} {s : String} {b : Bool} (h : st.heap[a]? = some (.frozen (.strBuf s) b)) :
    putsO [.ref "String" a] st = (.ok .nil, { st with out := ((Value.str s).putsLine ++ "\n") :: st.out }) := by
  have hl : putsLinesTop? st.heap (.ref "String" a) = some [(Value.str s).putsLine] := by
    simp [putsLinesTop?, putsLinesV?, strGetF, strGet, h]
  simp [putsO, Value.isObj, hl]

end SpinelSem
