import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArySet
import SpinelSem.ArrFindLemmas
import SpinelSem.ArrayDeleteIfLemmas
import SpinelSem.ElemsEachPushLemmas
import SpinelSem.IntMoreLemmas

/-!
# tests/programs/ary_set.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArySet.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArySet.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArySet.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArySet

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ary_set.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArySet.program =
      { stdout := "[3, 1, 4, 5]\n4\ntrue\nfalse\n[3, 1, 4, 5, 9, 2, 6]\n[5, 3]\n[1, 4]\n[3, 1, 4, 5, 9]\n[3, 4, 5, 9]\n[\"b\", \"a\", :a, nil, true, false]\ntrue\nfalse\n[\"b\", \"a\", :a, nil, true, false, \"c\", 1]\n[:a, false]\n[\"b\", \"a\", nil, true]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
集合は `@data` に要素の配列を持つ値のオブジェクト `setObj b`（`b` は配列の番地）。要素は `eql?` で比べる。
要素は Integer・String・Symbol・nil・true・false（`Key`。混ぜてよい）で、`eql?` が値の等しさになる（`eql_dispatch`）。

- `include_call`: `include?(x)` は `x ∈ xs` を返し、状態を変えない
- `add_call`・`delete_call`: `add(x)` は `x` がなければ末尾に足し（`addL`）、`delete(x)` は `x` を取り除く（`delete_if` の後始末が
  取り除いた要素の配列をヒープの末尾に作るので、ヒープはほかの番地を変えずに伸びることがある）
- `merge_call`・`new_call`・`to_a_call`: 配列の要素を順に `add` する、空の集合を作る、中身の写しを返す
- `union_spec`・`intersection_spec`・`difference_spec`: 和・積・差は新しい集合を返し、その配列は重複がなく、
  要素の条件（`x ∈ xs ∨ x ∈ ys` など）を満たす。もとの集合は変えない
-/

instance : EnumBuiltin "Array" "to_a" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "dup" false := ⟨by decide, by decide⟩

theorem arr_to_a_run (call : Callee) {a : Nat} {ys : List Value} (h : arrGet st.heap a = some ys) :
    dispatch call (.ref "Array" a) "to_a" [] c st = (.ok (.ref "Array" a), st) := by
  rw [dispatch_array]; simp only [arraySendO, h]; rfl

theorem arr_dup_run (call : Callee) {a : Nat} {ys : List Value} (h : arrGet st.heap a = some ys) :
    dispatch call (.ref "Array" a) "dup" [] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ys] }) := by
  rw [dispatch_array]; simp only [arraySendO, h]; rfl

/-- 集合の要素にできる値: Integer・String・Symbol・nil・true・false。どれも `eql?` が値の等しさになる
（String は意味論の値と同じく ASCII の中身に限る。Float は NaN が自分と `eql?` でないので入れない。配列・Hash・オブジェクトは `eql?` が中身やメソッドで決まるので入れない）。 -/
inductive Key where
  | int (n : Int)
  | str (s : String) (h : isAscii s = true)
  | sym (s : String)
  | nil
  | bool (b : Bool)
  deriving DecidableEq

def Key.val : Key → Value
  | .int n => .int n
  | .str s _ => .str s
  | .sym s => .sym s
  | .nil => .nil
  | .bool b => .bool b

theorem Key.val_inj {x y : Key} : x.val = y.val ↔ x = y := by
  constructor
  · cases x <;> cases y <;> simp [Key.val]
  · rintro rfl; rfl

/-- 要素の並びを意味論の値の並びに。 -/
def keys (xs : List Key) : List Value := xs.map Key.val

@[simp] theorem keys_length (xs : List Key) : (keys xs).length = xs.length := by simp [keys]

/-- 整数だけの集合は、要素を `Key.int` にしたもの。 -/
theorem ints_eq_keys (xs : List Int) : ints xs = keys (xs.map Key.int) := by simp [ints, keys, Key.val]

def asMs : Methods := ArySet.«ArySet».toMethods

def setObj (b : Nat) : Value := .obj "ArySet" [("@data", .ref "Array" b)]

theorem asMs_any : NoDef asMs "Array#any?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- 集合の要素の `eql?`。Integer・String・Symbol・nil・true・false は、`eql?` が値の等しさになる。 -/
def eqlv (x : Key) (v : Value) : Value := .bool (decide (v = x.val))

theorem str_eql (m : IntMode) (a : String) (h : isAscii a = true) (w : Key) :
    evalSend m (.str a) "eql?" [w.val] = .ok (.bool (decide (Value.str a = w.val))) := by
  have hs : ∀ v, evalSend m (.str a) "eql?" [v] = strSendMore a "eql?" [v] := fun v => by
    cases v <;> rfl
  rw [hs]
  cases w <;> simp only [strSendMore, h, Key.val] <;> simp <;> rw [Bool.eq_iff_iff] <;> simp

theorem eql_dispatch (call : Callee) (y x : Key) (c : Ctx) (s : St) :
    dispatch call y.val "eql?" [x.val] c s = (.ok (eqlv x y.val), s) := by
  cases y with
  | int n =>
    show ((Except.ok (.bool (match x.val with | .int k => decide (n = k) | _ => false)) : Except Error Value), s) = _
    cases x <;> simp [Key.val, eqlv]
  | str a h =>
    show dispatch call (.str a) "eql?" [x.val] c s = _
    rw [dispatch_str call a "eql?" [x.val] (by simp) (by simp) (by decide) (by simp) (by simp) (by decide) (by cases x <;> rfl), str_eql _ a h]; rfl
  | sym a =>
    show ((Except.ok (.bool (x.val == .sym a)) : Except Error Value), s) = _
    have hb : (x.val == .sym a) = decide (Value.sym a = x.val) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      exact (Value.beq_iff _ _).trans eq_comm
    rw [hb]; rfl
  | nil =>
    show ((Except.ok (.bool (decide (x.val = .nil))) : Except Error Value), s) = _
    simp only [eqlv, Key.val]; congr 3; exact decide_eq_decide.2 eq_comm
  | bool b =>
    show ((Except.ok (.bool (decide (x.val = .bool b))) : Except Error Value), s) = _
    simp only [eqlv, Key.val]; congr 3; exact decide_eq_decide.2 eq_comm

theorem eql_block (E : Env) (F : List Env) (x n : Key) (s : St) (c : Ctx) (call : Callee)
    (hE : List.lookup "x" E = some x.val) (he : List.lookup "e" E = none) (hs : s.frames = E :: F) :
    yieldBlkO ["e"] ["e"] ((do dispatch call (← var "e") "eql?" [← var "x"]) c) [n.val] s = (.ok (eqlv x n.val), s) := by
  rw [yieldBlkO_cons hs]
  have ht : Env.lookup (E.set "e" n.val) "x" = x.val := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hE]
  simp [bindParams, yieldArgs_one, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, ht, eql_dispatch, handleO, excO]
  rw [restore_set_of_none he, ← hs]

theorem any_eqlv (xs : List Key) (x : Key) :
    (keys xs).any (fun v => (eqlv x v).truthy) = decide (x ∈ xs) := by
  have hf : (fun v => (eqlv x v).truthy) ∘ Key.val = fun n => decide (n = x) := by
    funext n; simp [eqlv, Value.truthy, Key.val_inj]; cases decide (n = x) <;> rfl
  simp only [keys, List.any_map, hf]
  induction xs with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, ih]; simp [eq_comm]

theorem find_member_call (k b : Nat) (xs : List Key) (x : Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hfuel : xs.length < c.fuel) :
    table asMs (k + 3) (methodKey "ArySet" "find_member") [setObj b, x.val] c st =
      (.ok (.bool (decide (x ∈ xs))), st) := by
  let S : St := { st with env := [(selfKey, setObj b), ("x", x.val)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["e"] ["e"] ((do dispatch (table asMs (k + 2)) (← var "e") "eql?" [← var "x"]) c)) }
  have hany := arr_any_call (ms := asMs) (k := k) (b := b) (xs := keys xs) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := eqlv x) asMs_any rfl ha (by simpa using hfuel)
    (fun v hv s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv
      exact eql_block S.env S.frames x n s c _ rfl rfl hs)
  have hcur : curFields S.env = some [("@data", .ref "Array" b)] := by
    simp [S, curFields, List.lookup, ctorKey, selfKey, setObj]
  have hb : denote (table asMs (k + 2)) ArySet.ArySet.«find_member».body c
      { st with env := [selfKey, "x"].zip [setObj b, x.val] } =
      (.ok (.bool (decide (x ∈ xs))), S) := by
    rw [ArySet.Code.ArySet.«find_member_eq»]
    simp only [ArySet.Code.ArySet.«find_member», RubyM.bind_run]
    have hS : ({ st with env := [selfKey, "x"].zip [setObj b, x.val] } : St) = S := rfl
    rw [hS, ivar_run_of (st := S) "@data" hcur]
    have hfb : enumFallback "Array" "any?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, bindO_ok]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table asMs (k + 2) (blockName (methodKey "Array" "any?")) [.ref "Array" b] c' s)
      (st := S) hany rfl, any_eqlv]
  exact table_call_pure (m := { name := methodKey "ArySet" "find_member", params := [selfKey, "x"], body := ArySet.ArySet.«find_member».body })
    S (by with_unfolding_all rfl) rfl hb rfl


theorem include_call (k b : Nat) (xs : List Key) (x : Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hfuel : xs.length < c.fuel) :
    table asMs (k + 4) (methodKey "ArySet" "include?") [setObj b, x.val] c st =
      (.ok (.bool (decide (x ∈ xs))), st) := by
  have hb : denote (table asMs (k + 3)) ArySet.ArySet.«include?».body c
      { st with env := [selfKey, "x"].zip [setObj b, x.val] } =
      (.ok (.bool (decide (x ∈ xs))), { st with env := [selfKey, "x"].zip [setObj b, x.val] }) := by
    rw [ArySet.Code.ArySet.«include?_eq»]
    simp only [ArySet.Code.ArySet.«include?», RubyM.bind_run]
    simp [selfVal, evalSelf, liftE, selfKey, var_run, Env.lookup_cons, bindO_ok]
    rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj, find_member_call k b xs x c { st with env := [("self", setObj b), ("x", x.val)] } ha hfuel]
  exact table_call_pure (m := { name := methodKey "ArySet" "include?", params := [selfKey, "x"], body := ArySet.ArySet.«include?».body })
    _ (by with_unfolding_all rfl) rfl hb rfl

/-- 集合に1つ足したもの（もとの `add` の、すでにあれば何もしない）。 -/
def addL (xs : List Key) (x : Key) : List Key := if x ∈ xs then xs else xs ++ [x]

theorem add_call (k b : Nat) (xs : List Key) (x : Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hfuel : xs.length < c.fuel) :
    table asMs (k + 5) (methodKey "ArySet" "add") [setObj b, x.val] c st =
      (.ok (setObj b), { st with heap := st.heap.set b (.arr (keys (addL xs x))) }) := by
  have hb : denote (table asMs (k + 4)) ArySet.ArySet.«add».body c
      { st with env := [selfKey, "x"].zip [setObj b, x.val] } =
      (.ok (setObj b), { st with env := [selfKey, "x"].zip [setObj b, x.val], heap := st.heap.set b (.arr (keys (addL xs x))) }) := by
    rw [ArySet.Code.ArySet.«add_eq»]
    simp only [ArySet.Code.ArySet.«add», RubyM.bind_run]
    simp [selfVal, evalSelf, liftE, selfKey, var_run, Env.lookup_cons, bindO_ok]
    rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj, include_call k b xs x c { st with env := [("self", setObj b), ("x", x.val)] } ha hfuel]
    have hcur : curFields ([selfKey, "x"].zip [setObj b, x.val]) = some [("@data", .ref "Array" b)] := by
      simp [curFields, List.lookup, ctorKey, selfKey, setObj]
    by_cases hx : x ∈ xs
    · simp [hx, addL, Value.truthy, selfVal, evalSelf, liftE, List.lookup, selfKey]
      rw [heap_set_arrGet ha]
    · simp only [hx, addL, ite_false, decide_false, bindO_ok, Value.truthy]
      simp only [Bool.false_eq_true, ↓reduceIte, RubyM.bind_run]
      rw [ivar_run_of (st := { st with env := [("self", setObj b), ("x", x.val)] }) "@data" hcur]
      simp [bindO_ok, var_run, Env.lookup_cons, setObj, dispatch_array, arr_push_run (h := ha),
        selfVal, evalSelf, liftE, List.lookup, selfKey, St.setHeap, keys]
  exact table_call (m := { name := methodKey "ArySet" "add", params := [selfKey, "x"], body := ArySet.ArySet.«add».body })
    (by with_unfolding_all rfl) rfl hb


theorem addL_length_le (xs : List Key) (x : Key) : (addL xs x).length ≤ xs.length + 1 := by
  unfold addL; split <;> simp

theorem foldl_addL_length_le (xs ys : List Key) : (ys.foldl addL xs).length ≤ xs.length + ys.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons y l ih => simp only [List.foldl_cons, List.length_cons]; have := ih (addL xs y); have := addL_length_le xs y; omega

theorem foldl_take_succ (xs ys : List Key) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).foldl addL xs = addL ((ys.take i).foldl addL xs) ys[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

theorem merge_call (k a b : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap a = some (keys ys)) (hab : a ≠ b)
    (hfuel : xs.length + ys.length < c.fuel) :
    table asMs (k + 6) (methodKey "ArySet" "merge") [setObj b, .ref "Array" a] c st =
      (.ok (setObj b), { st with heap := st.heap.set b (.arr (keys (ys.foldl addL xs))) }) := by
  let E : Env := [("self", setObj b), ("enum", .ref "Array" a)]
  have hbl : b < st.heap.length := arrGet_lt ha
  let H : Nat → Heap := fun i => st.heap.set b (.arr (keys ((ys.take i).foldl addL xs)))
  let I : Nat → St → Prop := fun i s => s = { st with env := E, heap := H i }
  have hb : denote (table asMs (k + 5)) ArySet.ArySet.«merge».body c { st with env := [selfKey, "enum"].zip [setObj b, .ref "Array" a] } =
      (.ok (setObj b), { st with env := E, heap := H ys.length }) := by
    rw [ArySet.Code.ArySet.«merge_eq»]
    simp only [ArySet.Code.ArySet.«merge», RubyM.bind_run]
    have hl : Env.lookup [("self", setObj b), ("enum", Value.ref "Array" a)] "enum" = .ref "Array" a := rfl
    simp only [var_run, bindO_ok, selfKey, List.zip_cons_cons, List.zip_nil_left, hl]
    rw [arr_to_a_run (st := { st with env := [("self", setObj b), ("enum", .ref "Array" a)] }) _ hy, bindO_ok, sendBlock_array]
    have hstep : ∀ i (hi : i < (keys ys).length) s, I i s → ∃ v s',
        (blockM ["x"] ["x"] (do dispatch (table asMs (k + 5)) (← selfVal) "add" [← var "x"])).run [(keys ys)[i]] c s = (.ok v, s') ∧
          I (i + 1) s' := by
      intro i hi s hs
      subst hs
      simp only [keys_length] at hi
      have hgi : (keys ys)[i]'(by simpa using hi) = ys[i].val := by simp [keys]
      rw [hgi]
      have haI : arrGet (H i) b = some (keys ((ys.take i).foldl addL xs)) := arrGet_set_self hbl _
      have hfI : ((ys.take i).foldl addL xs).length < c.fuel := by
        have := foldl_addL_length_le xs (ys.take i); simp at this; omega
      refine ⟨setObj b, _, ?_, rfl⟩
      simp only [blockM, Block.run, blockO, bindParams, RubyM.bind_run]
      simp [selfVal, evalSelf, liftE, Env.set, List.lookup, E, selfKey, var_run, Env.lookup_cons, bindO_ok]
      rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
      rw [add_call k b _ ys[i] c _ haI hfI]
      simp [handleO, excO, restoreVars, H, List.set_set, foldl_take_succ xs ys hi, List.lookup]
    obtain ⟨s', h, hI⟩ := each_arr_inv (mode := c.mode) (blk := fun ws s => (blockM ["x"] ["x"] (do dispatch (table asMs (k + 5)) (← selfVal) "add" [← var "x"])).run ws c s)
      (ys := keys ys) (bound := c.fuel) I (fun i s hs => by subst hs; simp only [H]; rw [arrGet_set_ne hab.symm]; exact hy) hstep
      (by simp; omega) (by simp only [I, H, List.take_zero, List.foldl_nil]; rw [heap_set_arrGet ha])
    simp only [keys_length] at hI
    rw [h, bindO_ok, hI]
    simp [selfVal, evalSelf, liftE, List.lookup, E, selfKey]
  have := table_call (f := methodKey "ArySet" "merge") (m := { name := methodKey "ArySet" "merge", params := [selfKey, "enum"], body := ArySet.ArySet.«merge».body })
    (by with_unfolding_all rfl) rfl hb
  rw [this]
  simp [H, List.take_of_length_le (Nat.le_refl _)]


theorem new_call (k : Nat) (c : Ctx) (st : St) :
    newObj (table asMs (k + 2)) "ArySet" [] c st =
      (.ok (setObj st.heap.length), { st with heap := st.heap ++ [.arr []] }) := by
  have hb : denote (table asMs (k + 1)) ArySet.ArySet.«initialize».body c
      { st with env := [(ctorKey, .obj "ArySet" [])] } =
      (.ok (.ref "Array" st.heap.length), { st with env := [(ctorKey, setObj st.heap.length)], heap := st.heap ++ [.arr []] }) := by
    rw [ArySet.Code.ArySet.«initialize_eq»]
    simp only [ArySet.Code.ArySet.«initialize», RubyM.bind_run, arrLit, bindO_ok, allocO]
    simp [ivarSet_run_of (st := { st with env := [(ctorKey, .obj "ArySet" []) ], heap := st.heap ++ [.arr []] }) "@data" _ rfl]
    simp [Env.set, setObj, ctorKey]
    done
  unfold newObj
  have hf : asMs.find? (ctorName "ArySet") =
      some { name := ctorName "ArySet", params := [ctorKey], body := .seq ArySet.ArySet.«initialize».body (.var ctorKey) } := by
    with_unfolding_all rfl
  have hb2 : denote (table asMs (k + 1)) (.seq ArySet.ArySet.«initialize».body (.var ctorKey)) c
      { st with env := [ctorKey].zip [.obj "ArySet" []] } =
      (.ok (setObj st.heap.length), { st with env := [(ctorKey, setObj st.heap.length)], heap := st.heap ++ [.arr []] }) := by
    rw [denote_seq]
    have h0 : ({ st with env := [ctorKey].zip [.obj "ArySet" []] } : St) = { st with env := [(ctorKey, .obj "ArySet" [])] } := rfl
    rw [h0, hb]
    simp [denote, var, Env.lookup_cons]
  rw [table_call hf rfl hb2]


theorem to_a_call (k o : Nat) (ys : List Key) (c : Ctx) (st : St) (hy : arrGet st.heap o = some (keys ys)) :
    table asMs (k + 1) (methodKey "ArySet" "to_a") [setObj o] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (keys ys)] }) := by
  have hcur : curFields [(selfKey, setObj o)] = some [("@data", .ref "Array" o)] := by
    simp [curFields, List.lookup, ctorKey, selfKey, setObj]
  have hb : denote (table asMs k) ArySet.ArySet.«to_a».body c { st with env := [selfKey].zip [setObj o] } =
      (.ok (.ref "Array" st.heap.length), { st with env := [(selfKey, setObj o)], heap := st.heap ++ [.arr (keys ys)] }) := by
    rw [ArySet.Code.ArySet.«to_a_eq»]
    simp only [ArySet.Code.ArySet.«to_a», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
    rw [ivar_run_of (st := { st with env := [(selfKey, setObj o)] }) "@data" hcur]
    simp only [bindO_ok, Env.lookup_cons, ite_true]
    rw [arr_dup_run (st := { st with env := [(selfKey, setObj o)] }) _ hy]
  rw [table_call (f := methodKey "ArySet" "to_a") (m := { name := methodKey "ArySet" "to_a", params := [selfKey], body := ArySet.ArySet.«to_a».body })
    (by with_unfolding_all rfl) rfl hb]

theorem each_fold {mode : IntMode} {blk : List Value → St → Outcome Value} {bound a b : Nat} {ys : List Key}
    (g : List Key → Key → List Key) (acc0 : List Key) (S0 : St) (hab : a ≠ b)
    (hy : arrGet S0.heap a = some (keys ys)) (h0 : arrGet S0.heap b = some (keys acc0)) (hbound : ys.length < bound)
    (hstep : ∀ i (hi : i < ys.length), ∃ v,
      blk [ys[i].val] { S0 with heap := S0.heap.set b (.arr (keys ((ys.take i).foldl g acc0))) } =
        (.ok v, { S0 with heap := S0.heap.set b (.arr (keys (g ((ys.take i).foldl g acc0) ys[i]))) })) :
    blockSendO mode blk bound (.ref "Array" a) "each" [] S0 =
      (.ok (.ref "Array" a), { S0 with heap := S0.heap.set b (.arr (keys (ys.foldl g acc0))) }) := by
  let I : Nat → St → Prop := fun i s => s = { S0 with heap := S0.heap.set b (.arr (keys ((ys.take i).foldl g acc0))) }
  obtain ⟨s', h, hI⟩ := each_arr_inv (mode := mode) (blk := blk) (ys := keys ys) (bound := bound) I
    (fun i s hs => by subst hs; simp only; rw [arrGet_set_ne hab.symm]; exact hy)
    (fun i hi s hs => by
      subst hs
      simp only [keys_length] at hi
      have hgi : (keys ys)[i]'(by simpa using hi) = ys[i].val := by simp [keys]
      rw [hgi]
      obtain ⟨v, hv⟩ := hstep i hi
      refine ⟨v, _, hv, ?_⟩
      simp only [I, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil])
    (by simpa using hbound) (by simp only [I, List.take_zero, List.foldl_nil]; rw [heap_set_arrGet h0])
  simp only [keys_length, I, List.take_of_length_le (Nat.le_refl _)] at hI
  rw [h, hI]


theorem union_call (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) :
    ∃ st', table asMs (k + 7) (methodKey "ArySet" "union") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys (ys.foldl addL (xs.foldl addL []))) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  let n := st.heap.length
  have hbn : b < n := arrGet_lt hx
  have hon : o < n := arrGet_lt hy
  let acc0 := xs.foldl addL []
  let H1 : Heap := st.heap ++ [.arr []]
  let H2 : Heap := H1.set n (.arr (keys acc0))
  let H3 : Heap := H2 ++ [.arr (keys ys)]
  have hb : ∃ E, denote (table asMs (k + 6)) ArySet.ArySet.«union».body c { st with env := [selfKey, "other"].zip [setObj b, setObj o] } =
      (.ok (setObj n), { st with env := E, heap := H3.set n (.arr (keys (ys.foldl addL acc0))) }) := by
    rw [ArySet.Code.ArySet.«union_eq»]
    simp only [ArySet.Code.ArySet.«union», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
    rw [new_call (k + 4) c, bindO_ok]
    let E0 : Env := [(selfKey, setObj b), ("other", setObj o)]
    have hcur : curFields E0 = some [("@data", .ref "Array" b)] := by
      simp [E0, curFields, List.lookup, ctorKey, selfKey, setObj]
    simp only
    rw [ivar_run_of (st := { st with env := E0, heap := H1 }) "@data" hcur, bindO_ok]
    rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
    have hH1n : arrGet H1 n = some (keys []) := by simp [H1, n, arrGet, keys]
    have hH1b : arrGet H1 b = some (keys xs) := by
      simp only [H1, arrGet, List.getElem?_append_left hbn]; exact hx
    have hld : Env.lookup [("@data", Value.ref "Array" b)] "@data" = .ref "Array" b := rfl
    rw [hld, merge_call k b n [] xs c { st with env := E0, heap := H1 } hH1n hH1b (by omega) (by simp; omega), bindO_ok]
    simp only [assign_run, bindO_ok, var_run]
    let E1 : Env := E0.set "r" (setObj n)
    have hlo : E1.lookup "other" = setObj o := rfl
    have hlr : E1.lookup "r" = setObj n := rfl
    show ∃ E, bindO (dispatch (table asMs (k + 6)) (E1.lookup "other") "to_a" [] c { st with env := E1, heap := H2 }) _ = _
    rw [hlo, setObj, dispatch_obj _ _ _ (by decide), ← setObj]
    have hH2o : arrGet H2 o = some (keys ys) := by
      simp only [H2, H1, n]; rw [arrGet_set_ne (by omega)]; simp only [arrGet, List.getElem?_append_left hon]; exact hy
    have hH2n : H2.length = n + 1 := by simp [H2, H1, n]
    rw [to_a_call (k + 5) o ys c { st with env := E1, heap := H2 } hH2o, bindO_ok]
    simp only [hH2n]
    rw [sendBlock_array]
    have hH3m : arrGet H3 (n + 1) = some (keys ys) := by
      simp only [H3, arrGet]; rw [List.getElem?_append_right (by omega)]; simp [hH2n]
    have hH3n : arrGet H3 n = some (keys acc0) := by
      simp only [H3, arrGet]; rw [List.getElem?_append_left (by omega)]; simp [H2, H1, n]
    rw [each_fold (mode := c.mode) (bound := c.fuel) addL acc0 { st with env := E1, heap := H3 } (by omega) hH3m hH3n (by omega) ?step]
    case step =>
      intro i hi
      have hbl3 : n < H3.length := arrGet_lt hH3n
      have haI : arrGet (H3.set n (.arr (keys ((ys.take i).foldl addL acc0)))) n = some (keys ((ys.take i).foldl addL acc0)) :=
        arrGet_set_self hbl3 _
      have hfI : ((ys.take i).foldl addL acc0).length < c.fuel := by
        have h1 := foldl_addL_length_le acc0 (ys.take i); have h2 := foldl_addL_length_le [] xs
        simp only [acc0] at h1 ⊢; simp at h1 h2; omega
      refine ⟨setObj n, ?_⟩
      simp only [blockM, Block.run, blockO, bindParams, RubyM.bind_run]
      have hlr' : (E1.set "x" (ys[i].val)).lookup "r" = setObj n := by rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
      have hlx : (E1.set "x" (ys[i].val)).lookup "x" = ys[i].val := Env.lookup_set_self _ _ _
      rw [ite_eq_left (by simp)]
      simp only [List.headD, var_run, hlr', hlx, bindO_ok]
      rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
      rw [add_call (k + 1) n _ ys[i] c { st with env := E1.set "x" (ys[i].val), heap := H3.set n (.arr (keys ((ys.take i).foldl addL acc0))) } haI hfI]
      simp [handleO, excO, restore_set_of_none (show List.lookup "x" E1 = none from rfl), List.set_set]
    exact ⟨E1, by simp only [bindO_ok, hlr]; rfl⟩
  obtain ⟨E, hb⟩ := hb
  refine ⟨_, table_call (f := methodKey "ArySet" "union") (m := { name := methodKey "ArySet" "union", params := [selfKey, "other"], body := ArySet.ArySet.«union».body })
    (by with_unfolding_all rfl) rfl hb, ?_, rfl, rfl, rfl, ?_⟩
  · show arrGet (H3.set n _) n = _
    exact arrGet_set_self (by simp [H3, H2, H1, n]) _
  · intro q hq
    show (H3.set n _)[q]? = _
    simp only [H3, H2, H1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left hq]


/-- 積の1歩: `xs` にあれば足す。 -/
def interL (xs : List Key) (acc : List Key) (y : Key) : List Key := if y ∈ xs then addL acc y else acc

theorem foldl_interL_length_le (xs acc ys : List Key) : (ys.foldl (interL xs) acc).length ≤ acc.length + ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (interL xs acc y)
    have : (interL xs acc y).length ≤ acc.length + 1 := by unfold interL; split; exact addL_length_le _ _; omega
    omega

theorem intersection_call (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) :
    ∃ st', table asMs (k + 7) (methodKey "ArySet" "intersection") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys (ys.foldl (interL xs) [])) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  let n := st.heap.length
  have hbn : b < n := arrGet_lt hx
  have hon : o < n := arrGet_lt hy
  let H1 : Heap := st.heap ++ [.arr []]
  let H3 : Heap := H1 ++ [.arr (keys ys)]
  have hb : ∃ E, denote (table asMs (k + 6)) ArySet.ArySet.«intersection».body c { st with env := [selfKey, "other"].zip [setObj b, setObj o] } =
      (.ok (setObj n), { st with env := E, heap := H3.set n (.arr (keys (ys.foldl (interL xs) []))) }) := by
    rw [ArySet.Code.ArySet.«intersection_eq»]
    simp only [ArySet.Code.ArySet.«intersection», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
    rw [new_call (k + 4) c, bindO_ok]
    let E0 : Env := [(selfKey, setObj b), ("other", setObj o)]
    simp only [assign_run, bindO_ok, var_run]
    let E1 : Env := E0.set "r" (setObj n)
    have hlo : E1.lookup "other" = setObj o := rfl
    have hlr : E1.lookup "r" = setObj n := rfl
    have hls : List.lookup "self" E1 = some (setObj b) := rfl
    show ∃ E, bindO (dispatch (table asMs (k + 6)) (E1.lookup "other") "to_a" [] c { st with env := E1, heap := H1 }) _ = _
    rw [hlo, setObj, dispatch_obj _ _ _ (by decide), ← setObj]
    have hH1o : arrGet H1 o = some (keys ys) := by
      simp only [H1, arrGet, List.getElem?_append_left hon]; exact hy
    have hH1n : H1.length = n + 1 := by simp [H1, n]
    rw [to_a_call (k + 5) o ys c { st with env := E1, heap := H1 } hH1o, bindO_ok]
    simp only [hH1n]
    rw [sendBlock_array]
    have hH3m : arrGet H3 (n + 1) = some (keys ys) := by
      simp only [H3, arrGet]; rw [List.getElem?_append_right (by omega)]; simp [hH1n]
    have hH3n : arrGet H3 n = some (keys []) := by
      simp only [H3, arrGet]; rw [List.getElem?_append_left (by omega)]; simp [H1, n, keys]
    rw [each_fold (mode := c.mode) (bound := c.fuel) (interL xs) [] { st with env := E1, heap := H3 } (by omega) hH3m hH3n (by omega) ?step]
    case step =>
      intro i hi
      have hbl3 : n < H3.length := arrGet_lt hH3n
      let acc := (ys.take i).foldl (interL xs) []
      have haI : arrGet (H3.set n (.arr (keys acc))) n = some (keys acc) := arrGet_set_self hbl3 _
      have hxI : arrGet (H3.set n (.arr (keys acc))) b = some (keys xs) := by
        rw [arrGet_set_ne (by omega)]; simp only [H3, H1, arrGet]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hbn]; exact hx
      have hfI : acc.length < c.fuel := by
        have h1 := foldl_interL_length_le xs [] (ys.take i)
        simp at h1; simp only [acc]; omega
      simp only [blockM, Block.run, blockO, bindParams, RubyM.bind_run]
      have hlr' : (E1.set "x" (ys[i].val)).lookup "r" = setObj n := by rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
      have hlx : (E1.set "x" (ys[i].val)).lookup "x" = ys[i].val := Env.lookup_set_self _ _ _
      have hls' : List.lookup selfKey (E1.set "x" (ys[i].val)) = some (setObj b) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hls
      rw [ite_eq_left (by simp)]
      simp only [List.headD, var_run, hlx, bindO_ok, selfVal, evalSelf, liftE, hls']
      rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
      rw [include_call (k + 2) b xs ys[i] c { st with env := E1.set "x" (ys[i].val), heap := H3.set n (.arr (keys acc)) } hxI (by omega), bindO_ok]
      by_cases hm : ys[i] ∈ xs
      · refine ⟨setObj n, ?_⟩
        simp only [hm, decide_true, Value.truthy, ite_true]
        simp only [RubyM.bind_run, var_run, hlr', hlx, bindO_ok]
        rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
        rw [add_call (k + 1) n _ ys[i] c { st with env := E1.set "x" (ys[i].val), heap := H3.set n (.arr (keys acc)) } haI hfI]
        simp [handleO, excO, restore_set_of_none (show List.lookup "x" E1 = none from rfl), List.set_set, interL, hm, acc]
      · refine ⟨.nil, ?_⟩
        simp only [hm, decide_false, Value.truthy, Bool.false_eq_true, ↓reduceIte]
        simp [handleO, excO, restore_set_of_none (show List.lookup "x" E1 = none from rfl), interL, hm, acc]
    exact ⟨E1, by simp only [bindO_ok, hlr]⟩
  obtain ⟨E, hb⟩ := hb
  refine ⟨_, table_call (f := methodKey "ArySet" "intersection") (m := { name := methodKey "ArySet" "intersection", params := [selfKey, "other"], body := ArySet.ArySet.«intersection».body })
    (by with_unfolding_all rfl) rfl hb, ?_, rfl, rfl, rfl, ?_⟩
  · show arrGet (H3.set n _) n = _
    exact arrGet_set_self (by simp [H3, H1, n]) _
  · intro q hq
    show (H3.set n _)[q]? = _
    simp only [H3, H1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_append_left hq]


/-! ### リストの上の法則 -/

theorem mem_addL {xs : List Key} {x y : Key} : y ∈ addL xs x ↔ y ∈ xs ∨ y = x := by
  unfold addL; split
  · constructor
    · exact .inl
    · rintro (h | rfl) <;> assumption
  · simp

theorem addL_nodup {xs : List Key} (h : xs.Nodup) (x : Key) : (addL xs x).Nodup := by
  unfold addL; split
  · exact h
  · rename_i hx
    rw [List.nodup_append]
    exact ⟨h, by simp, by intro a ha b hb; simp at hb; subst hb; intro he; subst he; exact hx ha⟩

theorem mem_foldl_addL {acc ys : List Key} {y : Key} : y ∈ ys.foldl addL acc ↔ y ∈ acc ∨ y ∈ ys := by
  induction ys generalizing acc with
  | nil => simp
  | cons z l ih => rw [List.foldl_cons, ih, mem_addL]; simp [or_assoc, or_comm (a := y = z)]

theorem foldl_addL_nodup {acc : List Key} (h : acc.Nodup) (ys : List Key) : (ys.foldl addL acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact h
  | cons z l ih => exact ih (addL_nodup h z)

theorem mem_foldl_interL {xs acc ys : List Key} {y : Key} : y ∈ ys.foldl (interL xs) acc ↔ y ∈ acc ∨ (y ∈ ys ∧ y ∈ xs) := by
  induction ys generalizing acc with
  | nil => simp
  | cons z l ih =>
    rw [List.foldl_cons, ih]
    unfold interL
    split
    · rw [mem_addL]; simp only [List.mem_cons]; constructor
      · rintro ((h | rfl) | ⟨h, h'⟩)
        · exact .inl h
        · exact .inr ⟨.inl rfl, by assumption⟩
        · exact .inr ⟨.inr h, h'⟩
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr ⟨h, h'⟩
    · rename_i hz; simp only [List.mem_cons]; constructor
      · rintro (h | ⟨h, h'⟩)
        · exact .inl h
        · exact .inr ⟨.inr h, h'⟩
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact .inl h
        · exact absurd h' hz
        · exact .inr ⟨h, h'⟩

theorem foldl_interL_nodup (xs : List Key) {acc : List Key} (h : acc.Nodup) (ys : List Key) : (ys.foldl (interL xs) acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact h
  | cons z l ih => exact ih (by unfold interL; split; exact addL_nodup h z; exact h)


theorem asMs_delete_if : NoDef asMs "Array#delete_if&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem filter_eqlv (xs : List Key) (x : Key) :
    (keys xs).filter (fun v => !(eqlv x v).truthy) = keys (xs.filter (· ≠ x)) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [keys, List.map_cons, List.filter_cons] at ih ⊢
    rw [ih]; by_cases h : a = x <;> simp [h, eqlv, Value.truthy, Key.val_inj]

theorem remove_member_call (k b : Nat) (xs : List Key) (x : Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hfuel : xs.length < c.fuel) (hsmall : xs.length < 9223372036854775807) :
    ∃ H, table asMs (k + 4) (methodKey "ArySet" "remove_member") [setObj b, x.val] c st =
        (.ok (.ref "Array" b), { st with heap := H }) ∧ arrGet H b = some (keys (xs.filter (· ≠ x))) ∧
      st.heap.length ≤ H.length ∧ ∀ p, p < st.heap.length → p ≠ b → H[p]? = st.heap[p]? := by
  let S : St := { st with env := [(selfKey, setObj b), ("x", x.val)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["e"] ["e"] ((do dispatch (table asMs (k + 3)) (← var "e") "eql?" [← var "x"]) c)) }
  obtain ⟨st', hdel, hd, he, ho, hf, hl, hp⟩ := arr_delete_if_pure (ms := asMs) (k := k) (b := b) (xs := keys xs) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := eqlv x) asMs_delete_if rfl ha (by simpa using hfuel) (by simpa using hsmall)
    (fun v hv s hs => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv
      exact eql_block S.env S.frames x n s c _ rfl rfl hs)
  have hcur : curFields S.env = some [("@data", .ref "Array" b)] := by
    simp [S, curFields, List.lookup, ctorKey, selfKey, setObj]
  have hb : denote (table asMs (k + 3)) ArySet.ArySet.«remove_member».body c
      { st with env := [selfKey, "x"].zip [setObj b, x.val] } =
      (.ok (.ref "Array" b), { st' with env := S.env, frames := S.frames }) := by
    rw [ArySet.Code.ArySet.«remove_member_eq»]
    simp only [ArySet.Code.ArySet.«remove_member», RubyM.bind_run]
    have hS : ({ st with env := [selfKey, "x"].zip [setObj b, x.val] } : St) = S := rfl
    rw [hS, ivar_run_of (st := S) "@data" hcur]
    have hfb : enumFallback "Array" "delete_if" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, bindO_ok]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table asMs (k + 3) (blockName (methodKey "Array" "delete_if")) [.ref "Array" b] c' s)
      (st := S) hdel hf]
  refine ⟨st'.heap, ?_, by rw [hd, filter_eqlv], hl, hp⟩
  rw [table_call (m := { name := methodKey "ArySet" "remove_member", params := [selfKey, "x"], body := ArySet.ArySet.«remove_member».body })
    (by with_unfolding_all rfl) rfl hb]
  cases st; cases st'; simp_all [S]

theorem delete_call (k b : Nat) (xs : List Key) (x : Key) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (keys xs)) (hfuel : xs.length < c.fuel) (hsmall : xs.length < 9223372036854775807) :
    ∃ H, table asMs (k + 5) (methodKey "ArySet" "delete") [setObj b, x.val] c st =
        (.ok (setObj b), { st with heap := H }) ∧ arrGet H b = some (keys (xs.filter (· ≠ x))) ∧
      st.heap.length ≤ H.length ∧ ∀ p, p < st.heap.length → p ≠ b → H[p]? = st.heap[p]? := by
  let S : St := { st with env := [("self", setObj b), ("x", x.val)] }
  obtain ⟨H, hr, hd, hl, hp⟩ := remove_member_call k b xs x c S ha hfuel hsmall
  have hb : denote (table asMs (k + 4)) ArySet.ArySet.«delete».body c
      { st with env := [selfKey, "x"].zip [setObj b, x.val] } =
      (.ok (setObj b), { S with heap := H }) := by
    rw [ArySet.Code.ArySet.«delete_eq»]
    simp only [ArySet.Code.ArySet.«delete», RubyM.bind_run]
    simp [selfVal, evalSelf, liftE, selfKey, var_run, Env.lookup_cons, bindO_ok]
    rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj, hr]
    simp [List.lookup, S]
  refine ⟨H, ?_, hd, hl, hp⟩
  rw [table_call (m := { name := methodKey "ArySet" "delete", params := [selfKey, "x"], body := ArySet.ArySet.«delete».body })
    (by with_unfolding_all rfl) rfl hb]

/-- 差の1歩: `y` を取り除く。 -/
def delL (acc : List Key) (y : Key) : List Key := acc.filter (· ≠ y)

theorem foldl_delL_length_le (acc ys : List Key) : (ys.foldl delL acc).length ≤ acc.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons y l ih => simp only [List.foldl_cons]; exact Nat.le_trans (ih _) (List.length_filter_le _ _)

theorem difference_call (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) (hsmall : xs.length < 9223372036854775807) :
    ∃ st', table asMs (k + 7) (methodKey "ArySet" "difference") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys (ys.foldl delL (xs.foldl addL []))) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  let n := st.heap.length
  have hbn : b < n := arrGet_lt hx
  have hon : o < n := arrGet_lt hy
  let acc0 := xs.foldl addL []
  let H1 : Heap := st.heap ++ [.arr []]
  let H2 : Heap := H1.set n (.arr (keys acc0))
  let H3 : Heap := H2 ++ [.arr (keys ys)]
  have hb : ∃ E H, denote (table asMs (k + 6)) ArySet.ArySet.«difference».body c { st with env := [selfKey, "other"].zip [setObj b, setObj o] } =
      (.ok (setObj n), { st with env := E, heap := H }) ∧ arrGet H n = some (keys (ys.foldl delL acc0)) ∧
      ∀ q, q < n → H[q]? = st.heap[q]? := by
    rw [ArySet.Code.ArySet.«difference_eq»]
    simp only [ArySet.Code.ArySet.«difference», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
    rw [new_call (k + 4) c, bindO_ok]
    let E0 : Env := [(selfKey, setObj b), ("other", setObj o)]
    have hcur : curFields E0 = some [("@data", .ref "Array" b)] := by
      simp [E0, curFields, List.lookup, ctorKey, selfKey, setObj]
    simp only
    rw [ivar_run_of (st := { st with env := E0, heap := H1 }) "@data" hcur, bindO_ok]
    rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj]
    have hH1n : arrGet H1 n = some (keys []) := by simp [H1, n, arrGet, keys]
    have hH1b : arrGet H1 b = some (keys xs) := by
      simp only [H1, arrGet, List.getElem?_append_left hbn]; exact hx
    have hld : Env.lookup [("@data", Value.ref "Array" b)] "@data" = .ref "Array" b := rfl
    rw [hld, merge_call k b n [] xs c { st with env := E0, heap := H1 } hH1n hH1b (by omega) (by simp; omega), bindO_ok]
    simp only [assign_run, bindO_ok, var_run]
    let E1 : Env := E0.set "r" (setObj n)
    have hlo : E1.lookup "other" = setObj o := rfl
    have hlr : E1.lookup "r" = setObj n := rfl
    show ∃ E H, bindO (dispatch (table asMs (k + 6)) (E1.lookup "other") "to_a" [] c { st with env := E1, heap := H2 }) _ = _ ∧ _
    rw [hlo, setObj, dispatch_obj _ _ _ (by decide), ← setObj]
    have hH2o : arrGet H2 o = some (keys ys) := by
      simp only [H2, H1, n]; rw [arrGet_set_ne (by omega)]; simp only [arrGet, List.getElem?_append_left hon]; exact hy
    have hH2n : H2.length = n + 1 := by simp [H2, H1, n]
    rw [to_a_call (k + 5) o ys c { st with env := E1, heap := H2 } hH2o, bindO_ok]
    simp only [hH2n]
    rw [sendBlock_array]
    let I : Nat → St → Prop := fun i s => ∃ Hs, s = { env := E1, out := st.out, heap := Hs, frames := st.frames } ∧
      arrGet Hs n = some (keys ((ys.take i).foldl delL acc0)) ∧ H3.length ≤ Hs.length ∧
      ∀ p, p < H3.length → p ≠ n → Hs[p]? = H3[p]?
    have hH3len : H3.length = n + 2 := by simp [H3, hH2n]
    obtain ⟨s', hE, hI⟩ := each_arr_inv (mode := c.mode) (bound := c.fuel) (b := n + 1) (ys := keys ys)
      (blk := fun ws s => (blockM ["x"] ["x"] (do dispatch (table asMs (k + 6)) (← var "r") "delete" [← var "x"])).run ws c s)
      (st := { env := E1, out := st.out, heap := H2 ++ [HeapObj.arr (keys ys)], frames := st.frames }) I
      (fun i s ⟨Hs, hs, _, _, hp⟩ => by
        subst hs
        show arrGet Hs (n + 1) = _
        unfold arrGet; rw [hp (n + 1) (by omega) (by omega)]
        simp only [H3]; rw [List.getElem?_append_right (by omega)]; simp [hH2n])
      (fun i hi s ⟨Hs, hs, haI, hlI, hpI⟩ => by
        subst hs
        simp only [keys_length] at hi
        have hgi : (keys ys)[i]'(by simpa using hi) = ys[i].val := by simp [keys]
        rw [hgi]
        have hlen0 : acc0.length ≤ xs.length := by have := foldl_addL_length_le [] xs; simpa [acc0] using this
        have hlenI := foldl_delL_length_le acc0 (ys.take i)
        obtain ⟨H', hr, hd, hl, hp⟩ := delete_call (k + 1) n _ ys[i] c { st with env := E1.set "x" (ys[i].val), heap := Hs } haI
          (by omega) (by omega)
        simp only at hl hp
        refine ⟨setObj n, _, ?_, H', rfl, ?_, by omega, ?_⟩
        · simp only [blockM, Block.run, blockO, bindParams, RubyM.bind_run]
          have hlr' : (E1.set "x" (ys[i].val)).lookup "r" = setObj n := by rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
          have hlx : (E1.set "x" (ys[i].val)).lookup "x" = ys[i].val := Env.lookup_set_self _ _ _
          rw [ite_eq_left (by simp)]
          simp only [List.headD, var_run, hlr', hlx, bindO_ok]
          rw [setObj, dispatch_obj _ _ _ (by decide), ← setObj, hr]
          simp [handleO, excO, restore_set_of_none (show List.lookup "x" E1 = none from rfl)]
        · rw [hd, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
        · intro p hp3 hpn
          rw [hp p (by omega) hpn]; exact hpI p hp3 hpn)
      (by simp; omega) ⟨H3, rfl, by
        simp only [H3, List.take_zero, List.foldl_nil, arrGet]; rw [List.getElem?_append_left (by omega)]; simp [H2, H1, n],
        Nat.le_refl _, fun _ _ _ => rfl⟩
    obtain ⟨Hs, rfl, hHn, _, hHp⟩ := hI
    refine ⟨E1, Hs, by rw [hE]; simp only [bindO_ok, hlr]; rfl, ?_, ?_⟩
    · simpa [List.take_of_length_le] using hHn
    · intro q hq
      rw [hHp q (by omega) (by omega)]
      simp only [H3, H2, H1]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (by omega), List.getElem?_append_left hq]
  obtain ⟨E, H, hb, hHn, hHp⟩ := hb
  exact ⟨_, table_call (f := methodKey "ArySet" "difference") (m := { name := methodKey "ArySet" "difference", params := [selfKey, "other"], body := ArySet.ArySet.«difference».body })
    (by with_unfolding_all rfl) rfl hb, hHn, rfl, rfl, rfl, hHp⟩

theorem mem_foldl_delL {acc ys : List Key} {y : Key} : y ∈ ys.foldl delL acc ↔ y ∈ acc ∧ y ∉ ys := by
  induction ys generalizing acc with
  | nil => simp
  | cons z l ih => rw [List.foldl_cons, ih]; simp [delL, and_assoc]

theorem foldl_delL_nodup {acc : List Key} (h : acc.Nodup) (ys : List Key) : (ys.foldl delL acc).Nodup := by
  induction ys generalizing acc with
  | nil => exact h
  | cons z l ih => exact ih (h.filter _)

/-! ### 集合の演算の仕様（重複のない配列で、要素の条件どおり） -/

theorem union_spec (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) :
    ∃ st' zs, table asMs (k + 7) (methodKey "ArySet" "union") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys zs) ∧ zs.Nodup ∧ (∀ y, y ∈ zs ↔ y ∈ xs ∨ y ∈ ys) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨st', h, ha, ho, he, hf, hp⟩ := union_call k b o xs ys c st hx hy hfuel
  exact ⟨st', _, h, ha, foldl_addL_nodup (foldl_addL_nodup List.nodup_nil xs) ys,
    fun y => by rw [mem_foldl_addL, mem_foldl_addL]; simp, ho, he, hf, hp⟩

theorem intersection_spec (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) :
    ∃ st' zs, table asMs (k + 7) (methodKey "ArySet" "intersection") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys zs) ∧ zs.Nodup ∧ (∀ y, y ∈ zs ↔ y ∈ xs ∧ y ∈ ys) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨st', h, ha, ho, he, hf, hp⟩ := intersection_call k b o xs ys c st hx hy hfuel
  exact ⟨st', _, h, ha, foldl_interL_nodup xs List.nodup_nil ys,
    fun y => by rw [mem_foldl_interL]; simp [and_comm], ho, he, hf, hp⟩

theorem difference_spec (k b o : Nat) (xs ys : List Key) (c : Ctx) (st : St)
    (hx : arrGet st.heap b = some (keys xs)) (hy : arrGet st.heap o = some (keys ys))
    (hfuel : xs.length + ys.length < c.fuel) (hsmall : xs.length < 9223372036854775807) :
    ∃ st' zs, table asMs (k + 7) (methodKey "ArySet" "difference") [setObj b, setObj o] c st = (.ok (setObj st.heap.length), st') ∧
      arrGet st'.heap st.heap.length = some (keys zs) ∧ zs.Nodup ∧ (∀ y, y ∈ zs ↔ y ∈ xs ∧ y ∉ ys) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ st'.frames = st.frames ∧ ∀ q, q < st.heap.length → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨st', h, ha, ho, he, hf, hp⟩ := difference_call k b o xs ys c st hx hy hfuel hsmall
  exact ⟨st', _, h, ha, foldl_delL_nodup (foldl_addL_nodup List.nodup_nil xs) ys,
    fun y => by rw [mem_foldl_delL, mem_foldl_addL]; simp, ho, he, hf, hp⟩

end SpinelSem.Specs.ArySet
