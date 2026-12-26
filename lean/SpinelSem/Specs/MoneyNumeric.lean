import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MoneyNumeric
import SpinelSem.ComparableLemmas
import SpinelSem.HeapLemmas

/-!
# tests/programs/money_numeric.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MoneyNumeric.Code.<メソッド名>`）と、
それが評価器と一致すること（`MoneyNumeric.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MoneyNumeric.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MoneyNumeric

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/money_numeric.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MoneyNumeric.program =
      { stdout := "-220\n250\nfalse\ntrue\ntrue\ntrue\n-250\ntrue\nfalse\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Numeric を継承したクラス

docs/decisions/2026-12-24-core-bases.md。`Money` は `Numeric` を継承し、`<=>` と `-@` だけを書く。`positive?` と `abs` は、
書き換えで親にした `Numeric__sr_base` から受けつぐもので、中で `Money` の `<=>` と `-@` を呼ぶ。

- `cmp_int`: `m <=> n`（n は Integer）は、`@cents` と n を比べた -1・0・1
- `positive_call`: 受けついだ `m.positive?` は、`@cents` が正のときだけ true
- `abs_call`: 受けついだ `m.abs` は、`@cents` が負なら符号を反対にした新しい `Money`、そうでなければ m そのもの
-/

/-- ファイルのメソッドを全部定義した後のメソッド表。 -/
abbrev methods : Methods :=
  let ms := MoneyNumeric.«Numeric__sr_base».methodsIn []
  [MoneyNumeric.«__sr_operand», MoneyNumeric.«__sr_uminus»] ++ MoneyNumeric.«Money».methodsIn ms ++ ms

/-- クラスを定義した後のヒープの印: `Money` は `Comparable` の演算子を持ち、祖先に `Numeric__sr_base` がある。 -/
structure Loaded (h : Heap) : Prop where
  cmp : cmpClassH h "Money" = true
  base : (classAncestorsH h "Money").contains "Numeric__sr_base" = true

/-- ファイルのクラスの定義を実行した後のヒープは `Loaded` を満たす。 -/
theorem loaded_program : Loaded (runTop .cruby 60 [] (MoneyNumeric.program.take 6) { env := [], out := [] }).2.heap := by
  constructor <;> with_unfolding_all rfl

/-- Integer は、ファイルのクラスの値ではない（ヒープによらない）。 -/
theorem int_isAVH (h : Heap) (n : Int) {C : String} (hC : reservedClassNames.contains C = false)
    (hi : (classAncestors "Integer").contains C = false) : isAVH h (.int n) C = false := by
  have : classAncestorsH h "Integer" = classAncestors "Integer" := by
    unfold classAncestorsH; cases h.length <;> rfl
  simp only [isAVH, hC, Bool.false_and, Bool.false_eq_true, ite_false]
  show (classAncestorsH h "Integer").contains C = false
  rw [this, hi]

/-- 引数が Integer なら、`__sr_operand` は引数をそのまま返す。 -/
theorem operand_int (x n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_operand" [.int x, .int n] c st = (.ok (.int n), st) := by
  refine table_call_pure { st with env := [("l", .int x), ("r", .int n)] } (by with_unfolding_all rfl) rfl ?_ rfl rfl
  show denote (table methods k) MoneyNumeric.«__sr_operand».body c { st with env := [("l", .int x), ("r", .int n)] } = _
  rw [MoneyNumeric.Code.«__sr_operand_eq»]
  have h1 : isAVH st.heap (.int n) "Numeric__sr_base" = false := int_isAVH _ _ (by decide) (by decide)
  have h2 : isAVH st.heap (.int x) "Numeric" = true := by rw [isAVH_reserved _ _ (by decide)]; rfl
  have e1 : Env.lookup [("l", Value.int x), ("r", .int n)] "l" = .int x := rfl
  have e2 : Env.lookup [("l", Value.int x), ("r", .int n)] "r" = .int n := rfl
  simp [MoneyNumeric.Code.«__sr_operand», RubyM.bind_run, var_run, isAM_run, andM_run, e1, e2, h1, h2]

/-- `m <=> n`（n は Integer）は、金額 `@cents` と n を Integer の `<=>` で比べる（状態は変えない）。 -/
theorem cmp_int (a : Nat) (fs : List (String × Value)) (x n : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@cents" = .int x) :
    table methods (k + 2) (methodKey "Money" "<=>") [.ref "Money" a, .int n] c st = (.ok (.int (cmpI x n)), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Money" a), ("other", .int n)] } := ⟨_, rfl⟩
  have hSe : S.env = [(selfKey, .ref "Money" a), ("other", .int n)] := by rw [hS]
  have hSh : S.heap = st.heap := by rw [hS]
  refine table_call_pure (m := ClassMember.toMethod "Money" (.defn MoneyNumeric.Money.«<=>»))
    { S with env := S.env.set "__sr_2" (.int x) } (by with_unfolding_all rfl) rfl ?_ (by rw [hS]) hSh rfl
  have hS0 : ({ st with env := (List.zip (ClassMember.toMethod "Money" (.defn MoneyNumeric.Money.«<=>»)).params
      [.ref "Money" a, .int n]) } : St) = S := by rw [hS]; rfl
  rw [hS0]
  show denote (table methods (k + 1)) MoneyNumeric.Money.«<=>».body c S = _
  rw [MoneyNumeric.Code.Money.«<=>_eq»]
  have hr : curRef S.env = some a := by rw [hSe]; simp [curRef, List.lookup, ctorKey, selfKey]
  have hi : ivar "@cents" c S = (.ok (.int x), S) := by
    show ivarO S "@cents" = _; rw [ivarO_ref hr (hSh ▸ ha), hx]
  have hm : ∀ h : Heap, isAVH h (.int n) "Money" = false := fun h => int_isAVH h n (by decide) (by decide)
  have e1 : Env.lookup (S.env.set "__sr_2" (.int x)) "other" = .int n := by rw [hSe]; rfl
  have e2 : Env.lookup (S.env.set "__sr_2" (.int x)) "__sr_2" = .int x := by rw [hSe]; rfl
  simp only [MoneyNumeric.Code.Money.«<=>», RubyM.bind_run, hi, bindO_ok, assign_run, var_run, isAM_run, e1, e2, hm,
    truthy_bool, Bool.false_eq_true, ite_false, operand_int, dispatch_cmp_prim _ (.int x) (.int n) rfl, spaceship_int, liftE_ok]

/-- 受けついだ Comparable の `m < n` と `m > n`（n は Integer）は、金額 `@cents` と n を比べる（状態は変えない）。 -/
theorem compare_int (f : String) (op : BinOp) (hop : (f = "<" ∧ op = .lt) ∨ (f = ">" ∧ op = .gt))
    (a : Nat) (fs : List (String × Value)) (x n : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@cents" = .int x) :
    table methods (k + 3) (methodKey "Money" f) [.ref "Money" a, .int n] c st =
      (.ok (.bool (if op = .lt then decide (x < n) else decide (n < x))), st) := by
  have hf : methods.find? (methodKey "Money" f) = some (cmpOpMethod "Money" f op) := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> with_unfolding_all rfl
  have hcmp : ∀ S : St, S.heap = st.heap → table methods (k + 2) (methodKey "Money" "<=>") [.ref "Money" a, .int n] c S =
      (.ok (.int (cmpI x n)), S) := fun S h => cmp_int a fs x n k c S (h ▸ ha) hx
  have hi : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
  have hp : (cmpOpMethod "Money" f op).body.hasProcRet = false := by
    simp [cmpOpMethod, cmpChkE, cmpIntE, cmpClassE, exactClassE, cmpReprE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList]
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf, hp, withHomeO, catchRetO]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp [rubym, denote, hi, hcmp, evalBinOp_lt, evalBinOp_gt, selfVal, evalSelf, liftE, List.lookup, Env.lookup, denoteArgs_cons,
    denoteArgs_nil, cmpOpMethod, cmpChkE, cmpIntE, isAM_run, Env.set, cmpA, cmpVar, selfKey, cmpI_neg, cmpI_pos,
    dispatch_ref (cls := "Money") (f := "<=>") _ _ (by simp) (by simp) (by simp)]

/-- **受けついだ `m.positive?` の仕様**: 金額 `@cents` が正のときだけ true（状態は変えない）。 -/
theorem positive_call (a : Nat) (fs : List (String × Value)) (x : Int) (k : Nat) (c : Ctx) (st : St) (hl : Loaded st.heap)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@cents" = .int x) :
    table methods (k + 4) (methodKey "Money" "positive?") [.ref "Money" a] c st = (.ok (.bool (decide (0 < x))), st) := by
  refine table_call_pure (m := ClassMember.toMethod "Money" (.defn MoneyNumeric.Numeric__sr_base.«positive?»))
    { st with env := [(selfKey, .ref "Money" a)] } (by with_unfolding_all rfl) rfl ?_ rfl rfl
  show denote (table methods (k + 3)) MoneyNumeric.Numeric__sr_base.«positive?».body c { st with env := [(selfKey, .ref "Money" a)] } = _
  rw [MoneyNumeric.Code.Numeric__sr_base.«positive?_eq»]
  have hs : selfVal c { st with env := [(selfKey, .ref "Money" a)] } =
      (.ok (.ref "Money" a), { st with env := [(selfKey, .ref "Money" a)] }) := by simp [selfVal, evalSelf, liftE, List.lookup, selfKey]
  simp only [MoneyNumeric.Code.Numeric__sr_base.«positive?», RubyM.bind_run, hs, lit_run (fits_of_le (m := c.mode) (n := 0) (by decide) (by decide)), bindO_ok]
  rw [binopM_cmp (st := { st with env := [(selfKey, .ref "Money" a)] }) _ .gt "Money" a _ ">" rfl hl.cmp (by simp) (by simp),
    compare_int ">" .gt (.inr ⟨rfl, rfl⟩) a fs x 0 k c { st with env := [(selfKey, .ref "Money" a)] } ha hx]
  simp

/-- `Money.new(x)` は、`@cents` が x のオブジェクトをヒープの末尾に置く。 -/
theorem money_new (x : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 2)) "Money" [.int x] c st =
      (.ok (.ref "Money" st.heap.length), { st with heap := st.heap ++ [.fields [("@cents", .int x)]] }) := by
  have hf : methods.find? (ctorName "Money") =
      some (MethodDef.allocFirst "Money" (ClassMember.toMethod "Money" (.defn MoneyNumeric.Money.«initialize»))) := by
    with_unfolding_all rfl
  unfold newObj
  refine (table_call (st2 := St.mk [(ctorKey, .ref "Money" st.heap.length), ("cents", .int x)] st.out
    (st.heap ++ [.fields [("@cents", .int x)]]) st.frames) hf rfl ?_).trans rfl
  have h : dispatch (table methods (k + 1)) (.obj "Money" []) "%alloc" [] c
      { st with env := [(ctorKey, .obj "Money" []), ("cents", .int x)] } =
      (.ok (.ref "Money" st.heap.length), { st with
        env := [(ctorKey, .obj "Money" []), ("cents", .int x)], heap := st.heap ++ [.fields []] }) := by
    simp [dispatch, dispatchO, allocName, allocO]
  simp only [ctorKey] at h
  simp [MethodDef.allocFirst, ClassMember.toMethod, MoneyNumeric.Money.«initialize», ctorName, methodKey, denote, rubym,
    ctorKey, selfKey, denoteArgs_nil, allocName, h, Env.set, Env.put, Env.lookup, List.lookup, var, ivarSet, ivarSetO, curRef,
    fieldsGet, St.setHeap, Env.ivarUpd]

/-- Integer の `-x`（書き換えで足した関数を通る）。 -/
theorem uminus_int (x : Int) (k : Nat) (c : Ctx) (st : St) (hm : Fits c.mode (-x)) :
    table methods (k + 1) "__sr_uminus" [.int x] c st = (.ok (.int (-x)), st) := by
  refine table_call_pure { st with env := [("r", .int x)] } (by with_unfolding_all rfl) rfl ?_ rfl rfl
  show denote (table methods k) MoneyNumeric.«__sr_uminus».body c { st with env := [("r", .int x)] } = _
  rw [MoneyNumeric.Code.«__sr_uminus_eq»]
  have h1 : isAVH st.heap (.int x) "Numeric__sr_base" = false := int_isAVH _ _ (by decide) (by decide)
  have e1 : Env.lookup [("r", Value.int x)] "r" = .int x := rfl
  simp [MoneyNumeric.Code.«__sr_uminus», RubyM.bind_run, var_run, isAM_run, e1, h1, neg, evalNeg, checkArgs_of_fits hm, liftE]

/-- 符号を反対にする `-m` は、`@cents` の符号を反対にした `Money` を作る（Spinel モードでは `-x` が 64 ビットに収まるとき）。 -/
theorem uminus_call (a : Nat) (fs : List (String × Value)) (x : Int) (k : Nat) (c : Ctx) (st : St) (hl : Loaded st.heap)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@cents" = .int x) (hm : Fits c.mode (-x)) :
    table methods (k + 4) "__sr_uminus" [.ref "Money" a] c st =
      (.ok (.ref "Money" st.heap.length), { st with heap := st.heap ++ [.fields [("@cents", .int (-x))]] }) := by
  have hop : ∀ S : St, S.heap = st.heap → table methods (k + 3) (methodKey "Money" "__sr_op_uminus") [.ref "Money" a] c S =
      (.ok (.ref "Money" st.heap.length), { S with heap := st.heap ++ [.fields [("@cents", .int (-x))]] }) := by
    intro S hS
    refine (table_call (m := ClassMember.toMethod "Money" (.defn MoneyNumeric.Money.«__sr_op_uminus»))
      (st2 := { S with env := [(selfKey, .ref "Money" a)], heap := st.heap ++ [.fields [("@cents", .int (-x))]] })
      (by with_unfolding_all rfl) rfl ?_).trans rfl
    show denote (table methods (k + 2)) MoneyNumeric.Money.«__sr_op_uminus».body c { S with env := [(selfKey, .ref "Money" a)] } = _
    rw [MoneyNumeric.Code.Money.«__sr_op_uminus_eq»]
    have hi : ivar "@cents" c { S with env := [(selfKey, .ref "Money" a)] } =
        (.ok (.int x), { S with env := [(selfKey, .ref "Money" a)] }) := by
      show ivarO { S with env := [(selfKey, .ref "Money" a)] } "@cents" = _
      rw [ivarO_ref (st := { S with env := [(selfKey, .ref "Money" a)] }) rfl (hS ▸ ha), hx]
    simp only [MoneyNumeric.Code.Money.«__sr_op_uminus», RubyM.bind_run, hi, bindO_ok, uminus_int x (k + 1) c _ hm, money_new]
    simp only [hS]
  refine (table_call (st2 := { st with env := [("r", .ref "Money" a)], heap := st.heap ++ [.fields [("@cents", .int (-x))]] })
    (by with_unfolding_all rfl) rfl ?_).trans rfl
  show denote (table methods (k + 3)) MoneyNumeric.«__sr_uminus».body c { st with env := [("r", .ref "Money" a)] } = _
  rw [MoneyNumeric.Code.«__sr_uminus_eq»]
  have h1 : isAVH st.heap (.ref "Money" a) "Numeric__sr_base" = true := hl.base
  have e1 : Env.lookup [("r", Value.ref "Money" a)] "r" = .ref "Money" a := rfl
  simp only [MoneyNumeric.Code.«__sr_uminus», RubyM.bind_run, var_run, isAM_run, e1, h1, bindO_ok, truthy_bool, ite_true,
    dispatch_ref (cls := "Money") (f := "__sr_op_uminus") _ _ (by simp) (by simp) (by simp)]
  exact hop _ rfl

/-- **受けついだ `m.abs` の仕様**: 金額 `@cents` が負なら符号を反対にした新しい `Money`、そうでなければ m そのもの
（Spinel モードでは `-x` が 64 ビットに収まるとき）。 -/
theorem abs_call (a : Nat) (fs : List (String × Value)) (x : Int) (k : Nat) (c : Ctx) (st : St) (hl : Loaded st.heap)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@cents" = .int x) (hm : Fits c.mode (-x)) :
    table methods (k + 5) (methodKey "Money" "abs") [.ref "Money" a] c st =
      if x < 0 then (.ok (.ref "Money" st.heap.length), { st with heap := st.heap ++ [.fields [("@cents", .int (-x))]] })
      else (.ok (.ref "Money" a), st) := by
  have hf : methods.find? (methodKey "Money" "abs") = some (ClassMember.toMethod "Money" (.defn MoneyNumeric.Numeric__sr_base.«abs»)) := by
    with_unfolding_all rfl
  have hs : selfVal c { st with env := [(selfKey, .ref "Money" a)] } =
      (.ok (.ref "Money" a), { st with env := [(selfKey, .ref "Money" a)] }) := by simp [selfVal, evalSelf, liftE, List.lookup, selfKey]
  have hb : denote (table methods (k + 4)) MoneyNumeric.Numeric__sr_base.«abs».body c { st with env := [(selfKey, .ref "Money" a)] } =
      if x < 0 then (.ok (.ref "Money" st.heap.length),
        { st with env := [(selfKey, .ref "Money" a)], heap := st.heap ++ [.fields [("@cents", .int (-x))]] })
      else (.ok (.ref "Money" a), { st with env := [(selfKey, .ref "Money" a)] }) := by
    rw [MoneyNumeric.Code.Numeric__sr_base.«abs_eq»]
    simp only [MoneyNumeric.Code.Numeric__sr_base.«abs», RubyM.bind_run, hs,
      lit_run (fits_of_le (m := c.mode) (n := 0) (by decide) (by decide)), bindO_ok]
    rw [binopM_cmp (st := { st with env := [(selfKey, .ref "Money" a)] }) _ .lt "Money" a _ "<" rfl hl.cmp (by simp) (by simp),
      compare_int "<" .lt (.inl ⟨rfl, rfl⟩) a fs x 0 (k + 1) c { st with env := [(selfKey, .ref "Money" a)] } ha hx]
    by_cases h : x < 0
    · simp [h, RubyM.bind_run, hs, uminus_call a fs x k c { st with env := [(selfKey, .ref "Money" a)] } hl ha hx hm]
    · simp [h, hs]
  by_cases h : x < 0
  · simp only [h, ite_true] at hb ⊢
    exact (table_call hf rfl hb).trans rfl
  · simp only [h, ite_false] at hb ⊢
    exact table_call_pure _ hf rfl hb rfl rfl

end SpinelSem.Specs.MoneyNumeric
