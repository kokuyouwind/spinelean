import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FeeTotal
import SpinelSem.ExcLemmas
import SpinelSem.RestLemmas

/-!
# tests/programs/fee_total.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FeeTotal.Code.<メソッド名>`）と、
それが評価器と一致すること（`FeeTotal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FeeTotal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FeeTotal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fee_total.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FeeTotal.program =
      { stdout := "350\n70\n7\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 数の演算子が呼ぶ coerce

`price + fee` は、price が整数で fee が `Sen` のとき、Ruby の `Integer#+` が `fee.coerce(price)` を呼び、返った `[Sen(price * 100), fee]` で
足し算をやり直す。読む前の書き換え（`harness/source_rewrite_coerce.rb`、docs/decisions/2026-12-24-implicit-conversions-2.md）は、これを関数
`__sr_num_plus` に書き出す。円と銭の足し算が、すべての整数で銭の足し算になることを示す。

前提: Spinel モードでは、途中の値が int64 に収まる（`Fits`）。
-/

/-- 定義が全部すんだ後のメソッド表（後に定義したものが先頭）。 -/
def methods : Methods :=
  [FeeTotal.«total», FeeTotal.«__sr_plus»] ++ FeeTotal.«Sen».toMethods ++ [FeeTotal.«__sr_num_plus», FeeTotal.«__sr_num_pair», FeeTotal.«__sr_num_own?»]

/-- 銭の額 n の値。 -/
def sen (n : Int) : Value := .obj "Sen" [("@count", .int n)]

/-- `Sen` のオブジェクトの `is_a?(Sen)` は true。 -/
theorem sen_isA (H : Heap) (b : Int) : isAVH H (sen b) "Sen" = true := by
  have hr : reservedClassNames.contains "Sen" = false := by decide +kernel
  have he : isExcClass "Sen" = false := by decide +kernel
  have hc : (classAncestors "Sen") = "Sen" :: (classAncestors "Sen").tail := by decide +kernel
  have h : ∀ n, ∃ r, ancestorsH H n "Sen" = "Sen" :: r := by
    intro n
    cases n with
    | zero => exact ⟨_, hc⟩
    | succ n =>
      simp only [ancestorsH, hr, he, Bool.or_self, Bool.false_eq_true, ite_false]
      split <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | (rw [hc]; exact ⟨_, rfl⟩)
  obtain ⟨r, h⟩ := h H.length
  simp only [isAVH, sen, classAncestorsH, Value.className, h, hr, Bool.false_and, Bool.false_eq_true, ite_false]
  simp

/-- 整数の `is_a?(Sen)` は false。 -/
theorem int_isA (H : Heap) (a : Int) : isAVH H (.int a) "Sen" = false := by
  have ha : reservedClassNames.contains "Sen" = false := by decide +kernel
  have hr : reservedClassNames.contains "Integer" = true := by decide +kernel
  have hc : (classAncestors "Integer").contains "Sen" = false := by decide +kernel
  have h : ∀ n, ancestorsH H n "Integer" = classAncestors "Integer" := by
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [ancestorsH, hr, Bool.true_or, ite_true]
  simp only [isAVH, ha, classAncestorsH, Value.className, h, hc, Bool.false_and, Bool.false_eq_true, ite_false]

/-- `Sen` のオブジェクトは、組み込みの数のどれでもない。 -/
theorem sen_num (b : Int) : isAV (sen b) "Integer" = false ∧ isAV (sen b) "Float" = false ∧
    isAV (sen b) "Rational" = false ∧ isAV (sen b) "Complex" = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [isAV, sen, Value.className]; decide +kernel)

/-- 上と同じことを、ヒープも見る `isAVH` で。 -/
theorem sen_numH (H : Heap) (b : Int) : isAVH H (sen b) "Integer" = false ∧ isAVH H (sen b) "Float" = false ∧
    isAVH H (sen b) "Rational" = false ∧ isAVH H (sen b) "Complex" = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [isAVH_reserved _ _ (by decide +kernel)]; simp only [sen_num])

section
variable (k : Nat) (c : Ctx) (st : St)

/-- `Sen.new(n)` -/
theorem new_sen (n : Int) : newObj (table methods (k + 1)) "Sen" [.int n] c st = (.ok (sen n), st) := by
  refine newObj_of_body' (m := FeeTotal.Sen.«initialize») rfl rfl rfl ⟨_, _, rfl, ?_, rfl, rfl⟩ rfl
  simp [rubym, ctorKey, FeeTotal.Sen.«initialize», Env.put]

/-- `Sen` のオブジェクトは `coerce` に答える。 -/
theorem respond_sen (b : Int) (hk : hashObjKeyOk st.heap "Sen" = true) :
    dispatch (table methods (k + 1)) (sen b) "respond_to?" [.sym "__sr_coerce"] c st = (.ok (.bool true), st) := by
  change table methods (k + 1) (methodKey "Sen" "respond_to?") [sen b, .sym "__sr_coerce"] c st = _
  have hp : objIntrospect methods (methodKey "Sen" "respond_to?") [sen b, .sym "__sr_coerce"] st = some (.inl (.ok (.bool true), st)) := by
    have hd : methodKey "Sen" "respond_to?" ≠ methodKey "Sen" digOn := by decide +kernel
    have hf : (methods.find? (methodKey "Sen" "__sr_coerce")).isSome = true := by kernel_rfl
    simp [objIntrospect, sen, Value.className, hk, hf, hd]
  have hn : notTaken methods (methodKey "Sen" "respond_to?") = true := by kernel_rfl
  simp only [notTaken, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨hs, hb⟩, ha⟩, he⟩ := hn
  have hc : methodKey "Sen" "respond_to?" ≠ procCallName := by decide +kernel
  rw [table_succ]
  simp only [invokeO, hs, hb, ha, hc, ↓reduceIte, he, sen, worldHook?_none_obj] at hp ⊢
  simp only [hp]

/-- `Sen` の値は、数でなく、`coerce` を持つ。 -/
theorem own_sen (b : Int) (hk : hashObjKeyOk st.heap "Sen" = true) :
    table methods (k + 2) "__sr_num_own?" [sen b] c st = (.ok (.bool true), st) := by
  refine table_call_pure { st with env := [("a", sen b)] } (m := FeeTotal.«__sr_num_own?») rfl rfl ?_ rfl rfl
  rw [FeeTotal.Code.«__sr_num_own?_eq»]
  have hr := respond_sen k c { st with env := [("a", sen b)] } b hk
  simp [FeeTotal.Code.«__sr_num_own?», FeeTotal.«__sr_num_own?», rubym, isAM_run, sen_num, sen_numH, hr, Env.lookup, List.lookup, Value.truthy]

/-- 整数どうしの `__sr_plus` は、組み込みの足し算。 -/
theorem plus_int {a b : Int} (h : Fits c.mode (a + b)) :
    table methods (k + 1) "__sr_plus" [.int a, .int b] c st = (.ok (.int (a + b)), st) := by
  refine table_call_pure { st with env := [("r", .int a), ("a", .int b)] } (m := FeeTotal.«__sr_plus») rfl rfl ?_ rfl rfl
  rw [FeeTotal.Code.«__sr_plus_eq»]
  simp [FeeTotal.Code.«__sr_plus», FeeTotal.«__sr_plus», rubym, isAM_run, int_isA, Env.lookup, List.lookup, Value.truthy, binopM_int, evalBinOp_add h]

/-- 銭どうしの足し算（`Sen#+`）。 -/
theorem plus_sen {a b : Int} (h : Fits c.mode (a + b)) :
    table methods (k + 3) "__sr_plus" [sen a, sen b] c st = (.ok (sen (a + b)), st) := by
  refine table_call_pure { st with env := [("r", sen a), ("a", sen b)] } (m := FeeTotal.«__sr_plus») rfl rfl ?_ rfl rfl
  have hp : ∀ st : St, dispatch (table methods (k + 2)) (sen a) "__sr_op_plus" [sen b] c st = (.ok (sen (a + b)), st) := by
    intro st
    change table methods (k + 2) "Sen#__sr_op_plus" [sen a, sen b] c st = _
    refine table_call_pure { st with env := [(selfKey, sen a), ("other", sen b)] }
      (m := ClassMember.toMethod "Sen" (.defn FeeTotal.Sen.«__sr_op_plus»)) rfl rfl ?_ rfl rfl
    change denote _ FeeTotal.Sen.«__sr_op_plus».body c _ = _
    rw [FeeTotal.Code.Sen.«__sr_op_plus_eq»]
    change bindO (table methods (k + 1) "__sr_plus" [.int a, .int b] c { st with env := [(selfKey, sen a), ("other", sen b)] })
      (fun v => newObj (table methods (k + 1)) "Sen" [v] c) = _
    rw [plus_int k c _ h]
    exact new_sen k c _ (a + b)
  rw [FeeTotal.Code.«__sr_plus_eq»]
  simp [FeeTotal.Code.«__sr_plus», FeeTotal.«__sr_plus», rubym, isAM_run, sen_isA, Env.lookup, List.lookup, Value.truthy, hp]

/-- `fee.coerce(price)` は、銭に直した price と、fee 自身の組。 -/
theorem coerce_sen {y b : Int} (h : Fits c.mode (y * 100)) :
    dispatch (table methods (k + 2)) (sen b) "__sr_coerce" [.int y] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [sen (y * 100), sen b]] }) := by
  change table methods (k + 2) "Sen#__sr_coerce" [sen b, .int y] c st = _
  refine (table_call (st2 := { st with env := [(selfKey, sen b), ("yen", .int y)], heap := st.heap ++ [.arr [sen (y * 100), sen b]] })
    (m := ClassMember.toMethod "Sen" (.defn FeeTotal.Sen.«__sr_coerce»)) rfl rfl ?_).trans rfl
  change denote _ FeeTotal.Sen.«__sr_coerce».body c { st with env := [(selfKey, sen b), ("yen", .int y)] } = _
  rw [FeeTotal.Code.Sen.«__sr_coerce_eq»]
  simp [FeeTotal.Code.Sen.«__sr_coerce», rubym, selfKey, selfVal, evalSelf, Env.lookup, List.lookup, binopM_int, evalBinOp_mul h, new_sen, arrLit, allocO, liftE]

/-- 変換した組は、2つの要素の配列なのでそのまま返る。 -/
theorem pair_sen {y b : Int} (h : Fits c.mode (y * 100)) :
    table methods (k + 3) "__sr_num_pair" [sen b, .int y] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [sen (y * 100), sen b]] }) := by
  refine (table_call (st2 := { st with env := [("p", .ref "Array" st.heap.length), ("a", sen b), ("r", .int y)], heap := st.heap ++ [.arr [sen (y * 100), sen b]] })
    (m := FeeTotal.«__sr_num_pair») rfl rfl ?_).trans rfl
  rw [FeeTotal.Code.«__sr_num_pair_eq»]
  have hc : ∀ st : St, _ := fun st => coerce_sen k c st (y := y) (b := b) h
  have hg : arrGet (st.heap ++ [.arr [sen (y * 100), sen b]]) st.heap.length = some [sen (y * 100), sen b] := by simp [arrGet]
  have ha : ∀ H n, isAVH H (.ref "Array" n) "Array" = true := fun H n => by
    rw [isAVH_reserved _ _ (by decide +kernel)]; simp only [isAV, Value.className]; decide +kernel
  simp [FeeTotal.Code.«__sr_num_pair», FeeTotal.«__sr_num_pair», rubym, isAM_run, Env.lookup, Env.set, List.lookup, hc, ha, dispatch_array, arraySendO, hg, Value.truthy, binopM_int, evalBinOp, intBinOp, liftE]

/-- 銭どうしは、変換せずに `Sen#+` を呼ぶ。 -/
theorem num_plus_sen {a b : Int} (h : Fits c.mode (a + b)) :
    table methods (k + 4) "__sr_num_plus" [sen a, sen b] c st = (.ok (sen (a + b)), st) := by
  refine (table_call_ret (st2 := { st with env := [("r", sen a), ("a", sen b)] }) (m := FeeTotal.«__sr_num_plus») rfl rfl ?_).trans rfl
  rw [FeeTotal.Code.«__sr_num_plus_eq»]
  have hp : ∀ st : St, _ := fun st => plus_sen k c st h
  simp [FeeTotal.Code.«__sr_num_plus», FeeTotal.«__sr_num_plus», rubym, isAM_run, sen_num, sen_numH, Env.lookup, List.lookup, Value.truthy, hp, returnM]
  rfl

/-- **円 + 銭**: `total(y, Sen.new(b))` は、すべての整数で `Sen.new(100 * y + b)`。`coerce` が作る組（配列）がヒープに1つ増えるだけで、
出力も、前からあるオブジェクトも変えない。前提 `hk` は、`Sen` が組み込みのクラスを継承していないこと（このファイルのとおり）。 -/
theorem total_yen {y b : Int} (hk : hashObjKeyOk st.heap "Sen" = true) (hy : Fits c.mode (y * 100)) (h : Fits c.mode (y * 100 + b)) :
    table methods (k + 6) "total" [.int y, sen b] c st =
      (.ok (sen (100 * y + b)), { st with heap := st.heap ++ [.arr [sen (y * 100), sen b]] }) := by
  have hn : table methods (k + 5) "__sr_num_plus" [.int y, sen b] c { st with env := [("price", .int y), ("fee", sen b)] } =
      (.ok (sen (y * 100 + b)), { st with env := [("price", .int y), ("fee", sen b)], heap := st.heap ++ [.arr [sen (y * 100), sen b]] }) := by
    refine (table_call (st2 := { st with env := [("p", .ref "Array" st.heap.length), ("r", .int y), ("a", sen b)], heap := st.heap ++ [.arr [sen (y * 100), sen b]] })
      (m := FeeTotal.«__sr_num_plus») rfl rfl ?_).trans rfl
    rw [FeeTotal.Code.«__sr_num_plus_eq»]
    have ho := own_sen (k + 2) c { st with env := [("r", .int y), ("a", sen b)] } b hk
    have hp := pair_sen (k + 1) c { st with env := [("r", .int y), ("a", sen b)] } (b := b) hy
    simp only [Nat.add_assoc, Nat.reduceAdd] at ho hp
    have hs : ∀ st : St, _ := fun st => num_plus_sen k c st h
    have hg : arrGet (st.heap ++ [.arr [sen (y * 100), sen b]]) st.heap.length = some [sen (y * 100), sen b] := by simp [arrGet]
    simp [FeeTotal.Code.«__sr_num_plus», FeeTotal.«__sr_num_plus», rubym, isAM_run, Env.lookup, Env.set, List.lookup, Value.truthy, ho, hp, dispatch_array, arraySendO, arrIndex, normIndex, hg, hs]
  refine (table_call (st2 := { st with env := [("price", .int y), ("fee", sen b)], heap := st.heap ++ [.arr [sen (y * 100), sen b]] })
    (m := FeeTotal.«total») rfl rfl ?_).trans rfl
  rw [FeeTotal.Code.«total_eq», Int.mul_comm 100 y]
  simp [FeeTotal.Code.«total», FeeTotal.«total», rubym, Env.lookup, List.lookup, hn]

/-- **銭 + 銭**: どちらも `Sen` なら `coerce` を呼ばずに、銭の額を足す。 -/
theorem total_sen {a b : Int} (h : Fits c.mode (a + b)) :
    table methods (k + 5) "total" [sen a, sen b] c st = (.ok (sen (a + b)), st) :=
  table_call_pure { st with env := [("price", sen a), ("fee", sen b)] } (m := FeeTotal.«total») rfl rfl (by
    rw [FeeTotal.Code.«total_eq»]; simp [FeeTotal.Code.«total», FeeTotal.«total», rubym, Env.lookup, List.lookup, num_plus_sen k c _ h]) rfl rfl

end

end SpinelSem.Specs.FeeTotal
