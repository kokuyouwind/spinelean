import SpinelSem.AseqSizeLemmas

/-!
# ArithmeticSequence でない Enumerator の `size`

docs/decisions/2026-12-07-enumerator-size.md。
-/

namespace SpinelSem

/-- `enumrPlainSizeE` の `case` のパターン（覚えたメソッドの名前）。 -/
def enumrSizePats : List (List CasePat) :=
  [[.sym "%chunk_y", .sym "%chunk_while_y", .sym "%slice_when_y", .sym "step", .sym "each_line", .sym "gsub",
      .sym "gsub!", .sym "%sio_lines", .sym "%each_enum", .sym "find", .sym "detect", .sym "find_index", .sym "take_while", .sym "drop_while",
      .sym "index", .sym "rindex", .sym "rfind", .sym "bsearch", .sym "bsearch_index"],
     [.sym "times"], [.sym "upto"],
   [.sym "downto"], [.sym "each_char"], [.sym "each_slice"], [.sym "each_cons"], [.sym "reverse_each"],
   [.sym "%lazy_y", .sym "%lazy_y2", .sym "%lazy_eager", .sym "cycle", .sym "combination", .sym "permutation",
      .sym "repeated_combination", .sym "repeated_permutation"]]

/-- `enumrPlainSizeE` の `case` の枝（最後はどれにも当たらないとき）。 -/
def enumrSizeBodies : List Expr :=
  match enumrPlainSizeE with
  | .caseWhen _ _ bs => bs
  | _ => []

theorem enumrPlainSizeE_eq : enumrPlainSizeE = .caseWhen (.ivar enumrMeth) enumrSizePats enumrSizeBodies := rfl

theorem enumrSizeBodies_length : enumrSizeBodies.length = 10 := rfl

theorem pickM_enumrSizeBodies (call : Callee) (j : Nat) (hj : j < 10) :
    pickM (denoteList call enumrSizeBodies) j = denote call (enumrSizeBodies[j]'(by rw [enumrSizeBodies_length]; exact hj)) := by
  have := pickM_denoteList_append call enumrSizeBodies [] j (by rw [enumrSizeBodies_length]; exact hj)
  simpa using this

theorem enumrSizeBodies_9 : enumrSizeBodies[9]'(by rw [enumrSizeBodies_length]; decide) = enumrRecvSizeE := rfl

/-- `size` を呼んだときに本体を評価する状態（self だけの環境）。 -/
def enumrSizeSt (a : Nat) (st : St) : St :=
  { env := [("self", .ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames }

/-- 組み込みのクラスの祖先は、ファイルで定義したクラスによらない。 -/
theorem classAncestorsH_eq_reserved (h : Heap) {c : String} (hc : reservedClassNames.contains c = true) :
    classAncestorsH h c = classAncestors c := by
  have hr : (reservedClassNames.contains c || isExcClass c) = true := by simp only [hc, Bool.true_or]
  unfold classAncestorsH; cases h.length <;> simp only [ancestorsH, hr, ite_true]

theorem classAncestorsH_array (h : Heap) : classAncestorsH h "Array" = classAncestors "Array" :=
  classAncestorsH_eq_reserved h (by decide)
theorem classAncestorsH_range (h : Heap) : classAncestorsH h "Range" = classAncestors "Range" :=
  classAncestorsH_eq_reserved h (by decide)
theorem classAncestorsH_enumerator (h : Heap) : classAncestorsH h "Enumerator" = classAncestors "Enumerator" :=
  classAncestorsH_eq_reserved h (by decide)

/-- **呼び出しの段**: ArithmeticSequence でない Enumerator の `size` は、本体 `enumrPlainSizeE` を self だけの環境で評価した値。 -/
theorem enumr_size_plain {ms : Methods} {k a : Nat} {fs : List (String × Value)} {f : String} {v : Value} {c : Ctx}
    {st S : St} (hms : NoDef ms "Enumerator#size") (hf : fieldsGet st.heap a = some fs)
    (hmeth : Env.lookup fs enumrMeth = .sym f) (hfa : f ≠ aseqName) (hu : Env.lookup fs enumrUnsized = .nil)
    (hb : denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) = (.ok v, S)) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st =
      (.ok v, { st with out := S.out, heap := S.heap }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrSize, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrSizeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrSizeE, aseqP, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hmeth, List.lookup, hfa, hu]
  simp only [enumrSizeSt] at hb
  simp [hb, catchRetO]

theorem enumr_size_arr_body {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {f : String} {xs : List Value}
    {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hsel : caseSelect c.mode (.sym f) enumrSizePats = .ok 9) (hw : arrGet st.heap w = some xs) :
    denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) = (.ok (.int xs.length), enumrSizeSt a st) := by
  rw [enumrPlainSizeE_eq]
  simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
  simp only [hsel, caseO, pickM_enumrSizeBodies _ 9 (by decide), enumrSizeBodies_9]
  simp [enumrRecvSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, hrecv, classAncestorsH_array, isAVH, isAV,
    Value.className, classAncestors, objectTail, reservedClassNames, denoteArgs_nil, dispatch_array, arraySendO, hw]

/-- **配列の Enumerator の `size`**: 配列が受け手の `each`・`map`・`select` などの Enumerator の `size` は、呼んだ時点の配列の長さ。 -/
theorem enumr_size_arr {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {f : String} {xs : List Value}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym f) (hfa : f ≠ aseqName) (hu : Env.lookup fs enumrUnsized = .nil)
    (hsel : caseSelect c.mode (.sym f) enumrSizePats = .ok 9) (hw : arrGet st.heap w = some xs) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int xs.length), st) := by
  rw [enumr_size_plain hms hf hmeth hfa hu (enumr_size_arr_body hf hrecv hmeth hsel hw)]
  simp [enumrSizeSt]

theorem enumrSizeBodies_5 : enumrSizeBodies[5]'(by rw [enumrSizeBodies_length]; decide) =
    .seq (.assign enumS enumrRecvSizeE) enumrSliceSizeE := rfl

theorem enumrSizeBodies_6 : enumrSizeBodies[6]'(by rw [enumrSizeBodies_length]; decide) =
    .seq (.assign enumS enumrRecvSizeE) enumrConsSizeE := rfl

theorem enumrSizeBodies_1 : enumrSizeBodies[1]'(by rw [enumrSizeBodies_length]; decide) =
    .ite (.binop .lt (.ivar enumrRecv) (.int 0)) (.int 0) (.ivar enumrRecv) := rfl

theorem enumrSizeBodies_0 : enumrSizeBodies[0]'(by rw [enumrSizeBodies_length]; decide) = .nil := rfl

theorem enumr_slice_size_arr_body {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {xs : List Value} {n : Int}
    {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hw : arrGet st.heap w = some xs) (hn : 0 < n)
    (f1 : Fits c.mode (n - 1)) (f2 : Fits c.mode (xs.length + (n - 1))) (f3 : Fits c.mode ((xs.length + (n - 1)).fdiv n)) :
    ∃ S, denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int ((xs.length + (n - 1)).fdiv n)), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
  have hsel : caseSelect c.mode (.sym "each_slice") enumrSizePats = .ok 5 := by cases c.mode <;> rfl
  rw [enumrPlainSizeE_eq]
  simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
  simp only [hsel, caseO, pickM_enumrSizeBodies _ 5 (by decide), enumrSizeBodies_5]
  simp [enumrRecvSizeE, enumrSliceSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, hrecv,
    harg, classAncestorsH_array, enumS, isAVH, isAV, Value.className, classAncestors, objectTail, reservedClassNames, denoteArgs_nil, dispatch_array,
    arraySendO, hw, var, assign, Env.set, evalBinOp_sub f1, evalBinOp_add f2, evalBinOp_div (Int.ne_of_gt hn) f3]

theorem enumr_cons_size_arr_body {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {xs : List Value} {n : Int}
    {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hw : arrGet st.heap w = some xs) (f1 : Fits c.mode (1 - n)) (f2 : Fits c.mode (xs.length + (1 - n))) :
    ∃ S, denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) =
      (.ok (.int (max (xs.length + (1 - n)) 0)), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
  have hsel : caseSelect c.mode (.sym "each_cons") enumrSizePats = .ok 6 := by cases c.mode <;> rfl
  rw [enumrPlainSizeE_eq]
  simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
  simp only [hsel, caseO, pickM_enumrSizeBodies _ 6 (by decide), enumrSizeBodies_6]
  simp [enumrRecvSizeE, enumrConsSizeE, denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, hrecv,
    harg, classAncestorsH_array, enumS, enumR, isAVH, isAV, Value.className, classAncestors, objectTail, reservedClassNames, denoteArgs_nil,
    dispatch_array, arraySendO, hw, var, assign, Env.set, evalBinOp_sub f1, evalBinOp_add f2, evalBinOp_lt]
  by_cases h : (xs.length : Int) + (1 - n) < 0
  · simp [h]; exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl⟩
  · simp [h]; exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl⟩

theorem enumr_times_size_body {ms : Methods} {k a : Nat} {fs : List (String × Value)} {n : Int} {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times") :
    denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) = (.ok (.int (max n 0)), enumrSizeSt a st) := by
  have hsel : caseSelect c.mode (.sym "times") enumrSizePats = .ok 1 := by cases c.mode <;> rfl
  rw [enumrPlainSizeE_eq]
  simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
  simp only [hsel, caseO, pickM_enumrSizeBodies _ 1 (by decide), enumrSizeBodies_1]
  simp [denote, rubym, ivar, ivarO, curRef, selfKey, ctorKey, List.lookup, hf, hrecv, evalBinOp_lt]
  by_cases h : n < 0
  · simp [h]; omega
  · simp [h]; omega

/-- chunk・chunk_while・slice_when・String の Range の `step` の Enumerator は大きさの関数を持たない（`size` は nil）。 -/
def enumrNilSizeNames : List String := ["%chunk_y", "%chunk_while_y", "%slice_when_y", "step"]

theorem enumr_nil_size_body {ms : Methods} {k a : Nat} {fs : List (String × Value)} {f : String} {c : Ctx} {st : St}
    (hf : fieldsGet st.heap a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f) (hfn : f ∈ enumrNilSizeNames) :
    denote (table ms (k + 1)) enumrPlainSizeE c (enumrSizeSt a st) = (.ok .nil, enumrSizeSt a st) := by
  have hsel : caseSelect c.mode (.sym f) enumrSizePats = .ok 0 := by
    simp only [enumrNilSizeNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl <;> cases c.mode <;> rfl
  rw [enumrPlainSizeE_eq]
  simp [denote, rubym, ivar, ivarO, curRef, enumrSizeSt, selfKey, ctorKey, List.lookup, hf, hmeth]
  simp only [hsel, caseO, pickM_enumrSizeBodies _ 0 (by decide), enumrSizeBodies_0]
  simp [denote, rubym]

/-! ## 呼び出しの形 -/

/-- **`each_slice(n)` の Enumerator の `size`**: 配列が受け手なら、呼んだ時点の長さ `L` を `n` で割って切り上げた数
（`(L + (n - 1)).fdiv n`）。Spinel モードでは途中の値が int64 に収まる前提。 -/
theorem enumr_slice_size_arr {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {xs : List Value} {n : Int}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hw : arrGet st.heap w = some xs) (hn : 0 < n)
    (f1 : Fits c.mode (n - 1)) (f2 : Fits c.mode (xs.length + (n - 1))) (f3 : Fits c.mode ((xs.length + (n - 1)).fdiv n))
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st =
      (.ok (.int ((xs.length + (n - 1)).fdiv n)), st) := by
  obtain ⟨S, hb, ho, hh⟩ := enumr_slice_size_arr_body (ms := ms) (k := k) hf hrecv hmeth harg hw hn f1 f2 f3
  rw [enumr_size_plain hms hf hmeth (by decide) hu hb, ho, hh]

/-- **`each_cons(n)` の Enumerator の `size`**: 配列が受け手なら、呼んだ時点の長さ `L` から `L + 1 - n` を 0 で押さえた数。 -/
theorem enumr_cons_size_arr {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {xs : List Value} {n : Int}
    {c : Ctx} {st : St} (hms : NoDef ms "Enumerator#size")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hw : arrGet st.heap w = some xs) (f1 : Fits c.mode (1 - n)) (f2 : Fits c.mode (xs.length + (1 - n)))
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int (max (xs.length + (1 - n)) 0)), st) := by
  obtain ⟨S, hb, ho, hh⟩ := enumr_cons_size_arr_body (ms := ms) (k := k) hf hrecv hmeth harg hw f1 f2
  rw [enumr_size_plain hms hf hmeth (by decide) hu hb, ho, hh]

/-- **`n.times` の Enumerator の `size`**: 負なら 0、ほかは `n`（`int_dotimes_size`）。 -/
theorem enumr_times_size {ms : Methods} {k a : Nat} {fs : List (String × Value)} {n : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#size") (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times")
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok (.int (max n 0)), st) := by
  rw [enumr_size_plain hms hf hmeth (by decide) hu (enumr_times_size_body hf hrecv hmeth)]
  simp [enumrSizeSt]

/-- **chunk 系と String の Range の `step` の Enumerator の `size` は nil。** -/
theorem enumr_nil_size {ms : Methods} {k a : Nat} {fs : List (String × Value)} {f : String} {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#size") (hf : fieldsGet st.heap a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hfn : f ∈ enumrNilSizeNames)
    (hu : Env.lookup fs enumrUnsized = .nil) :
    table ms (k + 2) "Enumerator#size" [.ref "Enumerator" a] c st = (.ok .nil, st) := by
  have hfa : f ≠ aseqName := by
    simp only [enumrNilSizeNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl <;> decide
  rw [enumr_size_plain hms hf hmeth hfa hu (enumr_nil_size_body hf hmeth hfn)]
  simp [enumrSizeSt]

/-! ## ブロックなしの `each_slice`・`each_cons` が作る Enumerator -/
theorem builtinEnumTarget_arrEachSlice : ∃ E, builtinEnumTarget? "Array#each_slice" =
    some (enumMethod "Array" "each_slice" [cmpA] [] (enumSizeArgE "each_slice" "invalid slice size"
      (.ite .blockGiven E (enumrNewE "each_slice" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩
theorem builtinEnumTarget_arrEachCons : ∃ E, builtinEnumTarget? "Array#each_cons" =
    some (enumMethod "Array" "each_cons" [cmpA] [] (enumSizeArgE "each_cons" "invalid size"
      (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- **ブロックなしの `xs.each_slice(n)`・`xs.each_cons(n)`**（`0 < n < 2^62`）は、ヒープの末尾に、そのメソッドと `n` を覚えた
Enumerator を作る。 -/
theorem arr_size_arg_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {f msg : String} {E : Expr} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms (methodKey "Array" f))
    (ht : builtinEnumTarget? (methodKey "Array" f) =
      some (enumMethod "Array" f [cmpA] [] (enumSizeArgE f msg (.ite .blockGiven E (enumrNewE f (.var cmpA)))), false))
    (hE : E.hasProcRet = false) (hn : 0 < n) (hn' : n < 2 ^ 62) (hf : f ∈ ["each_slice", "each_cons"]) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) f [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym f ∧ Env.lookup fs enumrArg = .int n ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (enumSizeArgE f msg (.ite .blockGiven E (enumrNewE f (.var cmpA)))).hasProcRet = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp [dispatch, dispatchO, show enumFallback "Array" "each_slice" false = true from by decide,
    show enumFallback "Array" "each_cons" false = true from by decide] <;>
  rw [table_succ] <;>
  simp [invokeO, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod] <;>
  simp only [hpr, withHomeO_false] <;>
  simp [hlt, hle, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup] <;>
  simp only [table_succ] <;>
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM] <;>
  (have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
   simp only [hpr2, withHomeO_false]) <;>
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, enumrUnsized, Env.lookup, catchRetO]

/-- `arr_each_slice_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem arr_each_slice_enumr_sized {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Array#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_arrEachSlice
  exact arr_size_arg_enumr hms hr ht hE hn hn' (by simp)

theorem arr_each_slice_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Array#each_slice") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_slice" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym "each_slice" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨fs, h0, h1, h2, h3, h4, -⟩ := arr_each_slice_enumr_sized hms hr hn hn'
  exact ⟨fs, h0, h1, h2, h3, h4⟩

/-- `arr_each_cons_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem arr_each_cons_enumr_sized {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Array#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n ∧ Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_arrEachCons
  exact arr_size_arg_enumr hms hr ht hE hn hn' (by simp)

theorem arr_each_cons_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Array#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨fs, h0, h1, h2, h3, h4, -⟩ := arr_each_cons_enumr_sized hms hr hn hn'
  exact ⟨fs, h0, h1, h2, h3, h4⟩

end SpinelSem
