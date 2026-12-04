import SpinelSem.NumMixLemmas
import SpinelSem.BuiltinEnumLemmas

/-!
# 段階52: Enumerator#next と loop の一般の仕様

docs/decisions/2026-12-03-enumerator-next-spec.md。段階51 で入れた外部イテレータ（`next` は `%each_pack` を最初から回し直して
`@%pos` 番目で `break` する）について、組み込みの配列の `each` の Enumerator の一般の仕様を示す。

- `arr_each_enumr`: ブロックなしの `xs.each` は、ヒープの末尾に位置 0 の Enumerator を作る
- `arr_enum_pack_stops`: Enumerator の `%each_pack` は、覚えた配列の `each` と同じに要素を順にブロックへ渡す（途中で止まる形）。
  Enumerator のメソッドの呼び出しを2段（`next` → `%each_pack` → 配列の `each`）たどるための補題
- `arr_enum_next`: 位置 `i` が配列の長さより小さければ、`next` は `ys[i]` を返し、位置を `i + 1` に進める（ほかの番地は変えない）
- `arr_enum_next_end`: 位置が配列の長さ以上なら、`next` は StopIteration
- `loop_stops`: `loop do ... end`（値を使わない位置）は、本体が不変条件を進めるか StopIteration で止まるなら、nil を返して止まる

`Enumerator#peek`・`rewind`、配列以外（Range・Integer・String）の Enumerator、`with_index` などで重ねた Enumerator、
値を使う位置の `loop`（`%loop_v`）の一般の仕様はまだない。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-- 段階56: `result` つきの StopIteration を起こす内部のメソッド。 -/
theorem evalSend_stop_iteration (mode : IntMode) (m : String) (r : Value) :
    evalSend mode (.str m) "%stop_iteration" [r] = .error (.exc "StopIteration" m r) := by
  simp [evalSend, evalSendMore]

theorem primSendO_stop_iteration (mode : IntMode) (inv : String → List Value → St → Outcome Value) (m : String) (r : Value)
    (st : St) : primSendO mode inv (.str m) "%stop_iteration" [r] st = (.error (.exc "StopIteration" m r), st) := by
  have hb : isBuiltinMethod "String" "%stop_iteration" = true := by decide
  simp [primSendO, Value.className, hb, evalSend_stop_iteration, liftE]

theorem dispatchO_stop_iteration (mode : IntMode) (inv : String → List Value → St → Outcome Value) (m : String) (r : Value)
    (st : St) : dispatchO mode inv (.str m) "%stop_iteration" [r] st = (.error (.exc "StopIteration" m r), st) := by
  have hb : isBuiltinMethod "String" "%stop_iteration" = true := by decide
  simp [dispatchO, primSendO, Value.className, hb, evalSend_stop_iteration, liftE]

/-- 段階56: 例外のオブジェクトの `%result`（値を使う位置の `loop` が使う）。 -/
theorem evalSend_exc_result (mode : IntMode) (c m : String) (r : Value) :
    evalSend mode (.exc c m r) "%result" [] = .ok r := by
  simp [evalSend, evalSendMore]

theorem dispatchO_exc_result (mode : IntMode) (inv : String → List Value → St → Outcome Value) (c m : String) (r : Value)
    (st : St) : dispatchO mode inv (.exc c m r) "%result" [] st = (.ok r, st) := by
  simp [dispatchO, primSendO, evalSend_exc_result, liftE]

/-- Enumerator の外部イテレータが内部で呼ぶ名前（メソッド表にあると、組み込みの本体より先に見つかる）。 -/
def enumrNextNames : List String :=
  ["Enumerator#next", "Enumerator#peek", "Enumerator#%next_ok", "Enumerator#%each_pack&", "Enumerator#%each_pack",
   "Array#each", "Enumerator#initialize"]

/-- メソッド表 `ms` が、`enumrNextNames` の名前を定義していない（ファイルで `class Enumerator` を開いていない）。具体的な表なら `rfl` で示せる。 -/
def EnumrFree (ms : Methods) : Prop :=
  ∀ f ∈ enumrNextNames, ms.find? f = none ∧ blockTarget? ms f = none ∧ procArgTarget? ms f = none

/-- 番地 `a` の Enumerator が、番地 `b` の配列の `each` を覚え、次に返す位置が `i`（`peek` で覚えた値も、終わった印もない）。
作ったばかりの Enumerator は位置がまだない（nil）ので、`i = 0` なら nil でもよい。 -/
def ArrEnumAt (h : Heap) (a b i : Nat) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧ Env.lookup fs enumrMeth = .sym "each" ∧
    (Env.lookup fs enumrPos = .int i ∨ (i = 0 ∧ Env.lookup fs enumrPos = .nil)) ∧
    (Env.lookup fs enumrDone).truthy = false ∧ (Env.lookup fs enumrHasPeek).truthy = false

theorem builtinEnumTarget_next :
    builtinEnumTarget? "Enumerator#next" = some (enumMethod "Enumerator" "next" [] [] enumrNextE, false) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_pack :
    builtinEnumTarget? "Enumerator#%each_pack&" = some (enumMethod "Enumerator" "%each_pack" [] [] (enumrEachE true), true) := by
  with_unfolding_all rfl

/-- **Enumerator の `%each_pack`**（ブロックつき）: 配列の `each` の Enumerator なら、配列の要素を順にブロック `y` に渡す。
ブロックが不変条件 `J i` を `J (i + 1)` に進めるなら正常に終わり、`break`（`brkOut`）で抜けるならその失敗で終わる。 -/
theorem arr_enum_pack_stops_v {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx}
    (hms : EnumrFree ms) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (hi : i < ys.length) s, J i s → s.heap = st.heap →
      (∃ v' s', y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [ys[i]] s = (.error (.brkOut d w), s') ∧ Q (.brkOut d w) s')) :
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((r = .ok (.ref "Array" b) ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, enumrKinds, enumrCallE, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each") ([CasePat.sym "each"] :: List.map (fun k => [CasePat.sym k.fst]) (enumrKinds.tail)) = .ok 0 := by
    cases c.mode <;> rfl
  simp only [enumrKinds, List.map, List.tail] at hcs
  simp only [caseM, hcs, caseO, denoteList, pickM]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ s.heap = st.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ hJ1 hhs with ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, hQ⟩
    · left
      refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, by simp [hh1, hhs], rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, _, ?_, d, w, rfl, hQ⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  rcases each_arr_stops (mode := c.mode) (bound := c.fuel) (st := { env := P0, out := st.out, heap := st.heap, frames := st.frames })
      I Q' (fun i s hs => by rw [hs.2.1]; exact ha) hstep hfuel (show I 0 _ from ⟨hJ 0 st P0 h0, rfl, rfl⟩) with
    ⟨s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok (.ref "Array" b), { s' with env := st.env }, ?_, .inl ⟨rfl, rfl, hh', ?_⟩⟩
    · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [h]; rfl
    · exact hJ _ _ _ hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
        | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
    rw [h]; rfl

/-- **Enumerator の `%each_pack`**（ブロックつき。段階52 の形）: `arr_enum_pack_stops_v` の、回りきったときの値を書かない形。 -/
theorem arr_enum_pack_stops {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx}
    (hms : EnumrFree ms) (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (hi : i < ys.length) s, J i s → s.heap = st.heap →
      (∃ v' s', y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [ys[i]] s = (.error (.brkOut d w), s') ∧ Q (.brkOut d w) s')) :
    ∃ r s', table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨r, s', h, hc⟩ := arr_enum_pack_stops_v (k := k) hms y st J Q hf hrecv hmeth ha hfuel hJ h0 hy
  refine ⟨r, s', h, ?_⟩
  rcases hc with ⟨hr, he, hh, hJn⟩ | hq
  · exact .inl ⟨_, hr, he, hh, hJn⟩
  · exact .inr hq

theorem builtinEnumTarget_nextOk :
    builtinEnumTarget? "Enumerator#%next_ok" = some (enumMethod "Enumerator" "%next_ok" [] [] enumrNextOkE, false) := by
  with_unfolding_all rfl

/-- 配列の `each` の Enumerator の `%next_ok`（`next` を意味論で扱えるかの検査）は nil を返し、状態を変えない。 -/
theorem arr_enum_nextOk {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") :
    table ms (k + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st = (.ok .nil, st) := by
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, hmeth, List.lookup, isAM, isAVH,
    caseM, caseO, caseSelect, denoteList, pickM]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Hash" ∈ reservedClassNames) = True := by simp; decide
  have r3 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Array" b) "Enumerator" = false := by rfl
  have i2 : isAV (Value.ref "Array" b) "Hash" = false := by rfl
  have i3 : isAV (Value.ref "Array" b) "Array" = true := by rfl
  have pm : patsMatch c.mode (Value.sym "each") [CasePat.sym "each_slice", CasePat.sym "each_cons"] = .ok false := by
    cases c.mode <;> rfl
  simp [r1, r2, r3, i1, i2, i3, pm, Except.map, pickM]
  done

theorem lookup_set_ite (env : Env) (x y : String) (v : Value) :
    List.lookup y (env.set x v) = if y = x then some v else List.lookup y env := by
  by_cases h : y = x
  · subst h; simp [lookup_set_self]
  · simp [h, lookup_set_ne _ _ h]

theorem lookup_filter_ite (env : Env) (x y : String) :
    List.lookup y (env.filter (·.1 != x)) = if y = x then none else List.lookup y env := by
  by_cases h : y = x
  · subst h; simp [lookup_filter_self]
  · simp [h, lookup_filter_ne _ h]

theorem env_lookup_eq (env : Env) (x : String) : env.lookup x = (List.lookup x env).getD .nil := by
  cases h : List.lookup x env <;> simp [Env.lookup, h]

/-- 段階56: 変数を1つ消した環境での参照。 -/
theorem lookup_filter1 (E : Env) (k y : String) :
    List.lookup y (List.filter (fun x => x.fst != k) E) = if y = k then none else List.lookup y E :=
  lookup_filter_ite E k y

/-- 段階56: 変数を2つ消した環境での参照。 -/
theorem lookup_filter2 (E : Env) (k1 k2 y : String) :
    List.lookup y (List.filter (fun a => a.fst != k1 && a.fst != k2) E) =
      if y = k1 ∨ y = k2 then none else List.lookup y E := by
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨x, v⟩ := p
    rw [List.filter_cons]
    by_cases hx1 : x = k1
    · subst hx1
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, ih]
      by_cases hy : y = x
      · simp [hy, List.lookup]
      · have hy' : (y == x) = false := by simp [hy]
        simp [hy, hy', List.lookup]
    · by_cases hx2 : x = k2
      · subst hx2
        simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false, ih]
        by_cases hy : y = x
        · simp [hy, List.lookup]
        · have hy' : (y == x) = false := by simp [hy]
          simp [hy, hy', List.lookup]
      · have : (x != k1 && x != k2) = true := by simp [hx1, hx2]
        rw [ite_eq_left_iff.mpr (fun h => absurd this h)] <;> try rfl
        by_cases hy : y = x
        · subst hy; simp [List.lookup, hx1, hx2]
        · have hy' : (y == x) = false := by simp [hy]
          simp only [List.lookup, hy', ih]

theorem env_lookup_filter1 (E : Env) (k y : String) :
    Env.lookup (List.filter (fun x => x.fst != k) E) y = if y = k then .nil else Env.lookup E y := by
  rw [env_lookup_eq, lookup_filter1, env_lookup_eq]; split <;> rfl

theorem env_lookup_filter2 (E : Env) (k1 k2 y : String) :
    Env.lookup (List.filter (fun a => a.fst != k1 && a.fst != k2) E) y = if y = k1 ∨ y = k2 then .nil else Env.lookup E y := by
  rw [env_lookup_eq, lookup_filter2, env_lookup_eq]; split <;> rfl

theorem env_lookup_set_ite (env : Env) (x y : String) (v : Value) :
    (env.set x v).lookup y = if y = x then v else env.lookup y := by
  by_cases h : y = x
  · subst h; simp [Env.lookup_set_self]
  · simp [h, Env.lookup_set_of_ne _ _ h]

/-- ブロックつきの呼び出しで、レシーバがヒープの（配列・Hash・Proc でない）オブジェクトなら、呼び出し元の変数を積んでメソッドを呼ぶ。 -/
theorem sendBlock_ref (call : Callee) {cls : String} (a : Nat) {f : String} (hc : (cls = "Array") = False)
    (hh : (cls = "Hash") = False) (hf : (f = "initialize") = False) (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.ref cls a) f vs blk c st =
      callBlockO (call (blockName (methodKey cls f)) (.ref cls a :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, hc, hh, hf]

/-- `next` が回し直すときのブロックの本体（`enumrFetchE` の中）。段階56 から、止めないときは nil を返す。 -/
def enumrScanBody : Expr :=
  .ite (.binop .eq (.var enumI) (.var enumrK))
    (.seq (.assign enumR (.var enumX)) (.seq (.assign enumF (.bool true)) (.brk .nil)))
    (.seq (.assign enumI (.binop .add (.var enumI) (.int 1))) .nil)

/-- `next` の中心: `%each_pack` を回し直し、`i` 番目の値で止まる。止まったあとの変数 `%r` が `ys[i]`、`%f` が true。 -/
theorem arr_enum_scan {ms : Methods} {k a b i : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet st.heap b = some ys) (hi : i < ys.length)
    (hfuel : ys.length < c.fuel) (hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int)) :
    ∃ E, sendBlock (table ms (k + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok .nil, { env := E, out := st.out, heap := st.heap, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some ys[i] ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ i ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧
    ∃ E, s.frames = E :: st.frames ∧ List.lookup enumF E = some (.bool true) ∧ List.lookup enumR E = some ys[i] ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none
  obtain ⟨r, s', hcall, hcase⟩ := arr_enum_pack_stops (k := k) hms Y S1 J Q hf hrecv hmeth ha hfuel
    (fun j s e h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ hsh
    subst hY
    rw [yieldBlkO_cons hsf]
    simp only [enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, selfKey, ctorKey] at hI hK hF hS hC hX hYv hCv
    have hfj : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
    by_cases hji' : j = i
    · subst hji'
      right
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO, breakM, RubyM.throw]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumR, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC]
    · left
      simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
        enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO, hji', lit_run (hfits 1 (by omega)),
        evalBinOp_add hfj]
      have hne : ¬ ((j : Int) = i) := by omega
      simp only [hne, ite_false, retToO, handleO, excO]
      refine ⟨_, _, rfl, rfl, rfl, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hX, hYv, hCv, enumF, enumR, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
        simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
      done)
  rcases hcase with ⟨v', rfl, -, -, hJn⟩ | ⟨e, rfl, he, hsh, hso, E, hsf, hF, hR, hS, hC⟩
  · exact absurd hJn.1 (by omega)
  · subst he
    refine ⟨E, ?_, hF, hR, hS, hC⟩
    have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
        { c with blk := some Y } S1 = (.error (.brkOut st.frames.length .nil), s') := hcall
    simp only [callBlockO]
    rw [hcall']
    simp [popFrameO, hsf, hsh, hso]

/-- `next` の中心（最後まで回った形）: 位置 `i` が長さ以上なら、`%each_pack` は止まらずに回りきり、`%f` は false のまま。 -/
theorem arr_enum_scan_end {ms : Methods} {k a b i : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet st.heap b = some ys) (hi : ys.length ≤ i)
    (hfuel : ys.length < c.fuel) (hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int)) :
    ∃ E, sendBlock (table ms (k + 2)) (.ref "Enumerator" a) "%each_pack" []
        (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) enumrScanBody)) c
        { env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)],
          out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Array" b), { env := E, out := st.out, heap := st.heap, frames := st.frames }) ∧
      List.lookup enumF E = some (.bool false) ∧
      List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none := by
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  let E0 : Env := [(enumR, .nil), (enumF, .bool false), (enumI, .int 0), (enumrK, .int i), (selfKey, .ref "Enumerator" a)]
  let S1 : St := { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames }
  let J : Nat → St → Prop := fun j s => j ≤ ys.length ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup enumI E = some (.int j) ∧ List.lookup enumrK E = some (.int i) ∧ List.lookup enumF E = some (.bool false) ∧
    List.lookup selfKey E = some (.ref "Enumerator" a) ∧ List.lookup ctorKey E = none ∧
    List.lookup enumX E = none ∧ List.lookup enumY E = none ∧ List.lookup cmpVar E = none
  let Q : Error → St → Prop := fun _ _ => False
  obtain ⟨r, s', hcall, hcase⟩ := arr_enum_pack_stops_v (k := k) hms Y S1 J Q hf hrecv hmeth ha hfuel
    (fun j s e h => h) ⟨Nat.zero_le _, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by
    intro j hj s ⟨hji, hso, E, hsf, hI, hK, hF, hS, hC, hX, hYv, hCv⟩ hsh
    subst hY
    rw [yieldBlkO_cons hsf]
    simp only [enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, selfKey, ctorKey] at hI hK hF hS hC hX hYv hCv
    have hfj : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
    have hji' : ¬ j = i := by omega
    left
    simp [blockM, yieldArgs_one, bindParams, enumrScanBody, denote, rubym, lookup_set_ite, env_lookup_eq, hI, hK,
      enumI, enumX, enumrK, enumF, enumR, enumY, cmpVar, evalBinOp_eq, binop, binopO, hji', lit_run (hfits 1 (by omega)),
      evalBinOp_add hfj]
    have hne : ¬ ((j : Int) = i) := by omega
    simp only [hne, ite_false, retToO, handleO, excO]
    refine ⟨_, _, rfl, rfl, rfl, by omega, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [restoreVars, hX, hYv, hCv, enumF, enumR, enumI, enumrK, enumX, enumY, cmpVar, selfKey, ctorKey] <;>
      simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hS, hC, hK, hF]
    done)
  rcases hcase with ⟨rfl, hse, hsh, hJn⟩ | ⟨e, rfl, he, -⟩
  · obtain ⟨-, hso, E, hsf, -, -, hF, hS, hC, -⟩ := hJn
    refine ⟨E, ?_, hF, hS, hC⟩
    have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [.ref "Enumerator" a]
        { c with blk := some Y } S1 = (.ok (.ref "Array" b), s') := hcall
    simp only [callBlockO]
    rw [hcall']
    simp [popFrameO, hsf, hsh, hso, S1]

/-- **`next` の一般の仕様**（組み込みの配列の `each` の Enumerator）: 位置 `i` が配列の長さより小さければ、`next` は配列の
`i` 番目 `ys[i]` を返し、位置を `i + 1` に進める。ローカル変数・出力・積んだ変数は変えず、ヒープは Enumerator の番地 `a` だけを書き換える。
配列は `next` を呼んだときのもの（Fiber で回す CRuby と同じく、`next` のあいだに配列を書き換えてもそのときの `i` 番目）。 -/
theorem arr_enum_next {ms : Methods} {k a b i : Nat} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : ArrEnumAt st.heap a b i) (ha : arrGet st.heap b = some ys) (hi : i < ys.length) (hfuel : ys.length < c.fuel)
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok ys[i], st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ ArrEnumAt st'.heap a b (i + 1) ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, hpos, hdone, hpeek⟩ := hE
  have hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int) := fun n hn =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := arr_enum_nextOk (k := k + 1) (c := c) (st := { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames }) hms hf hrecv hmeth
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, hscan, hF, hR, hS, hC⟩ := arr_enum_scan (k := k) (st := st) hms hf hrecv hmeth ha hi hfuel hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey, ctorKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = ys[i] := by simp [env_lookup_eq, hR]
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, env_lookup_filter1, env_lookup_filter2, lookup_filter1, lookup_filter2, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan, hEf, hEr]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, ivarSet, ivarSetO, ivar, ivarO, curRef, lookup_filter_ite, ctorKey, selfKey, hC, hS, hf, hEr, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .int i := hp
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, enumrDone, hp', evalBinOp_add hfi,
      show (Value.int (i : Int)).truthy = true from rfl, ivarSet, ivarSetO,
      curRef, List.lookup, ctorKey, selfKey, lookup_filter_ite, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [List.getElem?_set, Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, hdone]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, lit_run (hfits 0 (Nat.zero_le _)), 
      Env.set, List.filter, enumrK, enumrRes, enumrResult, env_lookup_filter1, env_lookup_filter2, lookup_filter1, lookup_filter2, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan, hEf, hEr]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, ivarSet, ivarSetO, ivar, ivarO, curRef, lookup_filter_ite, ctorKey, selfKey, hC, hS, hf, hEr, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((0 : Int) + 1) := by have := hfits 1 (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .nil := hp
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, enumrDone, hp', evalBinOp_add hfi, lit_run (hfits 0 (Nat.zero_le _)),
       ivarSet, ivarSetO,
      curRef, List.lookup, ctorKey, selfKey, lookup_filter_ite, hC, hS, fieldsGet_set_self hal]
    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [List.getElem?_set, Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, hdone]


/-- **最後まで回った `next`**: 位置 `i` が配列の長さ以上なら、`next` は StopIteration（"iteration reached an end"）。
ヒープは Enumerator の番地 `a` だけを書き換える（終わった印）。段階56: StopIteration の `result` は配列（`each` の値）。 -/
theorem arr_enum_next_end {ms : Methods} {k a b i : Nat} {ys : List Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hE : ArrEnumAt st.heap a b i) (ha : arrGet st.heap b = some ys) (hi : ys.length ≤ i) (hfuel : ys.length < c.fuel)
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table ms (k + 3) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" (.ref "Array" b)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      st'.heap.length = st.heap.length ∧ ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, hpos, hdone, hpeek⟩ := hE
  have hfits : ∀ n : Nat, n ≤ ys.length → Fits c.mode (n : Int) := fun n hn =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hok := arr_enum_nextOk (k := k + 1) (c := c) (st := { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames }) hms hf hrecv hmeth
  simp only [selfKey, show k + 1 + 1 = k + 2 from rfl] at hok
  obtain ⟨E, hscan, hF, hS, hC⟩ := arr_enum_scan_end (k := k) (st := st) hms hf hrecv hmeth ha hi hfuel hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey, ctorKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hal := fieldsGet_lt hf
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, env_lookup_filter1, env_lookup_filter2, lookup_filter1, lookup_filter2, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan, hEf]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, ivarSet, ivarSetO, ivar, ivarO, curRef, lookup_filter_ite, ctorKey, selfKey, hC, hS, hf, List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterE, stopIterRE, raiseCM, raiseCE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      dispatchO_stop_iteration, denoteArgs_nil, evalSend_stop_iteration, liftE]
    exact fun q hq => by simp [List.getElem?_set, Ne.symm hq]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hok, hdone, hpeek, hp, lit_run (hfits 0 (Nat.zero_le _)),
      Env.set, List.filter, enumrK, enumrRes, enumrResult, env_lookup_filter1, env_lookup_filter2, lookup_filter1, lookup_filter2, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan, hEf]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, env_lookup_filter2, ivarSet, ivarSetO, ivar, ivarO, curRef, lookup_filter_ite, ctorKey, selfKey, hC, hS, hf, List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterE, stopIterRE, raiseCM, raiseCE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      dispatchO_stop_iteration, denoteArgs_nil, evalSend_stop_iteration, liftE]
    exact fun q hq => by simp [List.getElem?_set, Ne.symm hq]

theorem builtinEnumTarget_arrEach :
    builtinEnumTarget? "Array#each" = some (enumrMakerM "Array" ("each", "each", false), false) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_enumrInit :
    builtinEnumTarget? "Enumerator#initialize" = some (enumrInitM, false) := by
  with_unfolding_all rfl

/-- `xs.each`（ブロックなし）は、ヒープの末尾に、配列の `each` を覚えた Enumerator を作る（位置 0）。 -/
theorem arr_each_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      ArrEnumAt (st.heap ++ [.fields fs]) st.heap.length b 0 := by
  obtain ⟨h1, h2, h3⟩ := hms "Array#each" (by decide)
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrEach, invokeBuiltinO, invokeDefO, enumrMakerM,
    enumMethod, enumrNewE]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey]
  have hpr : (Expr.new "Enumerator" [Expr.self, Expr.sym "each", Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.nil), ("@%meth", Value.sym "each"), ("@%recv", Value.ref "Array" b)], by simp [fieldsGet],
    ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-- `rescue StopIteration` は StopIteration を捕まえる（ヒープによらない）。 -/
theorem stopIter_catches (heap : Heap) :
    rescueSelect heap "StopIteration" [{ classes := ["StopIteration"], var := none }] = some (0, none) := by
  have hc : (classAncestors "StopIteration").contains "StopIteration" = true := by decide
  have hr : (reservedClassNames.contains "StopIteration" || isExcClass "StopIteration") = true := by decide
  have h : ∀ n, (ancestorsH heap n "StopIteration").contains "StopIteration" = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  have h' := h heap.length
  simp only [List.contains] at h'
  simp [rescueSelect, RescueArm.catches, classAncestorsH]
  simpa using h'

theorem builtinEnumTarget_loop : builtinEnumTarget? "%loop&" = some (loopM false, true) := by
  with_unfolding_all rfl

/-- `loop` の本体の繰り返し（`%loop` の中の `while true; yield; end`）。 -/
theorem loop_while {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {F : List Env} {LE : Env}
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hmk : List.lookup blockMarker LE = some (.bool true))
    (hbound : ∀ n s, I n s → n < c.fuel)
    (hstep : ∀ n s, I n s → s.frames = F →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = F ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ m r s', body c s = (.error (.exc "StopIteration" m r), s') ∧
        Q r { s' with env := restoreVars s.env ls s'.env, frames := F })) :
    ∀ m n (S : St), n + m = c.fuel → S.env = LE → ∀ E, S.frames = E :: F → I n { S with env := E, frames := F } →
      ∃ msg r S', whileLoop (denote (table ms k) (.bool true)) (denote (table ms k) (.yield []))
          { c with blk := some (yieldBlkO [] ls (body c)) } m S = (.error (.exc "StopIteration" msg r), S') ∧
        ∃ E', S'.frames = E' :: F ∧ Q r { S' with env := E', frames := F } := by
  intro m
  induction m with
  | zero => intro n S hn _ E _ hI; have := hbound n _ hI; omega
  | succ m ih =>
    intro n S hn hS E hF hI
    have hmk' : List.lookup blockMarker S.env = some (.bool true) := by rw [hS]; exact hmk
    rcases hstep n _ hI rfl with ⟨v, s', h1, hf1, hI1⟩ | ⟨msg, r, s', h1, hQ⟩
    · have hrun : body c { S with env := bindParams E [] (yieldArgs [] [] S.heap), frames := F } = (.ok v, s') := by
        simpa [bindParams] using h1
      obtain ⟨msg', r', S', h2, E', hF', hQ'⟩ := ih (n + 1) { s' with env := S.env, frames := restoreVars E ls s'.env :: s'.frames }
        (by omega) hS (restoreVars E ls s'.env) (by rw [hf1]) (by simpa [hf1] using hI1)
      refine ⟨msg', r', S', ?_, E', hF', hQ'⟩
      simp only [whileLoop]
      simp [denote, rubym, denoteArgs_nil, yieldM, yieldO, hmk', yieldBlkO_cons hF, hrun]
      exact h2
    · have hrun : body c { S with env := bindParams E [] (yieldArgs [] [] S.heap), frames := F } =
          (.error (.exc "StopIteration" msg r), s') := by
        simpa [bindParams] using h1
      refine ⟨msg, r, { s' with env := S.env, frames := restoreVars E ls s'.env :: F }, ?_, _, rfl, by simpa using hQ⟩
      simp only [whileLoop]
      simp [denote, rubym, denoteArgs_nil, yieldM, yieldO, hmk', yieldBlkO_cons hF, hrun]

/-- **`loop` の一般の仕様**（値を使わない位置の `loop do ... end`）: ブロックの本体が、回るたびに不変条件 `I n` を `I (n + 1)` に進めて
正常に終わるか、StopIteration で止まって `Q` を満たすなら、`loop` は nil を返し、止まったときの状態（ブロックの中だけの変数を戻したもの）は `Q`。
回る回数は文脈の上限 `c.fuel` より少ない（`hbound`）。`Enumerator#next` の StopIteration で終わる形に使う。 -/
theorem loop_stops {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop&" = none ∧ blockTarget? ms "%loop&" = none ∧ procArgTarget? ms "%loop&" = none)
    (I : Nat → St → Prop) (Q : St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ m r s', body c s = (.error (.exc "StopIteration" m r), s') ∧
        Q { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ s', callBlockM (table ms (k + 1)) "%loop" [] (blockM [] ls body) c st = (.ok .nil, s') ∧ Q s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_loop, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue [{ classes := ["StopIteration"], var := none }]
      [Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨msg, r, S', hw, E', hF', hQ⟩ := loop_while (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I (fun _ => Q) (by simp [List.lookup]) hbound
    (fun n s hI hs => by simpa using hstep n s hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, stopIter_catches, denoteList, pickM, popFrameO, hF']
  exact hQ

theorem builtinEnumTarget_loopV : builtinEnumTarget? "%loop_v&" = some (loopM true, true) := by
  with_unfolding_all rfl

/-- `rescue StopIteration => %stop` は StopIteration を捕まえる（ヒープによらない）。 -/
theorem stopIter_catches_var (heap : Heap) :
    rescueSelect heap "StopIteration" [{ classes := ["StopIteration"], var := some (.var "%stop") }] =
      some (0, some (.var "%stop")) := by
  have hc : (classAncestors "StopIteration").contains "StopIteration" = true := by decide
  have hr : (reservedClassNames.contains "StopIteration" || isExcClass "StopIteration") = true := by decide
  have h : ∀ n, (ancestorsH heap n "StopIteration").contains "StopIteration" = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  have h' := h heap.length
  simp only [List.contains] at h'
  simp [rescueSelect, RescueArm.catches, classAncestorsH]
  simpa using h'

/-- **値を使う位置の `loop` の一般の仕様**（段階56。`x = loop do ... end`）: ブロックの本体が、回るたびに不変条件 `I n` を `I (n + 1)` に
進めて正常に終わるか、`result` が r の StopIteration で止まって `Q r` を満たすなら、`loop` は r（StopIteration#result）を返し、
止まったときの状態は `Q r`。`Enumerator#next` の StopIteration なら r は `each` の値（配列の `each` なら配列）。 -/
theorem loop_value {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop_v&" = none ∧ blockTarget? ms "%loop_v&" = none ∧ procArgTarget? ms "%loop_v&" = none)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ m r s', body c s = (.error (.exc "StopIteration" m r), s') ∧
        Q r { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ r s', callBlockM (table ms (k + 1)) "%loop_v" [] (blockM [] ls body) c st = (.ok r, s') ∧ Q r s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_loopV, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue
      [{ classes := ["StopIteration"], var := some (.var loopStopVar) }]
      [(Expr.var loopStopVar).send "%result" []]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨msg, r, S', hw, E', hF', hQ⟩ := loop_while (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I Q (by simp [List.lookup]) hbound
    (fun n s hI hs => by simpa using hstep n s hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  refine ⟨r, _, ?_, hQ⟩
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, stopIter_catches_var, denoteList, pickM, popFrameO, hF',
    mtargetO, bindO, var, dispatch, dispatchO_exc_result, denoteArgs_nil, Env.lookup_set_self, loopStopVar]

