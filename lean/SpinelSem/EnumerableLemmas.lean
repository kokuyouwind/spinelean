import SpinelSem.NanSearchLemmas
import SpinelSem.BlockCtlLemmas
import SpinelSem.ComparableLemmas

/-!
# include Enumerable の仕様の証明の補題

docs/decisions/2026-12-02-enumerable.md。`include Enumerable` を書いたクラス `C` には、意味論が CRuby の enum.c と同じ手順の
メソッド（`enumSumM C` など）を写す。どれも `self.each { |%x| ... }` で要素を受け取る。ここでは、`each` が要素 `xs` を順に
ブロックに渡す（`EachYields`）なら、

- `enum_sum_call`: `sum` は `xs.sum`（Spinel モードでは途中の和が int64 に収まること）
- `enum_count_call`: `count` は `xs.length`
- `enum_max_call`: `max` は `xs.max?`（空なら nil）

を返し、状態を変えないことを示す。`each` の仕様はクラスごとに示す（例: `Specs/ScoreCard.lean` の `each_yields`）。
-/

namespace SpinelSem

/-- ブロックなしの呼び出しの式は、proc の `return` を持たない。 -/
@[simp] theorem enumNoBlockE_hasProcRet (f : String) : (enumNoBlockE f).hasProcRet = false := by
  unfold enumNoBlockE
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

@[simp] theorem enumNoBlockE_assocEach_hasProcRet (f : String) : (enumNoBlockE f).assocEach.hasProcRet = false := by
  unfold enumNoBlockE
  split
  · rfl
  · split
    · rfl
    · split <;> rfl


/-- **`each` の高階の仕様**: クラス `C` の `each` を値 `v` について呼ぶと、要素 `xs` を順に1回ずつブロックに渡す。
ブロック `y` が、`i` 回目の要素で呼ばれるたびに不変条件 `J i` を `J (i + 1)` に進め、ローカル変数とヒープを変えないなら、
`each` は（何かの値を返して）`J xs.length` で終わり、ローカル変数とヒープを変えない（`bag_each` と同じ形）。
`J` はローカル変数によらない性質。Enumerable のメソッドの仕様（`enum_sum_call` など）は、これだけを `each` について仮定する。 -/
def EachYields (ms : Methods) (k : Nat) (C : String) (v : Value) (xs : List Value) (c : Ctx) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop),
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (hi : i < xs.length) s, J i s → s.heap = st.heap →
      ∃ v' s', y [xs[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') →
    ∃ r s', table ms (k + 1) (blockName (methodKey C "each")) [v] { c with blk := some y } st = (.ok r, s') ∧
      s'.env = st.env ∧ s'.heap = st.heap ∧ J xs.length s'

/-- **`sum` の一般の仕様**（Enumerable#sum、ブロックと引数なし）: `each` が整数 `xs` を順に渡すなら、`sum` は `xs.sum` を返し、
状態を変えない。前提は、途中の和（先頭 `i` 個の和）がどれも整数のモードに収まること。 -/
theorem enum_sum_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Int} {c : Ctx} {st : St}
    (hf : ms.find? (methodKey C "sum") = some (enumSumM C))
    (he : EachYields ms k C (.obj C fs) (xs.map .int) c)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (xs.take i).sum) :
    table ms (k + 2) (methodKey C "sum") [.obj C fs] c st = (.ok (.int xs.sum), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumSumM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumSumE, enumPushE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.int xs.sum), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let E0 : Env := [("%r", Value.int 0), ("%a", Value.int 0), ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.int (xs.take i).sum) ∧ List.lookup blockMarker E = none ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ List.lookup "%s" E = none
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, by simp [E0], by simp [E0, blockMarker], by simp [E0], by simp [E0], by simp [E0], by simp [E0]⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hm, hx, hy, hc, hs0⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hi' : i < xs.length := by simpa using hi
      have hs1 : (List.take (i+1) xs).sum = (List.take i xs).sum + xs[i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.sum_append]; simp
      have hf1 : Fits c.mode ((List.take i xs).sum + xs[i]) := hs1 ▸ hfit (i+1) (by omega)
      have hm1 : List.lookup blockMarker (E.set "%x" (.int xs[i])) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hfl : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Float" = false := fun h n => by
        rw [isAVH_reserved h _ (by decide)]; rfl
      simp [hfl, blockM, yieldArgs, bindParams, blockGivenM_run, hm1, rubym, isAM_run, orM_run, andM_run, enumX, enumY, cmpVar,
        Env.lookup_set_self, Env.lookup_set_of_ne, Env.lookup_of_lookup hr, evalBinOp_add hf1]
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hx, hy, hc]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self, hs1]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hm]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hs0]
    obtain ⟨r, s', hcall, hse, hsh, -, hso, E, hsf, hr, -, -, -, -, hs0⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [callBlockO_ok (by rw [← hcb]; exact hcall) hsf]
    simp [hr, hs0, enumS, List.take_of_length_le (by simp : xs.length ≤ xs.length)]
    exact ⟨hso, hsh⟩
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]; cases st; simp_all


/-- 引数1つのブロックに値を1つ渡すときは、配列を分解しない。 -/
theorem yieldArgs_one (p : String) (v : Value) (h : Heap) : yieldArgs [p] [v] h = [v] := by
  unfold yieldArgs; split <;> simp

/-- **`count` の一般の仕様**（Enumerable#count、ブロックと引数なし）: `each` が値 `xs` を順に渡すなら、`count` は要素の数を返し、
状態を変えない（数え上げの途中の値が整数のモードに収まること）。 -/
theorem enum_count_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx} {st : St}
    (hf : ms.find? (methodKey C "count") = some (enumCountM C))
    (he : EachYields ms k C (.obj C fs) xs c)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) (methodKey C "count") [.obj C fs] c st = (.ok (.int xs.length), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumCountM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.int xs.length), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let E0 : Env := [("%r", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.int i) ∧ List.lookup blockMarker E = none ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, by simp [E0], by simp [E0, blockMarker], by simp [E0], by simp [E0], by simp [E0]⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hm, hx, hy, hc⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hf1 : Fits c.mode ((i : Int) + 1) := by exact_mod_cast hfit (i+1) (by omega)
      have hm1 : List.lookup blockMarker (E.set "%x" xs[i]) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      simp [blockM, yieldArgs_one, bindParams, blockGivenM_run, hm1, rubym, enumX, enumY, cmpVar,
        Env.lookup_set_of_ne, Env.lookup_of_lookup hr, evalBinOp_add hf1]
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hx, hy, hc]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
        simp
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hm]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_self]
    obtain ⟨r, s', hcall, hse, hsh, -, hso, E, hsf, hr, -⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [callBlockO_ok (by rw [← hcb]; exact hcall) hsf]
    simp [hr]
    exact ⟨hso, hsh⟩
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]; cases st; simp_all


/-- `max` の途中の値: 最初の要素を取り、次からは `x <=> m` が正なら x に入れ替える。 -/
def optMaxStep (o : Option Int) (x : Int) : Option Int := some (match o with | none => x | some m => if 0 < cmpI x m then x else m)

/-- `Option Int` を Ruby の値にする（none は nil）。 -/
def optIntV : Option Int → Value
  | none => .nil
  | some m => .int m

theorem foldl_optMaxStep_some (a : Int) (xs : List Int) : xs.foldl optMaxStep (some a) = some (xs.foldl max a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl, optMaxStep]
    rw [ih]; congr 2
    by_cases h : 0 < cmpI x a
    · rw [ite_eq_left h]; have := cmpI_pos.mp h; omega
    · rw [ite_eq_right h]; have : ¬ a < x := fun h' => h (cmpI_pos.mpr h'); omega

theorem foldl_optMaxStep_none (xs : List Int) : xs.foldl optMaxStep none = xs.max? := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [List.foldl, optMaxStep, List.max?, foldl_optMaxStep_some]

/-- **`max` の一般の仕様**（Enumerable#max、ブロックと引数なし）: `each` が整数 `xs` を順に渡すなら、`max` は最大値
（空なら nil）を返し、状態を変えない。比べるのは組み込みの `Integer#<=>`（CRuby の `max_i` と同じく、`x <=> いまの最大` が正なら入れ替える）。 -/
theorem enum_max_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Int} {c : Ctx} {st : St}
    (hf : ms.find? (methodKey C "max") = some (enumMaxM C))
    (he : EachYields ms k C (.obj C fs) (xs.map .int) c) :
    table ms (k + 2) (methodKey C "max") [.obj C fs] c st = (.ok (optIntV xs.max?), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumMaxM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumMinMaxE, enumMinMaxBlkE, cmpChkE, cmpIntE, cmpClassE, exactClassE,
    cmpReprE, enumToAE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (optIntV xs.max?), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumF,
      denoteArgs_nil, blockGivenM_run, andM_run, notM_run, blockMarker]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let P : Nat → Option Int := fun i => (xs.take i).foldl optMaxStep none
    let E0 : Env := [("%r", Value.nil), ("%f", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (optIntV (P i)) ∧ List.lookup "%f" E = some (.bool (P i).isNone) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, by simp only [E0, P, List.take_zero, List.foldl]; rfl, by simp only [E0, P, List.take_zero, List.foldl]; rfl, by simp [E0], by simp [E0], by simp [E0]⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hfl, hx, hy, hc⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hi' : i < xs.length := by simpa using hi
      have hP1 : P (i + 1) = optMaxStep (P i) xs[i] := by
        simp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
      cases hp : P i with
      | none =>
        rw [hp] at hr hfl
        simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar,  
          Env.lookup_set_self, Env.lookup_set_of_ne, Env.lookup_of_lookup hfl]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hy, hc]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self,
            hP1, hp]; rfl
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), lookup_set_self, hP1, hp]; rfl
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
      | some m =>
        rw [hp] at hr hfl
        simp [optIntV] at hr
        simp [blockM, yieldArgs_one, bindParams, rubym, enumX, enumY, cmpVar,  
          Env.lookup_set_self, Env.lookup_set_of_ne, Env.lookup_of_lookup hfl, Env.lookup_of_lookup hr, 
          dispatch_cmp_prim _ (.int xs[i]) (.int m) rfl, spaceship_int, isAM_run, hni, evalBinOp_gt, denoteArgs_cons,
          denoteArgs_nil, denote]
        have hF : List.lookup "%f" ((E.set "%x" (Value.int xs[i])).set "%c" (Value.int (cmpI xs[i] m))) = some (.bool false) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hfl]; rfl
        have hP1' : P (i + 1) = some (if 0 < cmpI xs[i] m then xs[i] else m) := by rw [hP1, hp]; rfl
        by_cases hg : 0 < cmpI xs[i] m
        · simp [hg]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hy, hc]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self,
              hP1']; simp [optIntV, hg]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
              lookup_set_ne _ _ (by decide), hF, hP1']; rfl
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
          · rw [lookup_filter_self]
        · simp [hg]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hy, hc]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
              lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hr, hP1']; simp [optIntV, hg]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), hF, hP1']; rfl
          · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
          · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
          · rw [lookup_filter_self]
    obtain ⟨r, s', hcall, hse, hsh, -, hso, E, hsf, hr, -⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [callBlockO_ok (by rw [← hcb]; exact hcall) hsf]
    simp only [P, List.length_map, List.take_length, foldl_optMaxStep_none] at hr
    simp [hr]
    exact ⟨hso, hsh⟩
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]; cases st; simp_all

end SpinelSem
