import SpinelSem.ShiftUniqLemmas
import SpinelSem.EnumerableLemmas

/-!
# Float のキーの `tally`・`group_by`（`eql?` で比べる）の一般の仕様

docs/decisions/2026-12-05-float-tally-group-by.md。`tally`・`group_by` は作業用の Hash（`eql?` で比べる `hashLookup`。
-0.0 と 0.0 は同じキーで、表に残るのは先に出たほう）に集める。NaN は多くても1つのとき（2つあれば同じオブジェクトかどうかで
結果が変わる）を扱う。

- `tallyEql xs`: 前から見て `eql?` ではじめて出た要素（`uniqByL keyNorm xs`）と、`keyNorm` でそろえて同じ要素の数の組の列
- `tally_step`（ここへ移した）: `tally` の本体のブロックの1回
- `arr_tally_eql_call`: 組み込みの Array の `tally` は、組 `tallyEql xs`・既定値 nil の新しい Hash を返す（`tally_step` で示す）
- `groupEql ks xs`: キーの列 `ks`（ブロックの値）がはじめて出た位置のキーと、同じキーの要素を集めた列の組の列
- `arr_group_by_eql_call`: 状態を変えないブロックの `group_by` は、キーごとの新しい配列（キーがはじめて出た順に、
  Hash の後ろに置く）を値にした新しい Hash を返す
-/

namespace SpinelSem

/-! ## `keyNorm` でそろえた数え上げと集め方（意味論の評価によらない） -/

/-- `l` の中で、`keyNorm` でそろえて `w` になる要素の数。 -/
def keyCnt (l : List Value) (w : Value) : Nat := l.countP (fun z => keyNorm z == w)

/-- **`tally` のモデル**: 前から見て `eql?` ではじめて出た要素と、`keyNorm` でそろえて同じ要素の数の組の列。 -/
def tallyEql (xs : List Value) : List (Value × Value) :=
  (uniqByL keyNorm xs).map (fun y => (y, .int (keyCnt xs (keyNorm y))))

theorem keyCnt_snoc (l : List Value) (x w : Value) :
    keyCnt (l ++ [x]) w = keyCnt l w + if keyNorm x = w then 1 else 0 := by
  simp [keyCnt, List.countP_append]

theorem keyCnt_le (l : List Value) (w : Value) : keyCnt l w ≤ l.length := List.countP_le_length

/-- `uniqByL` のキーに出ないキーの要素は、元の列にもない。 -/
theorem keyCnt_eq_zero {l : List Value} {w : Value} (h : w ∉ (uniqByL keyNorm l).map keyNorm) : keyCnt l w = 0 := by
  rw [keyCnt, List.countP_eq_zero]
  intro z hz hzw
  obtain ⟨y, hy, hyz⟩ := uniqByL_covers keyNorm l z hz
  exact h (List.mem_map.2 ⟨y, hy, by simpa [hyz] using hzw⟩)

/-- 値がキーを `keyNorm` でそろえた形だけで決まる組の表を、キー `x` で探す。 -/
theorem hashLookup_map_norm (U : List Value) (g : Value → Value) (x : Value) :
    hashLookup (U.map (fun y => (y, g (keyNorm y)))) x =
      if keyNorm x ∈ U.map keyNorm then some (g (keyNorm x)) else none := by
  have : (U.map (fun y => (y, g (keyNorm y)))).map (fun p => (keyNorm p.1, p.2)) = (U.map keyNorm).map (fun z => (z, g z)) := by
    simp [List.map_map, Function.comp_def]
  rw [hashLookup, this]
  induction (U.map keyNorm) with
  | nil => simp
  | cons y U ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : keyNorm x = y
    · subst h; simp
    · have : (keyNorm x == y) = false := by simp [h]
      simp [this, ih, h]

/-- `tally` の表から `fetch(x, 0)` で読む値は、それまでに出た `x` と `eql?` な要素の数。 -/
theorem tallyEql_fetch (l : List Value) (x : Value) :
    (hashLookup (tallyEql l) x).getD (.int 0) = .int (keyCnt l (keyNorm x)) := by
  rw [tallyEql, hashLookup_map_norm (g := fun w => .int (keyCnt l w))]
  split
  · rfl
  · next h => rw [keyCnt_eq_zero h]; rfl

/-- `tally` の1歩: 要素 `x` を足した列の表は、表の `x` の数を1増やしたもの（なければ末尾に 1 で足したもの）。 -/
theorem tallyEql_snoc (l : List Value) (x : Value) :
    tallyEql (l ++ [x]) = hashInsert (tallyEql l) x (.int ((keyCnt l (keyNorm x) : Int) + 1)) := by
  have hlk := hashLookup_map_norm (uniqByL keyNorm l) (fun w => .int (keyCnt l w)) x
  rw [← tallyEql] at hlk
  unfold hashInsert
  rw [hlk]
  by_cases hm : keyNorm x ∈ (uniqByL keyNorm l).map keyNorm
  · simp only [hm, ite_true, Option.isSome_some, tallyEql, uniqByL_snoc, List.map_map]
    apply List.map_congr_left
    intro y _
    by_cases hy : keyNorm y = keyNorm x
    · simp [hy, keyCnt_snoc]
    · have : ¬ keyNorm x = keyNorm y := fun e => hy e.symm
      simp [hy, keyCnt_snoc, this]
  · simp only [hm, ite_false, Option.isSome_none, Bool.false_eq_true, tallyEql, uniqByL_snoc, List.map_append,
      List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro y hy
      have : ¬ keyNorm x = keyNorm y := fun e => hm (List.mem_map.2 ⟨y, hy, e.symm⟩)
      simp [keyCnt_snoc, this]
    · simp [keyCnt_snoc, keyCnt_eq_zero hm]

/-- 表のキーは元の列の要素（部分列）。 -/
theorem tallyEql_keys (l : List Value) : (tallyEql l).map Prod.fst = uniqByL keyNorm l := by
  simp [tallyEql, List.map_map, Function.comp_def]

/-- 表のどのキーも、`keyNorm` でそろえて同じものは2つない。 -/
theorem tallyEql_keys_nodup (l : List Value) : ((tallyEql l).map (fun p => keyNorm p.1)).Nodup := by
  have := uniqByL_keys_nodup keyNorm l
  simpa [tallyEql, List.map_map, Function.comp_def] using this

theorem sum_map_add' {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun y => f y + g y)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

/-- 回数の合計は元の列の長さ。 -/
theorem tallyEql_sum (l : List Value) :
    ((uniqByL keyNorm l).map (fun y => keyCnt l (keyNorm y))).sum = l.length := by
  induction l using listSnocInd with
  | nil => simp [uniqByL, uniqByAcc]
  | snoc l x ih =>
    rw [uniqByL_snoc]
    by_cases hm : keyNorm x ∈ (uniqByL keyNorm l).map keyNorm
    · simp only [hm, ite_true, keyCnt_snoc]
      have hnd := uniqByL_keys_nodup keyNorm l
      rw [sum_map_add', ih]
      obtain ⟨y0, hy0, hy0x⟩ := List.mem_map.1 hm
      have : ((uniqByL keyNorm l).map (fun y => if keyNorm x = keyNorm y then 1 else 0)).sum = 1 := by
        clear ih
        generalize uniqByL keyNorm l = U at hnd hy0
        induction U with
        | nil => simp at hy0
        | cons u U ihU =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hy0 with rfl | hy0'
          · have : ((U.map (fun y => if keyNorm x = keyNorm y then 1 else 0)).sum) = 0 := by
              rw [List.sum_eq_zero_iff_forall_eq_nat]
              intro n hn
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
              have : ¬ keyNorm x = keyNorm y := fun e => hnd.1 ⟨y, hy, by rw [← e, hy0x]⟩
              simp [this]
            simp [hy0x, this]
          · have : ¬ keyNorm x = keyNorm u := fun e => hnd.1 ⟨y0, hy0', by rw [hy0x, e]⟩
            simp [this, ihU hnd.2 hy0']
      simp [this]
    · simp only [hm, ite_false, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, keyCnt_snoc, keyCnt_eq_zero hm]
      have : ((uniqByL keyNorm l).map (fun y => keyCnt l (keyNorm y) + if keyNorm x = keyNorm y then 1 else 0)) =
          (uniqByL keyNorm l).map (fun y => keyCnt l (keyNorm y)) := by
        apply List.map_congr_left
        intro y hy
        have : ¬ keyNorm x = keyNorm y := fun e => hm (List.mem_map.2 ⟨y, hy, e.symm⟩)
        simp [this]
      simp [this, ih]

/-- 表のキーが `ks` の先頭 `i` 個の中にあれば、`ks[i]` は表で引いたり足したりしてよい（NaN は列の中に多くても1つ）。 -/
theorem hashKeyIn_of_prefix {Z : List (Value × Value)} {ks : List Value} (hkey : ∀ v ∈ ks, hashKeyLike v = true)
    (hnan : ks.countP isNaNKey ≤ 1) {i : Nat} (hi : i < ks.length) (hZ : ∀ p ∈ Z, p.1 ∈ ks.take i) :
    hashKeyIn Z ks[i] = true := by
  simp only [hashKeyIn, hkey _ (List.getElem_mem hi), Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp]
  intro hn
  have hb := nan_before_none hnan hi hn
  simp only [hasNaNKey, List.any_eq_false]
  intro p hp
  simpa using hb _ (hZ p hp)

/-! ## 組み込みの Array の `tally` -/

/-- 引数の Hash に足す `tally(h)` の本体（`tallyBodyE` の、引数があるときの枝）。 -/
def tallyIntoE : Expr :=
  .ite (.notOp (.isA (.var cmpA) "Hash")) (outOfModelE "Enumerable#tally with an argument that is not a Hash")
    (.seq (enumEachE (.seq (.assign enumW (.send (.var cmpA) "fetch" [.var enumX, .int 0]))
        (.ite (.isA (.var enumW) "Integer") (.send (.var cmpA) "[]=" [.var enumX, .binop .add (.var enumW) (.int 1)])
          (outOfModelE "Enumerable#tally with a Hash whose value is not an Integer"))))
      (.var cmpA))

/-- `tally` の本体（`enumMoreMethods` の `tally`）。 -/
def tallyBodyE : Expr :=
  .ite (.var enumU)
    (enumFoldE (.hash [.nil])
      (.send (.var enumR) "[]=" [.var enumX, .binop .add (.send (.var enumR) "fetch" [.var enumX, .int 0]) (.int 1)]))
    tallyIntoE

theorem builtinEnumTarget_arrTally :
    builtinEnumTarget? "Array#tally" = some (enumMethod "Array" "tally" [cmpA] [enumOptU] tallyBodyE, false) := by
  kernel_rfl

/-! ### `tally` の本体の1回（`arr_tally_eql_call` もこれで示すようにここへ移した） -/

/-- `tally` の本体のブロックの式（`tallyBodyE` の `each` に渡す部分。`h[x] = h.fetch(x, 0) + 1`）。 -/
def tallyItemE : Expr :=
  .send (.var enumR) "[]=" [.var enumX, .binop .add (.send (.var enumR) "fetch" [.var enumX, .int 0]) (.int 1)]

theorem tallyBodyE_eq :
    tallyBodyE = .ite (.var enumU) (enumFoldE (.hash [.nil]) tallyItemE) tallyIntoE := rfl

theorem tallyItemE_hasProcRet : tallyItemE.hasProcRet = false := rfl

/-- `tally` の本体のブロックの中の状態: ヒープは `H` の後ろに数え上げの Hash（組 `tallyEql l`）を置いたもの。 -/
def TallyInv (H : Heap) (l : List Value) (s : St) : Prop :=
  s.heap = H ++ [.hash (tallyEql l) .nil 0] ∧ List.lookup "%r" s.env = some (.ref "Hash" H.length) ∧
  List.lookup blockMarker s.env = none ∧
  List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none

/-- `tally` の本体のブロックの1回: 要素 `x` の数を1つ増やす（`tallyEql_snoc`）。出力と `frames` は変えない。 -/
theorem tally_step {call : Callee} {c : Ctx} {H : Heap} {l : List Value} {x : Value} {s : St} (hI : TallyInv H l s)
    (hin : hashKeyIn (tallyEql l) x = true) (hfit : Fits c.mode ((keyCnt l (keyNorm x) : Int) + 1)) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call tallyItemE)).run [x] c s = (.ok v, s2) ∧
      TallyInv H (l ++ [x]) s2 ∧ s2.out = s.out ∧ s2.frames = s.frames := by
  obtain ⟨hsh, hr, hm, hx, hy, hc'⟩ := hI
  have hr1 : List.lookup "%r" (s.env.set "%x" x) = some (.ref "Hash" H.length) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet (H ++ [.hash (tallyEql l) .nil 0]) H.length = some (tallyEql l, .nil, 0) := by
    simp [hashGet]
  obtain ⟨e0, o0, h0, f0⟩ := s
  simp only at hsh hr hm hx hy hc' hr1
  subst hsh
  simp [tallyItemE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumR, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
    var, env_lookup_eq, lookup_set_self, dispatch, dispatchO, enumFallback,
    builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hr1, tallyEql_fetch, evalBinOp_add hfit]
  simp only [St.setHeap, heap_set_last, ← tallyEql_snoc]
  have hm' : List.lookup "%block" e0 = none := hm
  refine ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  all_goals simp only [restoreVars, hx, hy, hc']
  all_goals simp only [lookup_filter_ite, lookup_set_ite]
  all_goals simp [hr, hm', blockMarker]

/-- 前から `i` 個の数え上げの Hash で、`xs[i]` を引いてよい（NaN は列の中に多くても1つ）。 -/
theorem tally_hin {xs : List Value} (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1) {i : Nat}
    (hi : i < xs.length) : hashKeyIn (tallyEql (xs.take i)) xs[i] = true :=
  hashKeyIn_of_prefix hkey hnan hi (fun p hp => by
    have : p.1 ∈ (tallyEql (xs.take i)).map Prod.fst := List.mem_map_of_mem hp
    rw [tallyEql_keys] at this
    exact (uniqByL_sublist _ _).subset this)

/-- **組み込みの Array の `tally`（`eql?` で比べる）**: 要素がどれも Hash のキーにできる種類の値（`hashKeyLike`:
Integer・String・Symbol・nil・true・false・Float）で、NaN が多くても1つなら、`tally` は組 `tallyEql xs`（`eql?` ではじめて出た要素と、
-0.0 と 0.0 を同じとみなして数えた数）・既定値 nil の新しい Hash をヒープの末尾に置いて返す。出力は変えない。
数え上げの途中の値が整数のモードに収まること（Spinel モードで要素が 2^63 個未満）を前提にする。 -/
theorem arr_tally_eql_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#tally") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 1) (methodKey "Array" "tally") [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrTally, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [tallyBodyE_eq, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, tallyIntoE, outOfModelE, enumOptU, tallyItemE_hasProcRet]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms k) B c { env := [(selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Hash" st.heap.length), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.hash (tallyEql xs) .nil 0] := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      denoteArgs_cons, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
    rw [sendBlock_array]
    generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) tallyItemE)).run ws c s) = BK
    let I : Nat → St → Prop := fun i s => TallyInv st.heap (xs.take i) s ∧ s.out = st.out ∧ s.frames = st.frames
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hI, ho, hf⟩
      subst hBK
      have hcnt : keyCnt (xs.take i) (keyNorm xs[i]) ≤ i := by
        have := keyCnt_le (xs.take i) (keyNorm xs[i]); simp at this; omega
      obtain ⟨v, s2, h, hI2, ho2, hf2⟩ := tally_step (call := table ms k) (c := c) hI (tally_hin hkey hnan hi)
        (by exact_mod_cast hfit _ (by omega))
      refine ⟨v, s2, h, ?_, ho2.trans ho, hf2.trans hf⟩
      rwa [take_succ_snoc hi]
    let E0 : Env := [("%r", Value.ref "Hash" st.heap.length), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
      ⟨⟨by simp [tallyEql, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨s', h, ⟨hsh, hr, -⟩, ho, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1.1]; exact arrGet_append_left ha) hstep hfuel h0
    simp only [E0] at h
    rw [h]
    refine ⟨s', by simp [bindO, hr], ho, ?_⟩
    rw [hsh, List.take_of_length_le (Nat.le_refl _)]
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]; cases S; simp_all

/-! ## `group_by` のモデル -/

/-- 要素 `xs` とキー `ks` を並べ、キーを `keyNorm` でそろえて `w` になる要素を集めた列（`group_by` の値の配列の中身）。 -/
def groupOf (xs ks : List Value) (w : Value) : List Value :=
  ((xs.zip ks).filter (fun p => keyNorm p.2 == w)).map Prod.fst

/-- `group_by` の Hash の組: キーの列 `K` の `j` 番目のキーの値は、番地 `L + 1 + j` の配列。 -/
def groupEntries (L : Nat) (K : List Value) : List (Value × Value) :=
  K.mapIdx (fun j y => (y, .ref "Array" (L + 1 + j)))

/-- **`group_by` の結果のヒープの末尾**: 番地 `L` の Hash（組は `groupEntries L K`、既定値 nil）と、キー `K = uniqByL keyNorm ks`
（キーがはじめて出た順）ごとの値の配列。 -/
def groupHeap (L : Nat) (xs ks : List Value) : Heap :=
  .hash (groupEntries L (uniqByL keyNorm ks)) .nil 0 :: (uniqByL keyNorm ks).map (fun y => .arr (groupOf xs ks (keyNorm y)))

theorem groupOf_snoc {l kl : List Value} (hl : l.length = kl.length) (x k w : Value) :
    groupOf (l ++ [x]) (kl ++ [k]) w = groupOf l kl w ++ (if keyNorm k = w then [x] else []) := by
  simp only [groupOf, List.zip_append hl, List.filter_append, List.map_append]
  by_cases h : keyNorm k = w <;> simp [h]

theorem groupOf_eq_nil {l kl : List Value} {w : Value} (h : w ∉ (uniqByL keyNorm kl).map keyNorm) : groupOf l kl w = [] := by
  simp only [groupOf, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
  intro p hp hpw
  obtain ⟨y, hy, hyk⟩ := uniqByL_covers keyNorm kl p.2 (List.of_mem_zip hp).2
  exact h (List.mem_map.2 ⟨y, hy, by rw [hyk, hpw]⟩)

/-- 番地を並べた組の表をキー `x` で探す: `keyNorm` でそろえて同じキーが `j` 番目にあれば（最初のもの）`f j`、なければ none。 -/
theorem hashLookup_mapIdx (K : List Value) (f : Nat → Value) (x : Value) :
    (∃ j, ∃ hj : j < K.length, keyNorm K[j] = keyNorm x ∧ hashLookup (K.mapIdx (fun j y => (y, f j))) x = some (f j)) ∨
      (keyNorm x ∉ K.map keyNorm ∧ hashLookup (K.mapIdx (fun j y => (y, f j))) x = none) := by
  induction K generalizing f with
  | nil => right; simp [hashLookup]
  | cons y K ih =>
    by_cases h : keyNorm y = keyNorm x
    · left
      refine ⟨0, by simp, h, ?_⟩
      simp [hashLookup, List.mapIdx_cons, h]
    · have hne : (keyNorm x == keyNorm y) = false := by simp; exact fun e => h e.symm
      have hl : hashLookup ((y :: K).mapIdx (fun j y => (y, f j))) x = hashLookup (K.mapIdx (fun j y => (y, f (j + 1)))) x := by
        simp [hashLookup, List.mapIdx_cons, List.lookup, hne]
      rcases ih (fun j => f (j + 1)) with ⟨j, hj, hk, hv⟩ | ⟨hn, hv⟩
      · left; exact ⟨j + 1, by simp; omega, by simpa using hk, by rw [hl, hv]⟩
      · right
        refine ⟨?_, by rw [hl, hv]⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun e => h e.symm, hn⟩

theorem mapIdx_fst (K : List Value) (f : Nat → Value) : (K.mapIdx (fun j y => (y, f j))).map Prod.fst = K := by
  induction K generalizing f with
  | nil => rfl
  | cons y K ih => simp [List.mapIdx_cons, ih (fun j => f (j + 1))]

theorem groupEntries_snoc (L : Nat) (K : List Value) (k : Value) :
    groupEntries L (K ++ [k]) = groupEntries L K ++ [(k, .ref "Array" (L + 1 + K.length))] := by
  simp [groupEntries]

/-- 値の配列の `j` 番目に `x` を足す: キーが `j` 番目のキーと同じ要素を足した列の配列になる。 -/
theorem groups_set {l kl K : List Value} (hl : l.length = kl.length) (hnd : (K.map keyNorm).Nodup) {j : Nat}
    (hj : j < K.length) {x k : Value} (hk : keyNorm K[j] = keyNorm k) :
    (K.map (fun y => HeapObj.arr (groupOf l kl (keyNorm y)))).set j (.arr (groupOf l kl (keyNorm K[j]) ++ [x])) =
      K.map (fun y => HeapObj.arr (groupOf (l ++ [x]) (kl ++ [k]) (keyNorm y))) := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_set, List.getElem_map, groupOf_snoc hl]
  by_cases hm : j = m
  · subst hm; simp [hk]
  · have hm' : m < K.length := by simpa using h2
    have hne : ¬ keyNorm k = keyNorm K[m] := by
      intro e
      have hp := List.pairwise_iff_getElem.1 hnd
      rcases Nat.lt_or_gt_of_ne hm with hlt | hlt
      · exact hp j m (by simpa using hj) (by simpa using hm') hlt (by simp [hk, e])
      · exact hp m j (by simpa using hm') (by simpa using hj) hlt (by simp [hk, e])
    simp [hm, hne]

/-- キーがまだない要素を足しても、ほかの値の配列は変わらない。 -/
theorem groups_none {l kl K : List Value} (hl : l.length = kl.length) {x k : Value} (hk : keyNorm k ∉ K.map keyNorm) :
    K.map (fun y => HeapObj.arr (groupOf (l ++ [x]) (kl ++ [k]) (keyNorm y))) =
      K.map (fun y => HeapObj.arr (groupOf l kl (keyNorm y))) := by
  apply List.map_congr_left
  intro y hy
  have : ¬ keyNorm k = keyNorm y := fun e => hk (List.mem_map.2 ⟨y, hy, e.symm⟩)
  simp [groupOf_snoc hl, this]

theorem heap_set_tail {h r : Heap} {o o' : HeapObj} {j : Nat} :
    (h ++ o :: r).set (h.length + 1 + j) o' = h ++ o :: r.set j o' := by
  rw [List.set_append_right _ _ (by omega)]
  simp [show h.length + 1 + j - h.length = j + 1 by omega]

/-- 値の配列の `j` 番目に `x` を足した後のヒープ（キーがもう出ている要素を足す1歩）。 -/
theorem groupHeap_found {h : Heap} {l kl : List Value} (hll : l.length = kl.length) {j : Nat}
    (hj : j < (uniqByL keyNorm kl).length) {x k : Value} (hk : keyNorm (uniqByL keyNorm kl)[j] = keyNorm k) :
    (h ++ groupHeap h.length l kl).set (h.length + 1 + j) (.arr (groupOf l kl (keyNorm (uniqByL keyNorm kl)[j]) ++ [x])) =
      h ++ groupHeap h.length (l ++ [x]) (kl ++ [k]) := by
  have hkm : keyNorm k ∈ (uniqByL keyNorm kl).map keyNorm := List.mem_map.2 ⟨_, List.getElem_mem hj, hk⟩
  simp only [groupHeap, uniqByL_snoc, hkm, ite_true, heap_set_tail]
  rw [groups_set hll (uniqByL_keys_nodup keyNorm kl) hj hk]

/-- キーがまだない要素を足した後のヒープ（新しい値の配列を末尾に置き、Hash に組を足す1歩）。 -/
theorem groupHeap_new {h : Heap} {l kl : List Value} (hll : l.length = kl.length) {x k : Value}
    (hk : keyNorm k ∉ (uniqByL keyNorm kl).map keyNorm) :
    (h ++ groupHeap h.length l kl ++ [HeapObj.arr [x]]).set h.length
        (HeapObj.hash (groupEntries h.length (uniqByL keyNorm kl) ++
          [(k, Value.ref "Array" (h.length + 1 + (uniqByL keyNorm kl).length))]) .nil 0) =
      h ++ groupHeap h.length (l ++ [x]) (kl ++ [k]) := by
  rw [groupHeap, groupHeap, uniqByL_snoc]
  simp only [hk, ite_false]
  rw [List.map_append, groups_none hll hk, groupEntries_snoc]
  simp [groupOf_snoc hll, groupOf_eq_nil hk]

/-! ## 組み込みの Array の `group_by` -/

/-- `group_by` の本体（`enumMoreMethods` の `group_by`）。 -/
def groupByBodyE : Expr :=
  enumNeedBlockE "group_by" (enumFoldE (.hash [.nil])
    (.seq (.assign enumY (.yield [.var enumX]))
      (.seq (.assign enumW (.send (.var enumR) "[]" [.var enumY]))
        (.ite (.isA (.var enumW) "Array") (enumPushE enumW (.var enumX))
          (.send (.var enumR) "[]=" [.var enumY, .arr [.var enumX]])))))

theorem builtinEnumTarget_arrGroupBy :
    builtinEnumTarget? "Array#group_by&" = some (enumMethod "Array" "group_by" [] [] groupByBodyE, true) := by
  kernel_rfl

-- Range の本体の表に3つ足したあと、表を引く simp が既定の上限を越えるようになった（docs/decisions/2026-12-13-range-minmax-n.md）
set_option maxHeartbeats 400000 in
/-- **組み込みの Array の `group_by`（状態を変えないブロック、`eql?` で比べる）**: ブロックが状態を変えずに要素 `x` について
Hash のキーにできる種類の値（`hashKeyLike`。NaN はキーの列の中に多くても1つ）`q x` を返すなら、`group_by` は新しい Hash
（ヒープの末尾）を返し、その後ろにキーがはじめて出た順の値の配列を置く（`groupHeap`）。Hash のキーは `uniqByL keyNorm (xs.map q)`
（-0.0 と 0.0 は同じキーで、先に出たほう）、`j` 番目のキーの値は番地 `st.heap.length + 1 + j` の配列で、中身はキーが `eql?` で
同じ要素を元の順に並べたもの（`groupOf`）。出力は変えない。 -/
theorem arr_group_by_eql_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#group_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hkey : ∀ x ∈ xs, hashKeyLike (q x) = true) (hnan : (xs.map q).countP isNaNKey ≤ 1) :
    table ms (k + 1) (blockName (methodKey "Array" "group_by")) [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ groupHeap st.heap.length xs (xs.map q) }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGroupBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [groupByBodyE, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE, enumPushE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE]
  generalize hB : Expr.ite _ _ _ = B
  have key : ∃ S, denote (table ms k) B c
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Hash" st.heap.length), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ groupHeap st.heap.length xs (xs.map q) ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      denoteArgs_cons, blockGivenM_run, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
    rw [sendBlock_array]
    generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
    let L := st.heap.length
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ groupHeap L (xs.take i) ((xs.take i).map q) ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Hash" L) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc'⟩
      subst hBK
      let l := xs.take i
      let kl := (xs.take i).map q
      let K := uniqByL keyNorm kl
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hll : l.length = kl.length := by simp [l, kl]
      have hin : hashKeyIn (groupEntries L K) (q xs[i]) = true := by
        have := hashKeyIn_of_prefix (ks := xs.map q) (fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hkey x hx) hnan (i := i) (by simpa using hi) (Z := groupEntries L K)
          (fun p hp => by
            have h1 : p.1 ∈ (groupEntries L K).map Prod.fst := List.mem_map_of_mem hp
            rw [groupEntries, mapIdx_fst] at h1
            have h2 := (uniqByL_sublist _ _).subset h1
            simpa [kl, List.map_take] using h2)
        simpa using this
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf
      have hr2 : List.lookup "%r" ((s.env.set "%x" xs[i]).set "%y" (q xs[i])) = some (.ref "Hash" L) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
      have hhg : hashGet s.heap L = some (groupEntries L K, .nil, 0) := by
        rw [hsh]; simp [hashGet, L, groupHeap, K, kl]
      have hm' : List.lookup "%block" s.env = some (.bool true) := hm
      have hsnoc : xs.take (i + 1) = l ++ [xs[i]] := take_succ_snoc hi
      have hksnoc : (xs.take (i + 1)).map q = kl ++ [q xs[i]] := by rw [hsnoc, List.map_append]; rfl
      rcases hashLookup_mapIdx K (fun j => .ref "Array" (L + 1 + j)) (q xs[i]) with ⟨j, hj, hk, hv⟩ | ⟨hn, hv⟩
      · have hv' : hashLookup (groupEntries L K) (q xs[i]) = some (.ref "Array" (L + 1 + j)) := hv
        have hkm : keyNorm (q xs[i]) ∈ K.map keyNorm := List.mem_map.2 ⟨K[j], List.getElem_mem hj, hk⟩
        have harr : arrGet s.heap (L + 1 + j) = some (groupOf l kl (keyNorm K[j])) := by
          rw [hsh]
          simp only [groupHeap, arrGet, L]
          rw [List.getElem?_append_right (by omega), show st.heap.length + 1 + j - st.heap.length = j + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj]
          rfl
        have hisa : "Array" ∈ classAncestors (Value.ref "Array" (L + 1 + j)).className := by simp [Value.className, classAncestors]
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumW, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, dispatch, dispatchO,
          enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hv', isAVH, isAV, reservedClassNames, arraySendO, harr,
          St.setHeap, handleO, excO, hisa, lookup_set_ite, hr]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsh, hsnoc, List.map_append]
          exact groupHeap_found hll hj hk
        all_goals simp only [restoreVars, hx, hy, hc']
        all_goals simp only [lookup_filter_ite, lookup_set_ite]
        all_goals simp [hr, hm', blockMarker]
      · have hv' : hashLookup (groupEntries L K) (q xs[i]) = none := hv
        have hkm : keyNorm (q xs[i]) ∉ K.map keyNorm := hn
        have hhg2 : hashGet (s.heap ++ [.arr [xs[i]]]) L = some (groupEntries L K, .nil, 0) := by
          rw [hsh]; simp [hashGet, L, groupHeap, K, kl]
        have hins : hashInsert (groupEntries L K) (q xs[i]) (.ref "Array" s.heap.length) =
            groupEntries L K ++ [(q xs[i], .ref "Array" (L + 1 + K.length))] := by
          have hlen : s.heap.length = L + 1 + K.length := by
            rw [hsh]; simp [groupHeap, L, K, kl]; omega
          rw [hlen]; simp [hashInsert, hv']
        have hnil : isAVH s.heap Value.nil "Array" = false := by
          have : ¬"Array" ∈ classAncestors Value.nil.className := by decide
          simp [isAVH, isAV, reservedClassNames, this]
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumW, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, dispatch, dispatchO,
          enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hr2, hv', hnil, arrLit, allocO, hhg2, hins,
          St.setHeap, handleO, excO, lookup_set_ite, hr]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_⟩
        · show List.set (s.heap ++ _) L _ = _
          rw [hsh, hsnoc, List.map_append]
          exact groupHeap_new hll hkm
        all_goals simp only [restoreVars, hx, hy, hc']
        all_goals simp only [lookup_filter_ite, lookup_set_ite]
        all_goals simp [hr, hm', blockMarker]
    let E0 : Env := [("%r", Value.ref "Hash" L), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
      ⟨by simp [groupHeap, groupEntries, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
    simp only [E0, L] at h
    rw [h]
    refine ⟨s', ?_, hso, ?_, hsf⟩
    · simp [bindO, hr, L]
    · rw [hsh, List.take_of_length_le (Nat.le_refl _)]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases S; simp_all

end SpinelSem
