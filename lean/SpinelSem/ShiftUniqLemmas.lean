import SpinelSem.ArrayIndexLemmas
import SpinelSem.RangeHashWhileLemmas

/-!
# ブロックつきの Array#uniq・Array#delete の一般の仕様と Array#shift

docs/decisions/2026-12-03-shift-uniq-block.md。

- `uniqByL`: 前から見て、ブロックの値（キー）がはじめて出た要素だけを残した列（`Array#uniq { ... }` の結果）
- `arr_uniq_blk_call`: ブロックつきの `uniq`。ブロックが状態を変えずに要素 `x` について Hash のキーにできる値 `q x` を返すなら、
  結果は `uniqByL q xs` の新しい配列。キーの列 `(uniqByL q xs).map q` には同じものが2度出ず（`uniqByL_keys_nodup`）、
  元のどの要素のキーも結果のどれかのキーと同じ（`uniqByL_covers`）
- `arr_delete_blk_int_call`: Integer の配列のブロックつきの `delete(n)`。`n` があればブロックを呼ばずに取り除き、
  なければ状態を変えずにブロックの値を返す
- `arr_shift_run`・`arr_shift_n_run`: `shift`・`shift(n)`
- docs/decisions/2026-12-05-stateful-uniq.md: 状態を変えるブロックの `uniq`（`arr_uniq_blk_inv`。結果はキーの列を別に
  与えた `uniqKeysL`）と、要素が1つ以下の `arr_uniq_blk_short`。`arr_uniq_blk_call` はこの2つの系
- docs/decisions/2026-12-05-uniq-mutating-block.md: 元の配列も書き換えうるブロックの `uniq`（`arr_uniq_blk_mut_inv`。
  `each` が `i` 番目に読む要素の列を与える）。`arr_uniq_blk_eql_inv` はこの系
-/

namespace SpinelSem


/-! ## キーではじめて出た要素だけを残す列 -/

/-- 末尾に1つずつ足していく形の帰納法。 -/
theorem listSnocInd {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l x, motive l → motive (l ++ [x])) (l : List α) : motive l := by
  have : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x r ih => simpa using snoc _ x ih
  simpa using this l.reverse

/-- `uniqByL` の1歩: キーの列と結果の列の組に要素 `x` を足す。 -/
def uniqByStep {α β : Type} [DecidableEq β] (f : α → β) (acc : List β × List α) (x : α) : List β × List α :=
  if f x ∈ acc.1 then acc else (acc.1 ++ [f x], acc.2 ++ [x])

/-- `uniqByL` の途中の組（これまでに出たキーの列と、結果の列）。 -/
def uniqByAcc {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : List β × List α :=
  xs.foldl (uniqByStep f) ([], [])

/-- 前から見て、キー `f x` がはじめて出た要素だけを残した列（`Array#uniq { |x| f(x) }` の結果）。 -/
def uniqByL {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : List α := (uniqByAcc f xs).2

theorem uniqByAcc_snoc {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (x : α) :
    uniqByAcc f (l ++ [x]) = uniqByStep f (uniqByAcc f l) x := by
  simp [uniqByAcc, List.foldl_append]

/-- 途中の組のキーの列は、結果の列のキーを並べたもの。 -/
theorem uniqByAcc_fst {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    (uniqByAcc f xs).1 = (uniqByL f xs).map f := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    simp only [uniqByL] at ih ⊢
    rw [uniqByAcc_snoc]
    unfold uniqByStep
    split <;> simp [ih]

theorem uniqByL_snoc {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (x : α) :
    uniqByL f (l ++ [x]) = if f x ∈ (uniqByL f l).map f then uniqByL f l else uniqByL f l ++ [x] := by
  have h := uniqByAcc_fst f l
  simp only [uniqByL] at h ⊢
  rw [uniqByAcc_snoc]
  unfold uniqByStep
  simp only [h]
  split <;> simp_all

/-- 結果の列のキーには同じものが2度出ない。 -/
theorem uniqByL_keys_nodup {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : ((uniqByL f xs).map f).Nodup := by
  induction xs using listSnocInd with
  | nil => simp [uniqByL, uniqByAcc]
  | snoc l x ih =>
    rw [uniqByL_snoc]
    split
    · exact ih
    · next h => rw [List.map_append, List.nodup_append]; simp_all

/-- 結果の列は元の列の部分列（順を保って要素を選んだもの）。 -/
theorem uniqByL_sublist {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : (uniqByL f xs).Sublist xs := by
  induction xs using listSnocInd with
  | nil => simp [uniqByL, uniqByAcc]
  | snoc l x ih =>
    rw [uniqByL_snoc]
    split
    · exact ih.trans (List.sublist_append_left _ _)
    · exact ih.append (List.Sublist.refl _)

/-- 元の列のどの要素についても、結果の列に同じキーの要素がある。 -/
theorem uniqByL_covers {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : ∀ x ∈ xs, ∃ y ∈ uniqByL f xs, f y = f x := by
  induction xs using listSnocInd with
  | nil => simp
  | snoc l x ih =>
    intro z hz
    rw [uniqByL_snoc]
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨y, hy, hfy⟩ := ih z hz
      split
      · exact ⟨y, hy, hfy⟩
      · exact ⟨y, List.mem_append_left _ hy, hfy⟩
    · simp at hz; subst hz
      split
      · next h => obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h; exact ⟨y, hy, hfy⟩
      · exact ⟨z, by simp, rfl⟩

theorem uniqByL_short {α β : Type} [DecidableEq β] (f : α → β) {xs : List α} (h : xs.length ≤ 1) : uniqByL f xs = xs := by
  match xs, h with
  | [], _ => rfl
  | [x], _ => simp [uniqByL, uniqByAcc, uniqByStep]

/-- 値で比べるキー（`hashKeyLike`）では、ユーザーの `hash`・`eql?` を呼ばない。 -/
theorem ownKeyArg_keyLike {k : Value} (hk : hashKeyLike k = true) (h : Heap) (vs : List Value) : ownKeyArg h (k :: vs) = false := by
  cases k <;> simp_all [hashKeyLike, hashKeyOk]

theorem ownKeyArg_keyIn {es : List (Value × Value)} {k : Value} (hk : hashKeyIn es k = true) (h : Heap) (vs : List Value) :
    ownKeyArg h (k :: vs) = false := by
  simp only [hashKeyIn, Bool.and_eq_true] at hk
  exact ownKeyArg_keyLike hk.1 h vs

/-- キーを要素そのものにすると、ブロックなしの `uniqL` と同じ。 -/
theorem uniqByL_id {α : Type} [DecidableEq α] (xs : List α) : uniqByL id xs = uniqL xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [uniqByL_snoc, uniqL_snoc, ih]; simp

/-- 要素を `g` で写してから `q` をキーにするのは、キー `q ∘ g` で選んでから写すのと同じ。 -/
theorem uniqByL_map {α γ β : Type} [DecidableEq β] (q : γ → β) (g : α → γ) (xs : List α) :
    uniqByL q (xs.map g) = (uniqByL (q ∘ g) xs).map g := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [List.map_append, List.map_singleton, uniqByL_snoc, uniqByL_snoc, ih, List.map_map]
    by_cases hm : (q ∘ g) x ∈ (uniqByL (q ∘ g) l).map (q ∘ g)
    · have hm' : q (g x) ∈ List.map (q ∘ g) (uniqByL (q ∘ g) l) := hm
      simp only [hm, hm', ite_true]
    · have hm' : q (g x) ∉ List.map (q ∘ g) (uniqByL (q ∘ g) l) := hm
      simp only [hm, hm', ite_false, List.map_append, List.map_singleton]

/-- キーを1対1の関数 `h` で写しても、選ばれる要素は同じ。 -/
theorem uniqByL_comp_inj {α β δ : Type} [DecidableEq β] [DecidableEq δ] (h : β → δ) (hh : ∀ a b, h a = h b → a = b)
    (f : α → β) (xs : List α) : uniqByL (h ∘ f) xs = uniqByL f xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [uniqByL_snoc, uniqByL_snoc, ih]
    have : (h ∘ f) x ∈ (uniqByL f l).map (h ∘ f) ↔ f x ∈ (uniqByL f l).map f := by
      simp only [List.mem_map, Function.comp]
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, hh _ _ e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, by rw [e]⟩⟩
    by_cases hm : f x ∈ (uniqByL f l).map f
    · have hm' := this.2 hm
      simp only [hm, hm', ite_true]
    · have hm' : (h ∘ f) x ∉ (uniqByL f l).map (h ∘ f) := fun h' => hm (this.1 h')
      simp only [hm, hm', ite_false]


/-! ## `eql?` で比べる uniq（docs/decisions/2026-12-05-float-hash-keys.md） -/

/-- キーの関数が列の上で同じなら、選ばれる要素も同じ。 -/
theorem uniqByL_congr {α β : Type} [DecidableEq β] {f g : α → β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    uniqByL f xs = uniqByL g xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    have ih' := ih (fun y hy => h y (List.mem_append_left _ hy))
    rw [uniqByL_snoc, uniqByL_snoc, ← ih']
    have hx : f x = g x := h x (by simp)
    have hm : (uniqByL f l).map f = (uniqByL f l).map g :=
      List.map_congr_left (fun y hy => h y (List.mem_append_left _ ((uniqByL_sublist f l).subset hy)))
    rw [hx, hm]

/-- NaN が多くても1つの列で、`i` 番目が NaN なら、それより前に NaN はない。 -/
theorem nan_before_none {ks : List Value} (h : ks.countP isNaNKey ≤ 1) {i : Nat} (hi : i < ks.length)
    (hn : isNaNKey ks[i] = true) : ∀ v ∈ ks.take i, isNaNKey v = false := by
  rw [← List.take_append_drop i ks, List.countP_append, List.drop_eq_getElem_cons hi, List.countP_cons] at h
  simp only [hn, ite_true] at h
  have h0 : (ks.take i).countP isNaNKey = 0 := by omega
  intro v hv
  simpa using List.countP_eq_zero.1 h0 v hv

/-- **組み込みの Array の `uniq`（ブロックなし、`eql?` で比べる）**: 要素がどれも Hash のキーにできる種類の値
（`hashKeyLike`: Integer・String・Symbol・nil・true・false・Float）で、NaN が多くても1つなら、`uniq` は前から見て `eql?` で
はじめて出た要素だけを残した列 `uniqByL keyNorm xs`（-0.0 と 0.0 は同じとみなし、先に出たほうを残す）の新しい配列を返す。
出力は変えず、ヒープは末尾が伸びる（長さが2以上なら、作業用の Hash と結果の配列）だけ。NaN が2つあると、同じオブジェクトか
どうかで結果が変わる（CRuby）ので前提で除く。 -/
theorem arr_uniq_eql_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#uniq") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1) :
    ∃ t a, table ms (k + 1) (methodKey "Array" "uniq") [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧ arrGet (st.heap ++ t) a = some (uniqByL keyNorm xs) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrUniqNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [aryUniqM, enumUniqE, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, enumPushE]
  generalize hB : Expr.ite _ _ _ = B
  have key : ∃ t a S, denote (table ms k) B c { env := [(selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Array" a), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ t ∧ arrGet (st.heap ++ t) a = some (uniqByL keyNorm xs) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
      dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha]
    by_cases hs : (xs.length : Int) ≤ 1
    · refine ⟨[.arr xs], st.heap.length,
        { env := [("self", .ref "Array" b)], out := st.out, heap := st.heap ++ [.arr xs], frames := st.frames }, ?_⟩
      have hs' : xs.length ≤ 1 := by omega
      simp [hs, allocO, uniqByL_short keyNorm hs']
    · simp only [hs, ite_false]
      simp [hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, List.lookup, hashKeyLike, hashKeyOk, isNaNKey]
      rw [sendBlock_array]
      generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
      let L := st.heap.length
      let U : Nat → List Value := fun i => uniqByL keyNorm (xs.take i)
      let I : Nat → St → Prop := fun i s =>
        s.heap = st.heap ++ [.hash ((U i).map (fun y => (y, .bool true))) .nil 0, .arr (U i)] ∧ s.out = st.out ∧
        s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" (L + 1)) ∧
        List.lookup "%s" s.env = some (.ref "Hash" L) ∧ List.lookup blockMarker s.env = none ∧
        List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
      have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
        intro i hi s ⟨hsh, hso, hsf, hr, hS, hm, hx, hy, hc'⟩
        subst hBK
        have hxi : xs[i] ∈ xs := List.getElem_mem hi
        have hin : hashKeyIn ((U i).map (fun y => (y, Value.bool true))) xs[i] = true := by
          simp only [hashKeyIn, hkey _ hxi, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp]
          intro hn
          have hb := nan_before_none hnan hi hn
          simp only [hasNaNKey, List.any_eq_false, List.mem_map]
          rintro _ ⟨y, hy, rfl⟩
          simpa using hb y ((uniqByL_sublist keyNorm _).subset hy)
        have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = none := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hS2 : List.lookup "%s" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some (.ref "Hash" L) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
        have hr2 : List.lookup "%r" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some (.ref "Array" (L + 1)) := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
        have hhg : hashGet s.heap L = some ((U i).map (fun y => (y, .bool true)), .nil, 0) := by
          rw [hsh]; simp [hashGet, L]
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, dispatch, dispatchO, enumFallback,
          builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyLike (hkey _ hxi), hashSendO, hhg, hin, hashLookup_map_pair, hS2, hr2]
        have hx2 : List.lookup "%x" ((s.env.set "%x" xs[i]).set "%y" xs[i]) = some xs[i] := by
          rw [lookup_set_ne _ _ (by decide), lookup_set_self]
        have hU : U (i + 1) = if keyNorm xs[i] ∈ (U i).map keyNorm then U i else U i ++ [xs[i]] := by
          simp only [U]; rw [take_succ_snoc hi, uniqByL_snoc]
        have hm' : List.lookup "%block" s.env = none := hm
        by_cases hmem : keyNorm xs[i] ∈ (U i).map keyNorm
        · have hmem' := hmem
          simp only [List.mem_map] at hmem'
          simp only [hmem', ite_true]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsh, hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
        · have hmem' := hmem
          simp only [List.mem_map] at hmem'
          simp only [hmem', ite_false]
          have hins : hashInsert ((U i).map (fun y => (y, Value.bool true))) xs[i] (.bool true) =
              ((U i ++ [xs[i]]).map (fun y => (y, Value.bool true))) := by
            simp [hashInsert, hashLookup_map_pair, hmem]
          simp only [hx2, hins, St.setHeap, hsh, Option.getD_some]
          simp only [L]
          simp only [heap_set_pair1]
          simp [arraySendO, St.setHeap, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hU]; simp [hmem]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          all_goals simp [hr, hS, hm', blockMarker]
      let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("self", Value.ref "Array" b)]
      have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
        ⟨by simp [U, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
        each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
      simp only [E0, L] at h
      rw [h]
      refine ⟨[.hash ((U xs.length).map (fun y => (y, .bool true))) .nil 0, .arr (U xs.length)], L + 1, s', ?_⟩
      simp [bindO, hr, hso, hsh, U, L]
  obtain ⟨t, a, S, h1, h2, h3, h4⟩ := key
  refine ⟨t, a, ?_, h4⟩
  rw [h1]; cases S; simp_all

/-- **組み込みの Array の `uniq`**（ブロックなし。`rb_ary_uniq`）: 要素がどれも Hash のキーにできる値（`hashKeyOk`: Integer・String・
Symbol・nil・true・false、NaN でも -0.0 でもない Float）なら、`uniq` は前から見てはじめて出た要素だけを残した列 `uniqL xs` の
新しい配列を返す。出力は変えず、ヒープは末尾が伸びる（長さが2以上なら、作業用の Hash と結果の配列）だけ。
`arr_uniq_eql_call` の系（主張は前のまま。ArrayIndexLemmas.lean から移した）。 -/
theorem arr_uniq_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#uniq") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyOk x = true) :
    ∃ t a, table ms (k + 1) (methodKey "Array" "uniq") [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧ arrGet (st.heap ++ t) a = some (uniqL xs) := by
  obtain ⟨t, a, h1, h2⟩ := arr_uniq_eql_call (k := k) hms ha hfuel (fun x hx => hashKeyLike_of_ok (hkey x hx))
    (by rw [List.countP_eq_zero.2 (fun x hx => by simp [isNaNKey_of_ok (hkey x hx)])]; omega)
  refine ⟨t, a, h1, ?_⟩
  rw [h2, show uniqByL keyNorm xs = uniqByL id xs from uniqByL_congr (fun x hx => keyNorm_of_ok (hkey x hx)), uniqByL_id]

/-! ## ブロックつきの Array#uniq -/

theorem builtinEnumTarget_arrUniq : builtinEnumTarget? "Array#uniq&" = some (aryUniqM, true) := by
  kernel_rfl

/-- キーの列 `ks` を要素の列 `xs` と並べて与え、キーがはじめて出た位置の要素だけを残した列。ブロックの値が呼んだときの状態で
決まる `uniq { ... }`の結果で、キーが要素の関数なら `uniqByL` と同じ（`uniqKeysL_map`）。 -/
def uniqKeysL {α β : Type} [DecidableEq β] (xs : List α) (ks : List β) : List α :=
  (uniqByL Prod.snd (xs.zip ks)).map Prod.fst

theorem uniqKeysL_map {α β : Type} [DecidableEq β] (q : α → β) (xs : List α) : uniqKeysL xs (xs.map q) = uniqByL q xs := by
  have : xs.zip (xs.map q) = xs.map (fun x => (x, q x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [uniqKeysL, this, uniqByL_map, List.map_map]
  have hc : (Prod.snd ∘ fun x => (x, q x)) = q := rfl
  rw [hc, show (Prod.fst ∘ fun x => (x, q x)) = id from rfl, List.map_id]

/-- `uniq` の本体（`enumUniqE`）が `each` に渡すブロックの本体。 -/
def uniqBodyE : Expr :=
  .seq (.assign enumY (.ite .blockGiven (.yield [.var enumX]) (.var enumX)))
    (.ite (.send (.var enumS) "key?" [.var enumY]) .nil
      (.seq (.send (.var enumS) "[]=" [.var enumY, .bool true]) (enumPushE enumR (.var enumX))))

theorem uniqBodyE_hasProcRet : uniqBodyE.hasProcRet = false := rfl

theorem enumUniqE_eq : enumUniqE = .seq (.assign enumS (.hash [.nil])) (enumFoldE (.arr []) uniqBodyE) := rfl

/-- `uniq` の繰り返しの途中の状態: 作業用の Hash（番地 `L`）のキーはこれまでのキーの列、結果の配列（番地 `L + 1`）はこれまで残した要素の列。 -/
def UniqInv (L : Nat) (U : List (Value × Value)) (s : St) : Prop :=
  s.heap[L]? = some (.hash ((U.map Prod.snd).map (fun y => (y, .bool true))) .nil 0) ∧
  s.heap[L + 1]? = some (.arr (U.map Prod.fst)) ∧
  List.lookup "%r" s.env = some (.ref "Array" (L + 1)) ∧
  List.lookup "%s" s.env = some (.ref "Hash" L) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
  List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none

/-- 要素 `x` をキー `key` で受けたあとの、残した要素とキーの組の列。 -/
def uniqStep (U : List (Value × Value)) (x key : Value) : List (Value × Value) :=
  if keyNorm key ∈ U.map (keyNorm ∘ Prod.snd) then U else U ++ [(x, key)]

theorem uniq_blk_step {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap} {L : Nat}
    (hL : H0.length ≤ L) (hW : ∀ j, W j → j < H0.length) (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPs : ∀ s j o, P s → (j = L ∨ j = L + 1) → P { s with heap := s.heap.set j o })
    {U : List (Value × Value)} {x key : Value} {s s1 : St} (hI : UniqInv L U s) (hu0 : HeapUpd W H0 s.heap)
    (hin : hashKeyIn ((U.map Prod.snd).map (fun y => (y, .bool true))) key = true)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.ok key, s1)) (henv : s1.env = s.env.set "%x" x)
    (hu : HeapUpd W s.heap s1.heap) (hP : P s1) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call uniqBodyE)).run [x] c s = (.ok v, s2) ∧
      UniqInv L (uniqStep U x key) s2 ∧ HeapUpd W H0 s2.heap ∧ P s2 := by
  obtain ⟨hL0, hL1, hr, hS, hm, hx, hy, hc'⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [uniqBodyE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumS, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc]
  obtain ⟨e', o', h', f'⟩ := s1
  simp only at henv hu hrun
  subst henv
  rw [hrun]
  have hLW : ¬ W L := fun h => by have := hW L h; omega
  have hL1W : ¬ W (L + 1) := fun h => by have := hW _ h; omega
  have hL0' := hu.getElem? hLW hL0
  have hL1' := hu.getElem? hL1W hL1
  have hS2 : List.lookup "%s" ((s.env.set "%x" x).set "%y" key) = some (.ref "Hash" L) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
  have hr2 : List.lookup "%r" ((s.env.set "%x" x).set "%y" key) = some (.ref "Array" (L + 1)) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet h' L = some (((U.map Prod.snd).map (fun y => (y, .bool true))), .nil, 0) := by
    simp [hashGet, hL0']
  have hin' : hashKeyIn (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key = true := by
    rw [← List.map_map]; exact hin
  simp [bindO, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin', hS2]
  have hx2 : List.lookup "%x" ((s.env.set "%x" x).set "%y" key) = some x := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  have hy2 : List.lookup "%y" ((s.env.set "%x" x).set "%y" key) = some key := lookup_set_self _ _ _
  have hm' : List.lookup "%block" s.env = some (.bool true) := hm
  have hlk : hashLookup (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key =
      if keyNorm key ∈ U.map (keyNorm ∘ Prod.snd) then some (.bool true) else none := by
    rw [← List.map_map, hashLookup_map_pair, List.map_map]
  have huu := hu0.trans hu
  simp only [hlk, hy2, hin', Option.getD_some, ite_true, ownKeyArg_keyIn hin, Bool.false_eq_true, ite_false]
  by_cases hmem : keyNorm key ∈ U.map (keyNorm ∘ Prod.snd)
  · simp only [hmem, ite_true]
    simp [handleO, excO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, huu, hPe _ _ hP⟩
    · simpa [uniqStep, hmem] using hL0'
    · simpa [uniqStep, hmem] using hL1'
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]
  · simp only [hmem, ite_false]
    have hins : hashInsert (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key (.bool true) =
        (((U.map Prod.snd) ++ [key]).map (fun y => (y, Value.bool true))) := by
      simp [hashInsert, hlk, hmem]
    have harr : ∀ o, arrGet (h'.set L o) (L + 1) = some (U.map Prod.fst) := by
      intro o; simp [arrGet, hL1']
    simp [hx2, hins, St.setHeap, hr2, arraySendO, harr, handleO, excO, -ownKeyArg, ownKeyArg_keyIn hin]
    have hlt : L + 1 < h'.length := by
      rcases Nat.lt_or_ge (L + 1) h'.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hL1'; cases hL1'
    have hset : ∀ (H : Heap) j o, L ≤ j → HeapUpd W H0 H → HeapUpd W H0 (H.set j o) :=
      fun H j o hj hH => ⟨by simpa using hH.1, fun q hq hw => by
        rw [List.getElem?_set_ne (by omega)]; exact hH.2 q hq hw⟩
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hset _ _ _ (by omega) (hset _ _ _ (Nat.le_refl _) huu),
      hPe _ _ (hPs _ _ _ (hPs _ _ _ hP (.inl rfl)) (.inr rfl))⟩
    · have hlt0 : L < h'.length := by omega
      simp [uniqStep, hmem, hlt0]
    · simp [uniqStep, hmem, hlt]
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]


/-- `uniq` の本体のブロックの1回（例外で止まる形）: 利用者のブロックが例外を起こすと、本体のブロックも同じ例外で止まる。
ヒープと出力は利用者のブロックが止まったときのまま（ローカル変数と `frames` だけ戻す）。 -/
theorem uniq_blk_step_exc {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {L : Nat}
    {U : List (Value × Value)} {x : Value} {s s1 : St} {cl m : String} {r : Value} (hI : UniqInv L U s)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.error (.exc cl m r), s1)) :
    ∃ E F, (blockM [enumX] [enumX, enumY, cmpVar] (denote call uniqBodyE)).run [x] c s =
      (.error (.exc cl m r), { s1 with env := E, frames := F }) := by
  obtain ⟨-, -, -, -, hm, -, -, -⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [uniqBodyE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumS, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc]
  rw [hrun]
  simp [bindO, handleO, excO]

/-- 残した組の列 `Z` のキーが `ks` の先頭 `i` 個なら、`ks[i]` は作業用の Hash で引ける（NaN は列の中に多くても1つ）。 -/
theorem uniq_hin {Z : List (Value × Value)} {ks : List Value} (hkey : ∀ v ∈ ks, hashKeyLike v = true)
    (hnan : ks.countP isNaNKey ≤ 1) {i : Nat} (hi : i < ks.length) (hZ : Z.map Prod.snd = ks.take i) :
    hashKeyIn (((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.snd).map (fun y => (y, .bool true))) ks[i] = true := by
  simp only [hashKeyIn, hkey _ (List.getElem_mem hi), Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp]
  intro hn
  have hb := nan_before_none hnan hi hn
  simp only [hasNaNKey, List.any_eq_false, List.mem_map]
  rintro _ ⟨y, ⟨p, hp, rfl⟩, rfl⟩
  have hp' := (uniqByL_sublist _ _).subset hp
  have : p.2 ∈ ks.take i := by rw [← hZ]; exact List.mem_map_of_mem hp'
  simpa using hb _ this

theorem uniqByL_take_succ {zs ks : List Value} {i : Nat} (hz : i < zs.length) (hk : i < ks.length) :
    uniqByL (keyNorm ∘ Prod.snd) ((zs.zip ks).take (i + 1)) =
      uniqStep (uniqByL (keyNorm ∘ Prod.snd) ((zs.zip ks).take i)) zs[i] ks[i] := by
  have hzk : i < (zs.zip ks).length := by simp; omega
  rw [take_succ_snoc hzk, uniqByL_snoc, List.getElem_zip]; rfl

theorem uniqKeysL_eq (xs ks : List Value) :
    uniqKeysL xs (ks.map keyNorm) = (uniqByL (keyNorm ∘ Prod.snd) (xs.zip ks)).map Prod.fst := by
  rw [uniqKeysL, List.zip_map_right, uniqByL_map, List.map_map]
  rfl

/-- **組み込みの Array の `uniq`（ブロックつき、要素が1つ以下）**: ブロックを呼ばずに、元の列の写しの新しい配列をヒープの末尾に作って返す
（CRuby の `rb_ary_uniq`）。 -/
theorem arr_uniq_blk_short {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#uniq&") (ha : arrGet st.heap b = some xs) (hs : xs.length ≤ 1) :
    table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr xs] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrUniq, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [aryUniqM, enumUniqE, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, enumPushE]
  have hs' : (xs.length : Int) ≤ 1 := by omega
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, blockMarker, hs', allocO]

/-- **組み込みの Array の `uniq`（元の配列も書き換えうるブロック）**: 要素が2つ以上の配列（はじめの中身 `xs0`）について、
`each` が `i` 番目に読む要素を `xs[i]`（`i < N`、`N = xs.length`）とする。CRuby の `rb_ary_uniq` は長さを毎回読み直すので、
ブロックが元の配列 `b` を書き換えると、読む要素も回数も変わる。`i` 番目を渡す前（不変条件 `J i`）に配列の `i` 番目が `xs[i]` で、
`J N` のもとで配列の長さが `N` 以下（そこで終わる）なら、ブロックが `i` 番目の要素を受けて Hash のキーにできる種類の値 `ks[i]`
（`hashKeyLike`。NaN は列の中に多くても1つ）を返し `J i` を `J (i + 1)` に進めるとき、`uniq { ... }` はキーがはじめて出た位置の要素
だけを残した列 `uniqKeysL xs (ks.map keyNorm)` の新しい配列を返し、`J N` が成り立つ。ブロックは呼び出し元の変数（`frames`）・出力・
ヒープの `W` の番地（元の配列 `b` を含めてよい）を書き換え、ヒープの末尾に足してよい。`J` は、ローカル変数（`env`）、ヒープの末尾に
足すこと、作業用の Hash と結果の配列の番地（`st.heap.length` とその次）の書き換えで変わらないものにする。
元の配列を書き換えないなら `arr_uniq_blk_eql_inv` になる。 -/
theorem arr_uniq_blk_mut_inv {ms : Methods} {k b : Nat} {xs0 xs ks : List Value} {c : Ctx} {st : St} {ub : Blk}
    {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Array#uniq&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs0) (h2 : 2 ≤ xs0.length)
    (hfuel : xs.length < c.fuel)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ zs, arrGet s.heap b = some zs ∧ zs[i]? = some xs[i])
    (hend : ∀ s, J xs.length s → HeapUpd W st.heap s.heap → ∃ zs, arrGet s.heap b = some zs ∧ zs.length ≤ xs.length)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs (ks.map keyNorm)) ∧ J xs.length s' := by
  obtain ⟨h1, h2', h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2' h3 ⊢
  simp [invokeO, h1, h2', h3, procCallName, builtinEnumTarget_arrUniq, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [aryUniqM, enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, uniqBodyE_hasProcRet]
  have hs : ¬ (xs0.length : Int) ≤ 1 := by omega
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, blockMarker, hs]
  simp [hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, List.lookup, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_array]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) uniqBodyE)).run ws c s) = BK
  let L := st.heap.length
  let U : Nat → List (Value × Value) := fun i => uniqByL (keyNorm ∘ Prod.snd) ((xs.zip ks).take i)
  let I : Nat → St → Prop := fun i s => UniqInv L (U i) s ∧ HeapUpd W st.heap s.heap ∧ J i s
  have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s ⟨hI, hu, hJ⟩
    subst hBK
    obtain ⟨s1, hrun, henv, hu1, hJ1⟩ := hblk i hi { s with env := s.env.set "%x" xs[i] } (hJe _ _ _ hJ) hu
    have hik : i < ks.length := by omega
    obtain ⟨v, s2, h, hI2, hu2, hJ2⟩ := uniq_blk_step (call := table ms k) hc (L := L) (Nat.le_refl _) hW (J (i + 1))
      (hJe _) (hJs _) hI hu (uniq_hin hkey hnan hik (by simp [List.map_snd_zip, hlen])) hrun henv hu1 hJ1
    refine ⟨v, s2, h, ?_, hu2, hJ2⟩
    rwa [show U (i + 1) = _ from uniqByL_take_succ hi hik]
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.ref "Array" b)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
    ⟨⟨by simp [U, uniqByL, uniqByAcc, L], by simp [U, uniqByL, uniqByAcc, L], rfl, rfl, rfl, rfl, rfl, rfl⟩,
      HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  have hE := each_arr_mut (mode := c.mode) (N := xs.length) I (fun _ _ => False)
      (fun i hi s hI => by
        obtain ⟨zs, hz, hx⟩ := hcur i hi s hI.2.2 hI.2.1
        obtain ⟨v, s', h, h'⟩ := hstep i hi s hI
        exact ⟨zs, xs[i], hz, hx, .inl ⟨v, s', h, h'⟩⟩)
      (fun s hI => hend s hI.2.2 hI.2.1) hfuel h0
  obtain ⟨s', h, ⟨-, hL1, hr, -⟩, hu, hJ⟩ := hE.resolve_right (fun ⟨_, _, _, hf⟩ => hf)
  simp only [E0, L] at h
  rw [h]
  have hUn : U xs.length = uniqByL (keyNorm ∘ Prod.snd) (xs.zip ks) := by
    simp only [U]; rw [List.take_of_length_le (by simp; omega)]
  refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := s'.frames }, by simp [bindO, hr, L], rfl, hu, ?_,
    hJe _ _ _ hJ⟩
  simp [arrGet, hL1, hUn, uniqKeysL_eq, L]
/-- **組み込みの Array の `uniq`（状態を変えるブロック、`eql?` で比べる）**: 要素が2つ以上の配列 `xs` について、
ブロックが `i` 番目の要素を受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、不変条件 `J i` を `J (i + 1)` に進めるなら、`uniq { ... }` はキーがはじめて出た位置の
要素だけを残した列 `uniqKeysL xs (ks.map keyNorm)`（-0.0 と 0.0 は同じキー）の新しい配列を返し、`J xs.length` が成り立つ。ブロックは呼び出し元の変数（`frames`）・出力・
ヒープの `W` の番地を書き換え、ヒープの末尾に足してよい。`W` には元の配列の番地 `b` を入れない（入れる形は `arr_uniq_blk_mut_inv`）。
`J` は、ローカル変数（`env`）、ヒープの末尾に足すこと、作業用の Hash と結果の配列の番地（`st.heap.length` とその次）の書き換えで
変わらないものにする。ブロックが状態を変えないなら `arr_uniq_blk_call` になる。`arr_uniq_blk_mut_inv` の系（主張は前のまま）。 -/
theorem arr_uniq_blk_eql_inv {ms : Methods} {k b : Nat} {xs ks : List Value} {c : Ctx} {st : St} {ub : Blk}
    {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Array#uniq&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (h2 : 2 ≤ xs.length) (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length ∧ j ≠ b)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs (ks.map keyNorm)) ∧ J xs.length s' := by
  have hbW : ¬ W b := fun hb => (hW b hb).2 rfl
  exact arr_uniq_blk_mut_inv hms hc ha h2 hfuel hlen hkey hnan (fun j hj => (hW j hj).1) hJe hJa hJs hJ0
    (fun i hi s _ hu => ⟨xs, hu.arrGet hbW ha, List.getElem?_eq_getElem hi⟩)
    (fun s _ hu => ⟨xs, hu.arrGet hbW ha, Nat.le_refl _⟩) hblk
/-- **組み込みの Array の `uniq`（状態を変えるブロック）**: `arr_uniq_blk_eql_inv` で、キーがどれも `hashKeyOk`（NaN でも
-0.0 でもない）の場合。結果はキーがはじめて出た位置の要素だけを残した列 `uniqKeysL xs ks`。`arr_uniq_blk_eql_inv` の系
（主張は前のまま）。 -/
theorem arr_uniq_blk_inv {ms : Methods} {k b : Nat} {xs ks : List Value} {c : Ctx} {st : St} {ub : Blk}
    {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Array#uniq&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (h2 : 2 ≤ xs.length) (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyOk v = true)
    (hW : ∀ j, W j → j < st.heap.length ∧ j ≠ b)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs ks) ∧ J xs.length s' := by
  have hks : ks.map keyNorm = ks := by
    conv => rhs; rw [← List.map_id ks]
    exact List.map_congr_left (fun v hv => keyNorm_of_ok (hkey v hv))
  have h := arr_uniq_blk_eql_inv (k := k) hms hc ha hfuel h2 hlen (fun v hv => hashKeyLike_of_ok (hkey v hv))
    (by rw [List.countP_eq_zero.2 (fun v hv => by simp [isNaNKey_of_ok (hkey v hv)])]; omega) hW hJe hJa hJs hJ0 hblk
  rwa [hks] at h

/-- **組み込みの Array の `uniq`（ブロックつき）**: ブロックが状態を変えずに要素 `x` について Hash のキーにできる値（`hashKeyOk`:
Integer・String・Symbol・nil・true・false）`q x` を返すなら、`uniq { ... }` は、キー `q x` がはじめて出た要素だけを残した列
`uniqByL q xs` の新しい配列を返す。出力は変えず、ヒープは末尾が伸びる（長さが2以上なら、作業用の Hash と結果の配列）だけ。
`arr_uniq_blk_short` と `arr_uniq_blk_inv` の系（主張は前のまま）。 -/
theorem arr_uniq_blk_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#uniq&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hkey : ∀ x ∈ xs, hashKeyOk (q x) = true) :
    ∃ t a, table ms (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧ arrGet (st.heap ++ t) a = some (uniqByL q xs) := by
  by_cases hs : xs.length ≤ 1
  · exact ⟨[.arr xs], _, arr_uniq_blk_short hms ha hs, by simp [arrGet, uniqByL_short q hs]⟩
  let J : Nat → St → Prop := fun _ s => s.frames = st.frames ∧ s.out = st.out ∧ ∃ t, s.heap = st.heap ++ t
  obtain ⟨s', hrun, henv, -, hag, hf, ho, t, ht⟩ := arr_uniq_blk_inv (k := k) (ks := xs.map q) (W := fun _ => False) (J := J)
    hms hc ha hfuel (by omega) (by simp) (by simpa using hkey) (fun _ h => h.elim)
    (fun _ _ _ h => h) (fun _ _ t' ⟨h1, h2, t, h3⟩ => ⟨h1, h2, t ++ t', by simp [h3]⟩)
    (fun _ _ j o ⟨h1, h2, t, h3⟩ hj => ⟨h1, h2, by
      rw [h3]; exact set_append_ext (by rcases hj with rfl | rfl <;> omega) o⟩)
    ⟨rfl, rfl, [], by simp⟩
    (fun i hi s ⟨h1, h2, h3⟩ _ => ⟨s, by simpa using hq _ (List.getElem_mem hi) s h1, rfl, HeapUpd.refl _ _, h1, h2, h3⟩)
  refine ⟨t, st.heap.length + 1, ?_, ?_⟩
  · rw [hrun]; cases s'; simp_all
  · rw [← ht, hag, uniqKeysL_map]

/-! ## ブロックつきの Array#delete -/

theorem builtinEnumTarget_arrDeleteBlk : builtinEnumTarget? "Array#delete&" = some (aryDeleteBlkM, true) := by
  kernel_rfl

/-- `%delete_mark(n)`: `delete(n)` と同じで、`n` が要素になければ印 `absentMark` を返す。 -/
theorem arr_delete_mark_int_run {mode : IntMode} {st : St} {a : Nat} {ns : List Int} (h : arrGet st.heap a = some (ns.map .int)) (n : Int) :
    arraySendO mode a "%delete_mark" [.int n] st =
      if n ∈ ns then (.ok (.int n), st.setHeap a (.arr ((ns.filter (fun x => decide (x ≠ n))).map .int))) else (.ok absentMark, st) := by
  have hd : arraySendO mode a "%delete_mark" [.int n] st = aryDeleteMarkO mode a (ns.map .int) (.int n) st := by
    simp only [arraySendO, h]
    rfl
  rw [hd]
  by_cases hn : n ∈ ns <;> simp [aryDeleteMarkO, deleteEqE_ints, hn]

/-- **Integer の配列のブロックつきの `delete(n)`**: `n` が要素にあれば、ブロックを呼ばずに `n` に等しい要素を全部取り除いた列を
その番地に書いて `n` を返す。なければ、ブロックに `n` を渡し、（状態を変えない）ブロックの値 `w` を返す。 -/
theorem arr_delete_blk_int_call {ms : Methods} {k b : Nat} {ns : List Int} {n : Int} {w : Value} {c : Ctx} {st : St} {ub : Blk}
    (hms : NoDef ms "Array#delete&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some (ns.map .int))
    (hq : ∀ s, s.frames = st.frames → ub [.int n] s = (.ok w, s)) :
    table ms (k + 1) (blockName (methodKey "Array" "delete")) [.ref "Array" b, .int n] c st =
      if n ∈ ns then (.ok (.int n), st.setHeap b (.arr ((ns.filter (fun x => decide (x ≠ n))).map .int))) else (.ok w, st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrDeleteBlk, invokeBuiltinO, invokeBlockO, Methods.find?]
  have hdel := arr_delete_mark_int_run (mode := c.mode)
    (st := { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.int n)], out := st.out, heap := st.heap, frames := st.frames }) ha n
  simp [aryDeleteBlkM, enumMethod, withHomeO, catchRetO,
    Expr.hasProcRet, Expr.hasProcRetList, rubym, denote, selfVal, evalSelf, liftE, List.lookup, Env.lookup,
    selfKey, cmpA, blockMarker, denoteArgs_nil, denoteArgs_cons, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, var]
  simp [selfKey, cmpA, blockMarker] at hdel
  have ha1 : ∀ e o f, arrGet (St.heap { env := e, out := o, heap := st.heap, frames := f }) b = some (ns.map .int) := fun _ _ _ => ha
  rw [arrSearchO_ints (ha1 _ _ _), hdel]
  by_cases hn : n ∈ ns
  · simp [hn, bindO, Value.truthy, List.lookup, Env.set, enumR, convO, convKind, convToARecv, nilConvO, sameObj?]
    cases st; simp [St.setHeap]
  · simp [hn, bindO, Value.truthy, List.lookup, Env.set, enumR, convO, convKind, convToARecv, nilConvO, sameObj?, absentMark, yieldM, yieldO, hc, hq,
      blockMarker]

/-! ## Array#shift -/

/-- **`shift`**: 先頭の要素を取り除いた列をその番地に書いて先頭の要素を返す。空なら状態を変えずに nil。 -/
theorem arr_shift_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) :
    arraySendO mode a "shift" [] st =
      match xs with
      | x :: ys => (.ok x, st.setHeap a (.arr ys))
      | [] => (.ok .nil, st) := by
  cases xs <;> simp [arraySendO, h]

/-- **`shift(n)`**（n は 0 以上で `long` に収まる）: 先頭の `n` 個の新しい配列をヒープの末尾に作り、残りの列をその番地に書く。 -/
theorem arr_shift_n_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) {n : Nat}
    (hl : n ≤ 9223372036854775807 := by omega) :
    arraySendO mode a "shift" [.int n] st =
      allocO "Array" (.arr (xs.take n)) (st.setHeap a (.arr (xs.drop n))) := by
  have : ¬ ((n : Int) < 0) := by omega
  simp [arraySendO, h, this, cntLong, (inInt64_iff n).2 (by omega)]

/-- **`shift(n)`**（n は負で `long` に収まる）: ArgumentError。 -/
theorem arr_shift_neg_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) {n : Int}
    (hn : n < 0) (hl : -9223372036854775808 ≤ n := by omega) :
    arraySendO mode a "shift" [.int n] st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  simp [arraySendO, h, hn, cntLong, (inInt64_iff n).2 (by omega)]

end SpinelSem
