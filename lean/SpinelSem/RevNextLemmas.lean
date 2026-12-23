import SpinelSem.ReverseEachLemmas
import SpinelSem.WithIndexLemmas

/-!
# 配列の `reverse_each` の Enumerator の `next`

docs/decisions/2026-12-06-reverse-each-next.md。CRuby の Fiber の中の `rb_ary_reverse_each` は添字を持ち続け、再開のたびに
いまの長さを読み直す（短くなっていたら新しい終わりから続ける）。意味論は、配列の `reverse_each` の Enumerator の `%next_ok`
（`enumrRevSyncE`）でその添字を `@%rj` に覚え、回し直しの位置 `@%pos` を合わせる。

- `RevFib h a b p`: 番地 `a` の Enumerator が配列 `b` の `reverse_each` を覚え、Fiber の状態が `p`
  （`none` はまだ始まっていない、`some j` は最後に添字 `j` の要素を渡した）
- `revStart p L`: いまの長さ `L` のとき、Fiber が次の `len--` の前に持つ添字（`none` なら `L`、`some j` なら `min j L`）。
  0 なら `each` が終わる。正なら次に渡すのは添字 `revStart p L - 1` の要素
- `rev_sync_core`: `%next_ok` は回し直しの位置を合わせ（`RevSynced`）、true を返す
- `enum_next_u_sync`・`enum_next_end_sync`: `enum_next_u`・`enum_next_end_r` の、`%next_ok` が Enumerator 自身の欄を書き換えてよい形
  （旧補題は変えていない）
- `rev_packSeqR`: 配列の `reverse_each` の Enumerator の `%each_pack` は `xs.reverse` を順に渡す（`PackSeqR`）
- `rev_next`・`rev_next_end`: `next` の仕様。`revStart p L = q + 1` なら `xs[q]` を返して状態を `some q` に進め、0 なら StopIteration
- `arr_reverse_each_fib`: ブロックなしの `Array#reverse_each` が作る Enumerator は、Fiber がまだ始まっていない状態
-/

namespace SpinelSem

/-- Fiber が次の `len--` の前に持つ添字。 -/
def revStart : Option Nat → Nat → Nat
  | none, L => L
  | some j, L => min j L

/-- 番地 `a` の Enumerator が、番地 `b` の配列の `reverse_each` を覚え、終わっておらず `peek` で覚えた値もなく、Fiber の状態が `p`。 -/
def RevFib (h : Heap) (a b : Nat) (p : Option Nat) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
    Env.lookup fs enumrMeth = .sym "reverse_each" ∧ Env.lookup fs enumrArg = .nil ∧
    (Env.lookup fs enumrDone).truthy = false ∧ (Env.lookup fs enumrHasPeek).truthy = false ∧
    (match p with
     | none => Env.lookup fs enumrPos = .int 0 ∨ Env.lookup fs enumrPos = .nil
     | some j => (∃ i : Nat, Env.lookup fs enumrPos = .int (i + 1)) ∧ Env.lookup fs enumrRevIdx = .int j)


/-- `%next_ok` が書き換えた欄: 位置 `@%pos` を `pos` に、`rj` があれば `@%rj` をその値にし、ほかの欄は変えない。 -/
def RevSynced (fs fs' : List (String × Value)) (pos : Nat) (rj : Option Nat) : Prop :=
  Env.lookup fs' enumrPos = .int pos ∧
  (match rj with
   | some q => Env.lookup fs' enumrRevIdx = .int q
   | none => Env.lookup fs' enumrRevIdx = Env.lookup fs enumrRevIdx) ∧
  ∀ x, x ≠ enumrPos → x ≠ enumrRevIdx → Env.lookup fs' x = Env.lookup fs x

theorem lookup_filter_two (E : Env) {k1 k2 y : String} (h1 : y ≠ k1) (h2 : y ≠ k2) :
    List.lookup y (List.filter (fun a => a.fst != k1 && a.fst != k2) E) = List.lookup y E := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = k1 ∨ k = k2
    · have hyk : (y == k) = false := by
        rcases hk with rfl | rfl <;> simpa using (by assumption : y ≠ _)
      rcases hk with rfl | rfl <;> simp [List.filter, List.lookup, ih, hyk]
    · have hb : (k != k1 && k != k2) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩
      simp [List.filter, hb, List.lookup, ih]

theorem env_lookup_cons (E : Env) (k y : String) (v : Value) :
    Env.lookup ((k, v) :: E) y = if y = k then v else Env.lookup E y := by
  rw [env_lookup_eq, env_lookup_eq]
  by_cases h : y = k
  · subst h; simp [List.lookup]
  · have hb : (y == k) = false := beq_false_of_ne h
    simp [List.lookup, h, hb]

theorem env_lookup_filter_two (E : Env) {k1 k2 y : String} (h1 : y ≠ k1) (h2 : y ≠ k2) :
    Env.lookup (List.filter (fun a => a.fst != k1 && a.fst != k2) E) y = Env.lookup E y := by
  rw [env_lookup_eq, lookup_filter_two E h1 h2, env_lookup_eq]

set_option hygiene false in
/-- `rev_sync_core` の各場合の後半: ivar の書き込みを開き、書き換えた欄を確かめる。 -/
local macro "rev_sync_fin" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  all_goals simp [ivarSet, ivarSetO, curRef, List.lookup, ctorKey, selfKey, fieldsGet_set_self hal, St.setHeap, catchRetO, hf,
    Functor.map, RubyM.bind, bindO, Function.comp, RubyM.pure, var, Env.set, Env.lookup, binop, binopO, lit, liftE, e1, $xs,*]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals refine ⟨?_, ?_, fun x hx1 hx2 => ?_⟩
  all_goals simp only [enumrPos, enumrRevIdx] at *
  all_goals simp [env_lookup_cons, env_lookup_filter1, env_lookup_filter_two, *]
  all_goals omega))

set_option hygiene false in
local macro "rev_sync_run" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [enumrRevSyncE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, orM, var, assign,
    enumrDone, enumrHasPeek, hd, hpk, denoteArgs_nil, dispatch_array, arraySendO, hb, enumL, enumP, enumQ, Env.set,
    enumrPos, enumrRevIdx, enumrRecv, hrc, evalBinOp_eq, evalBinOp_lt, binop, binopO, lit, liftE, e0, e1, $xs,*]))

/-- **`%next_ok` が Fiber を1歩進める**: 配列の `reverse_each` の Enumerator の `%next_ok` は true を返し、Enumerator の欄だけを
書き換える。`revStart p L = q + 1` なら位置 `@%pos` を `L - 1 - q`（回し直しが添字 `q` の要素で止まる位置）に、`@%rj` を `q` にする。
0 なら位置を `L` にする（回し直しが最後まで回る）。 -/
theorem rev_sync_core {ms : Methods} {k a b : Nat} {p : Option Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hF : RevFib st.heap a b p) (hb : arrGet st.heap b = some xs)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ fs fs', fieldsGet st.heap a = some fs ∧
      table ms (k + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st =
        (.ok (.bool true), { st with heap := st.heap.set a (.fields fs') }) ∧
      (match revStart p xs.length with
       | 0 => RevSynced fs fs' xs.length none
       | q + 1 => RevSynced fs fs' (xs.length - 1 - q) (some q)) := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hdone, hpeek, hp⟩ := hF
  refine ⟨fs, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Hash" ∈ reservedClassNames) = True := by simp; decide
  have r3 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Array" b) "Enumerator" = false := by rfl
  have i2 : isAV (Value.ref "Array" b) "Hash" = false := by rfl
  have i3 : isAV (Value.ref "Array" b) "Array" = true := by rfl
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, hmeth, List.lookup, isAM, isAVH,
    caseM, caseO, caseSelect, denoteList, pickM, r1, r2, r3, i1, i2, i3]
  have hd : (Env.lookup fs "@%done").truthy = false := hdone
  have hpk : (Env.lookup fs "@%has_peek").truthy = false := hpeek
  have hrc : Env.lookup fs "@%recv" = .ref "Array" b := hrecv
  have hfN : ∀ n : Int, -1 ≤ n → n ≤ xs.length → Fits c.mode n := fun n h0 h1 =>
    fits_iff.2 (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  have hal := fieldsGet_lt hf
  have e0 : evalLit c.mode 0 = .ok (.int 0) := by cases c.mode <;> rfl
  have e1 : evalLit c.mode 1 = .ok (.int 1) := by cases c.mode <;> rfl
  have s1 := evalBinOp_sub (m := c.mode) (a := (xs.length : Int)) (b := 1)
  cases p with
  | none =>
    simp only [enumrPos] at hp
    simp only [revStart]
    rcases Nat.eq_zero_or_pos xs.length with hL | hL
    · rcases hp with hp | hp <;> rev_sync_run [hp, hL, s1 (hfN _ (by omega) (by omega))]
      rev_sync_fin [hp, hL, s1 (hfN _ (by omega) (by omega))]
    · obtain ⟨q, hq⟩ : ∃ q, xs.length = q + 1 := ⟨xs.length - 1, by omega⟩
      have hneg : ¬ ((xs.length : Int) - 1 < 0) := by omega
      have s2 := evalBinOp_sub (m := c.mode) (a := (xs.length : Int) - 1) (b := (xs.length : Int) - 1) (hfN _ (by omega) (by omega))
      rw [hq]
      rcases hp with hp | hp <;> rev_sync_run [hp, s1 (hfN _ (by omega) (by omega)), hneg, s2]
      rev_sync_fin [hp, s1 (hfN _ (by omega) (by omega)), hneg, s2]
  | some j =>
    obtain ⟨⟨i, hp⟩, hj⟩ := hp
    simp only [enumrPos, enumrRevIdx] at hp hj
    simp only [revStart]
    have hpos : ¬ ((i : Int) + 1 = 0) := by omega
    by_cases hlt : (xs.length : Int) < j
    · have hmin : min j xs.length = xs.length := by omega
      rw [hmin]
      rcases Nat.eq_zero_or_pos xs.length with hL | hL
      · have hj0 : 0 < j := by omega
        rev_sync_run [hp, hj, hpos, hlt, hL, hj0, s1 (hfN _ (by omega) (by omega))]
        rev_sync_fin [hp, hj, hpos, hlt, hL, hj0, s1 (hfN _ (by omega) (by omega))]
      · obtain ⟨q, hq⟩ : ∃ q, xs.length = q + 1 := ⟨xs.length - 1, by omega⟩
        have hneg : ¬ ((xs.length : Int) - 1 < 0) := by omega
        have s2 := evalBinOp_sub (m := c.mode) (a := (xs.length : Int) - 1) (b := (xs.length : Int) - 1) (hfN _ (by omega) (by omega))
        rw [hq]
        rev_sync_run [hp, hj, hpos, hlt, s1 (hfN _ (by omega) (by omega)), hneg, s2]
        rev_sync_fin [hp, hj, hpos, hlt, s1 (hfN _ (by omega) (by omega)), hneg, s2]
    · have hmin : min j xs.length = j := by omega
      rw [hmin]
      have s3 := evalBinOp_sub (m := c.mode) (a := (j : Int)) (b := 1) (hfN _ (by omega) (by omega))
      rcases Nat.eq_zero_or_pos j with hJ | hJ
      · subst hJ
        rev_sync_run [hp, hj, hpos, hlt, s3]
        rev_sync_fin [hp, hj, hpos, hlt, s3]
      · obtain ⟨q, hq⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
        subst hq
        have hlt' : ¬ ((xs.length : Int) < (q : Int) + 1) := by omega
        have hj' : Env.lookup fs "@%rj" = .int ((q : Int) + 1) := by rw [hj]; push_cast; rfl
        have s3' := evalBinOp_sub (m := c.mode) (a := (q : Int) + 1) (b := 1) (hfN _ (by omega) (by omega))
        have hneg : ¬ ((q : Int) < 0) := by omega
        have s2 := evalBinOp_sub (m := c.mode) (a := (xs.length : Int) - 1) (b := (q : Int))
          (hfN _ (by omega) (by omega))
        rev_sync_run [hp, hj', hpos, hlt', s3', hneg, s2, s1 (hfN _ (by omega) (by omega))]
        rev_sync_fin [hp, hj', hpos, hlt', s3', hneg, s2, s1 (hfN _ (by omega) (by omega))]

/-- **`next` の一般の仕様（`%next_ok` が Enumerator 自身の欄を書き換えてよい形）**: `enum_next_u` の、`%next_ok` が値 `w` を返して
ヒープを `h'` にする形。`h'` で覚えた値がなく位置が `i` で、`%each_pack` が `h'` で `i` 番目までに止まる形なら、`next` は回し直した
あとのヒープ `h' ++ t` で `R i` を満たす値を返し、位置を `i + 1` に進める。Enumerator の欄のうち、位置・`peek` の欄のほかは変えない。 -/
theorem enum_next_u_sync {ms : Methods} {k a d i : Nat} {r m g w : Value} {R : Nat → Heap → Value → Prop} {c : Ctx} {st : St}
    {h' : Heap} (hms : EnumrFree ms)
    (hsync : table ms (k + d + 2) "Enumerator#%next_ok" [.ref "Enumerator" a] c
      { env := [(selfKey, .ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok w, { env := [(selfKey, .ref "Enumerator" a)], out := st.out, heap := h', frames := st.frames }))
    (hE : EnumSt h' a r m g i none) (hpack : PackSeqU ms c h' a d i R)
    (hm : c.mode = .cruby ∨ i + 1 < 9223372036854775807) :
    ∃ v t st', table ms (k + d + 3) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok v, st') ∧ R i (h' ++ t) v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumSt st'.heap a r m g (i + 1) none ∧
      st'.heap.length = (h' ++ t).length ∧ (∀ q, q ≠ a → st'.heap[q]? = (h' ++ t)[q]?) ∧
      ∃ fs fs2, fieldsGet h' a = some fs ∧ fieldsGet st'.heap a = some fs2 ∧
        ∀ x, x ≠ enumrPos → x ≠ enumrHasPeek → x ≠ enumrPeek → Env.lookup fs2 x = Env.lookup fs x := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits : ∀ m : Nat, m ≤ i + 1 → Fits c.mode (m : Int) := fun m hm' =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp only [selfKey] at hsync
  obtain ⟨E, v, t, hscan, hF, hR, hRv, hS, hC⟩ :=
    enum_scan_u (k := k) (st := { st with heap := h' }) hpack (fun m hm => hfits m (by omega))
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hR hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool true := by simp [env_lookup_eq, hF]
  have hEr : E.lookup "%r" = v := by simp [env_lookup_eq, hR]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  refine ⟨v, t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hsync, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .int i := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', binop_int, liftE_ok, evalBinOp_add hfi,
      show (Value.int (i : Int)).truthy = true from rfl,
      List.lookup, hC, hS, fieldsGet_set_self hal]

    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, hRv, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq], _, fieldsGet_set_self hal _, fun x hx1 hx2 hx3 => ?_⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]
    all_goals simp_all
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hsync, hdone, hpeek, hp,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, lookup_filter2, env_lookup_filter1, ivarSet, ivarSetO, curRef, ctorKey, selfKey, hC, hS, hf', hEf, List.lookup, enumV, St.setHeap, fieldsGet_set_self hal]
    have hfi : Fits c.mode ((0 : Int) + 1) := by have := hfits 1 (by omega); simpa using this
    have hp' : Env.lookup fs "@%pos" = .nil := hp
    simp [lookup_filter2, env_lookup_set_ite, enumrHasPeek, enumrPeek, enumrPos, hp', binop_int, liftE_ok, evalBinOp_add hfi,
      List.lookup, hC, hS, fieldsGet_set_self hal]

    refine ⟨_, ⟨by simp [Env.lookup, List.lookup, lookup_filter1, hR], rfl⟩, hRv, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp, fun q hq => by simp [Ne.symm hq], _, fieldsGet_set_self hal _, fun x hx1 hx2 hx3 => ?_⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek] at hrecv hmeth harg hdone ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg, hdone]
    all_goals simp_all


/-- **最後まで回った `next`（`%next_ok` が Enumerator 自身の欄を書き換えてよい形）**: `enum_next_end_r` の、`%next_ok` がヒープを `h'` に
する形。`h'` で位置 `i` が長さ `n` 以上なら、`next` は StopIteration で、終わった印を立てる。 -/
theorem enum_next_end_sync {ms : Methods} {k a d i n : Nat} {r m g w : Value} {R : Nat → Heap → Value → Prop} {c : Ctx}
    {st : St} {h' : Heap} (hms : EnumrFree ms)
    (hsync : table ms (k + d + 2) "Enumerator#%next_ok" [.ref "Enumerator" a] c
      { env := [(selfKey, .ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok w, { env := [(selfKey, .ref "Enumerator" a)], out := st.out, heap := h', frames := st.frames }))
    (hE : EnumSt h' a r m g i none) (hpack : PackSeqR ms c h' a d n R)
    (hi : n ≤ i) (hm : c.mode = .cruby ∨ n < 9223372036854775807) :
    ∃ t res st', table ms (k + d + 3) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ EnumDone st'.heap a r m g ∧
      enumResultOf st'.heap a = res ∧
      st'.heap.length = (h' ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (h' ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, harg, hpos, hdone, hpeek⟩ := hE
  simp only at hpeek
  have hfits := fits_of_n hm
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#next" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_next, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp only [selfKey] at hsync
  obtain ⟨E, v, t, hscan, hF, hS, hC⟩ := enum_scan_end_r (k := k) (st := { st with heap := h' }) hpack hi hfits
  simp [enumrScanBody, denote, rubym, enumX, enumY, enumI, enumF, enumR, enumrK, cmpVar, selfKey] at hscan hF hS
  simp only [ctorKey] at hC
  have hEf : E.lookup "%f" = .bool false := by simp [env_lookup_eq, hF]
  have hf' := fieldsGet_append_list hf t
  have hal := fieldsGet_lt hf'
  refine ⟨t, ?_⟩
  rcases hpos with hp | ⟨rfl, hp⟩
  · simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hsync, hdone, hpeek, hp, show (Value.int (i : Int)).truthy = true from rfl,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]
  · simp only [Int.natCast_zero] at hscan
    simp [enumrNextE, enumrFetchE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, denoteArgs_nil,
      selfVal, evalSelf, liftE, dispatch, dispatchO, methodKey, allocName, hsync, hdone, hpeek, hp,
      Env.set, List.filter, enumrK, enumrRes, enumrResult, enumI, enumF, enumR, enumX, enumY, cmpVar, hscan]
    simp [lookup_filter1, env_lookup_filter1, ivarSet, ivarSetO, ivar, ivarO, curRef, ctorKey, selfKey, hC, hS, hf', List.lookup, enumV,
      St.setHeap, fieldsGet_set_self hal, stopIterRE, strLit, evalStr, denote, rubym, denoteArgs_cons,
      denoteArgs_nil, evalSend_stop_iteration, liftE, hEf]
    refine ⟨v, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, fieldsGet_set_self hal _, ?_, ?_, ?_, ?_⟩,
      by simp [enumResultOf, fieldsGet_set_self hal, env_lookup_set_ite, enumrResult], by simp,
      fun q hq => by simp [Ne.symm hq]⟩
    all_goals simp only [enumrRecv, enumrMeth, enumrArg, enumrDone] at hrecv hmeth harg ⊢
    all_goals simp [env_lookup_set_ite, hrecv, hmeth, harg]

/-- 配列の `reverse_each` の Enumerator の `%each_pack` は、`next`・`peek` の前提 `PackSeqR`（深さ 2、値 `xs.reverse`）を満たす。 -/
theorem rev_packSeqR {ms : Methods} {a b : Nat} {xs : List Value} {c : Ctx} {h : Heap} (hms : EnumrFree ms)
    (hms1 : NoDef ms "Array#reverse_each&") (hR : RevEnumRecv h a b) (hb : arrGet h b = some xs)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    PackSeqR ms c h a 2 xs.length (seqR xs.reverse) := by
  refine packSeqR_of_stopsW (fun k => ?_)
  have hc := rev_enum_chunkStopsE (W := fun _ => False) (k := k) (a := a) (hms "Enumerator#%each_pack&" (by decide)) hms1
    (fun h => h) hb hmode hfuel
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hst
  obtain ⟨fs, hf, h1, h2⟩ := hR
  exact chunkStopsW_of_chunkStopsE hc y st J Q ⟨fs, by rw [ht]; exact fieldsGet_append_list hf t, h1, h2⟩ hst hJe hJh hJ0 hy

/-- **配列の `reverse_each` の Enumerator の `next`**: Fiber の状態が `p`、いまの配列が `xs`（長さ `L`）で、`revStart p L = q + 1` なら、
`next` は添字 `q` の要素 `xs[q]` を返し、Fiber の状態を `some q` に進める（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem rev_next {ms : Methods} {k a b q : Nat} {p : Option Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#reverse_each&")
    (hF : RevFib st.heap a b p) (hb : arrGet st.heap b = some xs) (hq : revStart p xs.length = q + 1)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ∃ v t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok v, st') ∧ xs[q]? = some v ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧ RevFib st'.heap a b (some q) ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ x, x ≠ a → st'.heap[x]? = (st.heap ++ t)[x]? := by
  have hqL : q < xs.length := by cases p <;> simp [revStart] at hq <;> omega
  obtain ⟨fs, fs', hf, hsync, hsy⟩ := rev_sync_core (k := k + 3) (st := { st with env := [(selfKey, .ref "Enumerator" a)] })
    hms hF hb hmode
  rw [hq] at hsy
  obtain ⟨hpos, hrj, hrest⟩ := hsy
  obtain ⟨fs0, hf0, hrecv, hmeth, harg, hdone, hpeek, -⟩ := hF
  rw [hf] at hf0; cases hf0
  have hal := fieldsGet_lt hf
  have hf' : fieldsGet (st.heap.set a (.fields fs')) a = some fs' := fieldsGet_set_self hal _
  have hab : a ≠ b := by
    rintro rfl
    unfold fieldsGet at hf; unfold arrGet at hb
    cases hh : st.heap[a]? with
    | none => simp [hh] at hf
    | some o => cases o <;> simp [hh] at hf hb
  have hb' : arrGet (st.heap.set a (.fields fs')) b = some xs := by rw [arrGet_set_ne hab]; exact hb
  have hne1 : enumrRecv ≠ enumrPos := by decide
  have hne2 : enumrRecv ≠ enumrRevIdx := by decide
  have hE : EnumSt (st.heap.set a (.fields fs')) a (.ref "Array" b) (.sym "reverse_each") .nil (xs.length - 1 - q) none :=
    ⟨fs', hf', by rw [hrest _ (by decide) (by decide)]; exact hrecv, by rw [hrest _ (by decide) (by decide)]; exact hmeth,
      by rw [hrest _ (by decide) (by decide)]; exact harg, .inl hpos, by rw [hrest _ (by decide) (by decide)]; exact hdone,
      by simp only; rw [hrest _ (by decide) (by decide)]; exact hpeek⟩
  have hpack := rev_packSeqR (c := c) hms hms1 ⟨fs', hf', by rw [hrest _ (by decide) (by decide)]; exact hrecv,
    by rw [hrest _ (by decide) (by decide)]; exact hmeth⟩ hb' hmode hfuel
  obtain ⟨v, t, st', hcall, ⟨hi, hv⟩, he, ho, hfr, hE', hlen, hother, fs1, fs2, hfs1, hfs2, hkeep⟩ :=
    enum_next_u_sync (k := k) (d := 2) hms hsync hE (packSeqU_of_packSeqR hpack (by omega))
      (hmode.imp id (fun h => by omega))
  refine ⟨v, t, st', hcall, ?_, he, ho, hfr, ?_, ?_, ?_⟩
  · rw [hv, List.getElem_reverse, List.getElem?_eq_getElem hqL]
    congr 2
    omega
  · obtain ⟨fs3, hf3, h1, h2, h3, h4, h5, h6⟩ := hE'
    rw [hf3] at hfs2; cases hfs2
    rw [hf'] at hfs1; cases hfs1
    refine ⟨fs2, hf3, h1, h2, h3, h5, h6, ⟨xs.length - 1 - q, ?_⟩, ?_⟩
    · rcases h4 with h4 | ⟨h4, -⟩
      · rw [h4]; push_cast; rfl
      · omega
    · rw [hkeep _ (by decide) (by decide) (by decide)]; exact hrj
  · simpa using hlen
  · intro x hx
    rw [hother x hx]
    dsimp only
    by_cases hl : x < st.heap.length
    · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_append_left hl, List.getElem?_set_ne (Ne.symm hx)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
      simp

/-- **配列の `reverse_each` の Enumerator の、最後まで回った `next`**: `revStart p L = 0`（Fiber の添字が 0 で、`each` が終わる）なら、
`next` は StopIteration で、終わった印を立てる。 -/
theorem rev_next_end {ms : Methods} {k a b : Nat} {p : Option Nat} {xs : List Value} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#reverse_each&")
    (hF : RevFib st.heap a b p) (hb : arrGet st.heap b = some xs) (hq : revStart p xs.length = 0)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ∃ t res st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap a (.ref "Array" b) (.sym "reverse_each") .nil ∧ enumResultOf st'.heap a = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ x, x ≠ a → st'.heap[x]? = (st.heap ++ t)[x]? := by
  obtain ⟨fs, fs', hf, hsync, hsy⟩ := rev_sync_core (k := k + 3) (st := { st with env := [(selfKey, .ref "Enumerator" a)] })
    hms hF hb hmode
  rw [hq] at hsy
  obtain ⟨hpos, -, hrest⟩ := hsy
  obtain ⟨fs0, hf0, hrecv, hmeth, harg, hdone, hpeek, -⟩ := hF
  rw [hf] at hf0; cases hf0
  have hal := fieldsGet_lt hf
  have hf' : fieldsGet (st.heap.set a (.fields fs')) a = some fs' := fieldsGet_set_self hal _
  have hab : a ≠ b := by
    rintro rfl
    unfold fieldsGet at hf; unfold arrGet at hb
    cases hh : st.heap[a]? with
    | none => simp [hh] at hf
    | some o => cases o <;> simp [hh] at hf hb
  have hb' : arrGet (st.heap.set a (.fields fs')) b = some xs := by rw [arrGet_set_ne hab]; exact hb
  have hE : EnumSt (st.heap.set a (.fields fs')) a (.ref "Array" b) (.sym "reverse_each") .nil xs.length none :=
    ⟨fs', hf', by rw [hrest _ (by decide) (by decide)]; exact hrecv, by rw [hrest _ (by decide) (by decide)]; exact hmeth,
      by rw [hrest _ (by decide) (by decide)]; exact harg, .inl hpos, by rw [hrest _ (by decide) (by decide)]; exact hdone,
      by simp only; rw [hrest _ (by decide) (by decide)]; exact hpeek⟩
  have hpack := rev_packSeqR (c := c) hms hms1 ⟨fs', hf', by rw [hrest _ (by decide) (by decide)]; exact hrecv,
    by rw [hrest _ (by decide) (by decide)]; exact hmeth⟩ hb' hmode hfuel
  obtain ⟨t, res, st', hcall, he, ho, hfr, hD, hres, hlen, hother⟩ :=
    enum_next_end_sync (k := k) (d := 2) hms hsync hE hpack (Nat.le_refl _) hmode
  refine ⟨t, res, st', hcall, he, ho, hfr, hD, hres, by simpa using hlen, fun x hx => ?_⟩
  rw [hother x hx]
  dsimp only
  by_cases hl : x < st.heap.length
  · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_append_left hl, List.getElem?_set_ne (Ne.symm hx)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
    simp

/-- **ブロックなしの `Array#reverse_each`（Fiber の状態つき）**: 新しい Enumerator（番地はヒープの末尾）を作り、配列の
`reverse_each` を覚える。Fiber はまだ始まっていない（`RevFib _ _ _ none`）。 -/
theorem arr_reverse_each_fib {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#reverse_each") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "reverse_each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      RevFib (st.heap ++ [.fields fs]) st.heap.length b none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Array" "reverse_each" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_aryRevEachPlain, invokeBuiltinO, invokeDefO,
    aryReverseEachM, enumMethod, enumrNewE]
  have hpr : (Expr.ite .blockGiven aryRevEachE (enumrNewE "reverse_each" .nil)).hasProcRet = false := by decide
  simp only [enumrNewE] at hpr
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey, blockGivenM, blockMarker, List.lookup, table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.nil), ("@%meth", Value.sym "reverse_each"), ("@%recv", Value.ref "Array" b)], by simp [fieldsGet],
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrDone, enumrHasPeek, enumrPos]

end SpinelSem
