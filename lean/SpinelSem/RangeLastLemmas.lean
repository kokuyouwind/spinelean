import SpinelSem.EndlessRangeLemmas

/-!
# Integer の Range の `first(n)` と `last(n)`

docs/decisions/2026-12-05-range-last.md。

- `range_first_call`: `(a..b).first(n)`（`0 <= n < 2^24`）は、Range の値の列 `rangeVals a b x` の先頭の `n` 個の新しい配列
- `range_last_call`: `(a..b).last(n)` は `rangeVals a b x` の末尾の `n` 個の新しい配列（`rangeLastM` の `rb_int_range_last` の写し）
- `beginless_last_call`: `(..b).last(n)` は終わりまでの `n` 個の Integer の新しい配列
- `rangeLastCollect_run`・`rangeIntLast_run`・`rangeIntLast_nil_run`: 上の2つが使う、本体の部分ごとの補題
-/

namespace SpinelSem

instance : EnumBuiltin "Range" "begin" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "end" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "exclude_end?" false := ⟨by decide, by decide⟩

/-! ## `Range#first(n)` -/

/-- **`(a..b).first(n)`**（`a...b` も。`0 <= n < 2^24`）: Range の値の列の先頭の `n` 個（`n` が長さより大きければ全部）の新しい配列
（番地はいまのヒープの長さ）。状態はヒープの末尾が伸びるだけ。Range の長さは繰り返しの上限より小さいこと。 -/
theorem range_first_call {ms : Methods} {k : Nat} {a b : Int} {x : Bool} {n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#first") (hn : n < 16777216) (hfuel : rangeLen a b x < c.fuel) :
    table ms (k + 1) (methodKey "Range" "first") [.range a b x, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((rangeVals a b x).take n)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeFirst, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [rangeFirstM, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, numNotIntE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, argErrE, enumPushE]
  have hbeg : ∀ s, dispatch (table ms k) (.range a b x) "begin" [] c s = (.ok (.int a), s) :=
    fun s => by rw [dispatch_range (f := "begin")]; rfl
  generalize hB : Expr.seq (Expr.assign enumR (Expr.arr [])) _ = B
  generalize hxs : rangeVals a b x = xs
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  let a0 := st.heap.length
  have key : ∃ S, denote (table ms k) B c { env := [("%r", .int a), ("self", .range a b x), ("%a", .int n)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" a0), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.take n)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      arrLit, allocO]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr (xs.take i)] ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" a0) ∧ List.lookup "%a" s.env = some (.int n) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ i ≤ n
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ++ [.arr (xs.take n)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" a0)
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, ha, hx, hy, hc', hin0⟩
      subst hBK
      have hr1 : (s.env.set "%x" xs[i]).lookup "%r" = .ref "Array" a0 := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have ha1 : (s.env.set "%x" xs[i]).lookup "%a" = .int n := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact ha)]
      have htk : (xs.take i).length = i := by simp; omega
      have hag : arrGet s.heap a0 = some (xs.take i) := by rw [hsh]; exact arrGet_append_self _ _
      have hlen' : ∀ e, arraySendO c.mode a0 "length" [] { s with env := e } = (.ok (.int i), { s with env := e }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a0 = some (xs.take i) := hag
        simp [arraySendO, hag1, htk]
      have hpush : ∀ e, arraySendO c.mode a0 "<<" [xs[i]] { s with env := e } =
          (.ok (.ref "Array" a0), { s with env := e, heap := st.heap ++ [.arr (xs.take (i + 1))] }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a0 = some (xs.take i) := hag
        have e1 : arraySendO c.mode a0 "<<" [xs[i]] { s with env := e } = (.ok (.ref "Array" a0), { s with env := e, heap := s.heap.set a0 (.arr (xs.take i ++ [xs[i]])) }) := by
          simp [arraySendO, hag1, St.setHeap]
        have htk1 : xs.take (i + 1) = xs.take i ++ [xs[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
        rw [e1, hsh, htk1, heap_set_last]
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, cmpA, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hr1, ha1, dispatch_array, hlen']
      by_cases hin : i = n
      · subst hin
        right
        simp only [ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
      · have hin' : ¬ (i : Int) = n := by omega
        have htk2 : (xs.take (i + 1)).length = i + 1 := by simp; omega
        have hlen2 : ∀ e, arraySendO c.mode a0 "length" [] { s with env := e, heap := st.heap ++ [.arr (xs.take (i + 1))] } =
            (.ok (.int (i + 1 : Nat)), { s with env := e, heap := st.heap ++ [.arr (xs.take (i + 1))] }) := by
          intro e
          simp [arraySendO, a0, htk2]
        simp [hin', hpush, bindO, hr1, ha1, dispatch_array, hlen2, binop, binopO, evalBinOp, intBinOp, liftE]
        by_cases hin2 : i + 1 = n
        · right
          have h2 : ((i : Int) + 1 = n) := by omega
          simp only [h2]
          simp [breakM, RubyM.throw, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ?_, hso, hsf, ?_⟩
          · simp only [hin2]
          · simp only [restoreVars, hx, hy, hc']
            simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
        · left
          have h2 : ¬ ((i : Int) + 1 = n) := by omega
          simp only [h2]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hso, hsf, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;>
            simp only [restoreVars, hx, hy, hc'] <;>
            simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, ha]
    let E0 : Env := [("%r", Value.ref "Array" a0), ("self", Value.range a b x), ("%a", Value.int n)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hle⟩ |
      ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have htake : xs.take n = xs := List.take_of_length_le hle
      simp [bindO, hr, hsh, hso, hsf, htake]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, enumU, cmpA,
    denoteArgs_nil, hbeg, var, evalBinOp]
  simp [show isAVH st.heap (Value.int a) "NilClass" = false from rfl, intBinOp, bindO,
    Int.not_lt.mpr (Int.natCast_nonneg n)]
  have hn' : ¬ (16777216 : Int) ≤ n := by omega
  simp [List.lookup, liftE, evalBinOp, intBinOp, hn']
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [← hxs] at h3
  rw [h1]; cases st; cases S; simp_all [a0]

/-! ## `Range#last(n)` -/

/-- モードの範囲に収まる2つの値の間の値も収まる。 -/
theorem fits_mid {m : IntMode} {lo hi v : Int} (h1 : Fits m lo) (h2 : Fits m hi) (hl : lo ≤ v) (hh : v ≤ hi) : Fits m v := by
  rcases h1 with h | ⟨h1, _⟩
  · exact .inl h
  · rcases h2 with h | ⟨_, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, by omega⟩

/-- `rangeLastCollectE`（`last(n)` の最後の while）: `%l` が `e`、`%n` が `cnt` なら、`e - cnt + 1` から `e` までの `cnt` 個の
Integer の新しい配列（番地はいまのヒープの長さ）を返す。Spinel モードでは `e - cnt` と `e` と `cnt` が int64 に収まること。 -/
theorem rangeLastCollect_run {D : Callee} {c : Ctx} {s : St} {e : Int} {cnt : Nat}
    (hl : List.lookup "%l" s.env = some (.int e)) (hn : List.lookup "%n" s.env = some (.int cnt))
    (hf1 : Fits c.mode (e - cnt)) (hf2 : Fits c.mode e) (hfn : Fits c.mode cnt) (hfuel : cnt < c.fuel) :
    ∃ S, denote D rangeLastCollectE c s = (.ok (.ref "Array" s.heap.length), S) ∧
      S.heap = s.heap ++ [.arr (intsFrom (e - cnt + 1) cnt)] ∧ S.out = s.out ∧ S.frames = s.frames := by
  have hf0 : Fits c.mode 0 := fits_zero' _
  have hf1' : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  simp [rubym, denote, Env.set, Env.lookup, enumR, enumL, enumN, var, rangeLastCollectE, enumPushE, arrLit, allocO,
    denoteArgs_nil]
  let a0 := s.heap.length
  generalize hW : whileM _ _ _ _ = W
  let P : St → Prop := fun t => ∃ j, j ≤ cnt ∧ t.heap = s.heap ++ [.arr (intsFrom (e - cnt + 1) j)] ∧ t.out = s.out ∧
    t.frames = s.frames ∧ List.lookup "%r" t.env = some (.ref "Array" a0) ∧
    List.lookup "%n" t.env = some (.int ((cnt - j : Nat) : Int)) ∧ List.lookup "%l" t.env = some (.int e)
  let Q : St → Prop := fun t => t.heap = s.heap ++ [.arr (intsFrom (e - cnt + 1) cnt)] ∧ t.out = s.out ∧
    t.frames = s.frames ∧ List.lookup "%r" t.env = some (.ref "Array" a0)
  let μ : St → Nat := fun t => match List.lookup "%n" t.env with
    | some (.int m) => m.toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨0, by omega, by simp [intsFrom], rfl, rfl, by simp [a0, List.lookup], by simp [List.lookup, lookup_filter_ite, hn], by simp [List.lookup, lookup_filter_ite, hl]⟩
  case μ0 => simp [μ, List.lookup, lookup_filter_ite, hn]; omega
  case step =>
    clear hW
    rintro t ⟨j, hj, hth, hto, htf, hr, hnj, hi⟩
    have hag : arrGet t.heap a0 = some (intsFrom (e - cnt + 1) j) := by rw [hth]; exact arrGet_append_self _ _
    refine ⟨.bool (decide (((cnt - j : Nat) : Int) > 0)), t, ?_, ?_, ?_⟩
    · simp [rubym, var, Env.lookup, hnj, binop, binopO, lit_run hf0]
    · intro hc
      have hjc : j < cnt := by simp at hc; omega
      have hfs : Fits c.mode ((cnt - j : Nat) - 1 : Int) := fits_mid hf0 hfn (by omega) (by omega)
      have hsub : evalBinOp c.mode .sub (.int ((cnt - j : Nat) : Int)) (.int 1) = .ok (.int ((cnt - j : Nat) - 1 : Int)) :=
        evalBinOp_sub hfs
      have he : e - ((cnt - j : Nat) - 1 : Int) = e - cnt + j + 1 := by omega
      have hfa : Fits c.mode (e - ((cnt - j : Nat) - 1 : Int)) := he ▸ fits_mid hf1 hf2 (by omega) (by omega)
      have hsub2 := evalBinOp_sub hfa
      rw [he] at hsub2
      have hpush : ∀ E, arraySendO c.mode a0 "<<" [.int (e - cnt + j + 1)] { t with env := E } =
          (.ok (.ref "Array" a0), { t with env := E, heap := s.heap ++ [.arr (intsFrom (e - cnt + 1) (j + 1))] }) := by
        intro E
        have hag1 : arrGet ({ t with env := E } : St).heap a0 = some (intsFrom (e - cnt + 1) j) := hag
        have hv : e - cnt + j + 1 = e - cnt + 1 + j := by omega
        simp [arraySendO, hag1, St.setHeap]
        rw [hth, intsFrom_succ, heap_set_last, hv]
      simp [rubym, var, Env.lookup, hnj, hi, hr, binop, binopO, lit_run hf1', hsub, hsub2, denoteArgs_cons, denoteArgs_nil, denote,
        lookup_set_ite, dispatch_array, hpush]
      have hcj : ((cnt - j : Nat) : Int) - 1 = ((cnt - (j + 1) : Nat) : Int) := by omega
      refine ⟨_, _, ⟨rfl, rfl⟩, ⟨j + 1, hjc, rfl, hto, htf, ?_, ?_, ?_⟩, ?_⟩
      · simp [lookup_set_ite, hr]
      · simp [lookup_set_ite, hcj]
      · simp [lookup_set_ite, hi]
      · simp [μ, lookup_set_ite, hnj]; omega
    · intro hc
      have hjc : j = cnt := by simp at hc; omega
      subst hjc
      exact ⟨hth, hto, htf, hr⟩
  obtain ⟨t, rfl, hth, hto, htf, hr⟩ := hres
  exact ⟨t, by simp [hr, a0], hth, hto, htf⟩

/-- `intsFrom` の先頭を落とすと、始まりがずれた `intsFrom`。 -/
theorem intsFrom_drop (a : Int) (L d : Nat) : (intsFrom a L).drop d = intsFrom (a + d) (L - d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [intsFrom]
    omega

/-- `rangeIntLastE` の入口の検査: 端を含まない Range で始まりが終わり以上なら空の配列、そうでなければ続き（状態は変えない）。 -/
theorem rangeIntLast_guard {D : Callee} {c : Ctx} {s : St} {e a : Int} {x : Bool} {sv : Value} {T : Expr}
    (hex : ∀ s, dispatch D sv "exclude_end?" [] c s = (.ok (.bool x), s))
    (hs : List.lookup "%s" s.env = some (.int a)) (hl : List.lookup "%l" s.env = some (.int e))
    (hself : List.lookup "self" s.env = some sv) :
    denote D (.ite (.andOp (.notOp (.isA (.var enumS) "NilClass"))
        (.andOp (.binop .ge (.var enumS) (.var enumL)) (.send .self "exclude_end?" []))) (.arr []) T) c s =
      if a ≥ e ∧ x = true then (.ok (.ref "Array" s.heap.length), { s with heap := s.heap ++ [.arr []] }) else denote D T c s := by
  have hnA : isAVH s.heap (Value.int a) "NilClass" = false := rfl
  by_cases hae : a ≥ e
  · cases x <;> simp [rubym, denote, liftE, Env.lookup, var, hs, hl, hself, binop, binopO, evalBinOp_ge, hae, hnA, enumS, enumL,
      selfVal, evalSelf, selfKey, hex, denoteArgs_nil, arrLit, allocO]
  · simp [rubym, denote, liftE, Env.lookup, var, hs, hl, binop, binopO, evalBinOp_ge, hae, hnA, enumS, enumL]

/-- `rangeIntLastE` が `n` を長さまでに縮めるかの条件は、`始まり > 終わり - n`（`終わり - n` が int64 に収まらないときも）。 -/
theorem rangeIntLast_clamp {D : Callee} {c : Ctx} {s : St} {e a : Int} {n : Nat}
    (hs : List.lookup "%s" s.env = some (.int a)) (hl : List.lookup "%l" s.env = some (.int e))
    (hnn : List.lookup "%n" s.env = some (.int n)) (hn : n ≤ 9223372036854775807) (hfs : Fits c.mode (e - n)) :
    denote D (.andOp (.notOp (.isA (.var enumS) "NilClass"))
        (.orOp (.andOp (.binop .lt (.var enumL) (.binop .add (.var enumN) (.int (-9223372036854775808))))
            (.binop .ge (.var enumS) (.int (-9223372036854775808))))
          (.binop .gt (.var enumS) (.binop .sub (.var enumL) (.var enumN))))) c s = (.ok (.bool (decide (e - n < a))), s) := by
  have hnA : isAVH s.heap (Value.int a) "NilClass" = false := rfl
  have hfm : Fits c.mode (-9223372036854775808) := .inr ⟨by simp only [int64Min]; omega, by simp only [int64Max]; omega⟩
  have hfa : Fits c.mode ((n : Int) + -9223372036854775808) := .inr ⟨by simp only [int64Min]; omega, by simp only [int64Max]; omega⟩
  by_cases h1 : e < (n : Int) + -9223372036854775808
  · by_cases h2 : -9223372036854775808 ≤ a
    · have h3 : e - n < a := by omega
      simp [rubym, denote, liftE, Env.lookup, var, hs, hl, hnn, binop, binopO, evalBinOp_ge, evalBinOp_add hfa,
        lit_run hfm, hnA, enumS, enumL, enumN, h1, h2, h3]
    · simp [rubym, denote, liftE, Env.lookup, var, hs, hl, hnn, binop, binopO, evalBinOp_add hfa, evalBinOp_sub hfs,
        lit_run hfm, hnA, enumS, enumL, enumN, h1, h2]
  · simp [rubym, denote, liftE, Env.lookup, var, hs, hl, hnn, binop, binopO, evalBinOp_add hfa, evalBinOp_sub hfs,
      lit_run hfm, hnA, enumS, enumL, enumN, h1]

/-- `rangeIntLastE`（`rb_int_range_last`）を始まり `a`・終わり `e` の Range で動かすと、`a` から（端を含まなければ `e - 1`、
含めば `e` までの）Integer の列の末尾の `n` 個の新しい配列を返す。 -/
theorem rangeIntLast_run {D : Callee} {c : Ctx} {st : St} {e a : Int} {n : Nat} {x : Bool} {sv : Value}
    (hex : ∀ s, dispatch D sv "exclude_end?" [] c s = (.ok (.bool x), s)) (hn : n ≤ 9223372036854775807)
    (hfe : Fits c.mode (if x then e - 1 else e)) (hfs : Fits c.mode ((if x then e - 1 else e) - n))
    (hcnt : min n ((if x then e - 1 else e) - a + 1).toNat < 16777216) (hfuel : min n ((if x then e - 1 else e) - a + 1).toNat < c.fuel) :
    ∃ S, denote D rangeIntLastE c { st with env := [("%s", .int a), ("%l", .int e), ("self", sv), ("%a", .int n)] } =
      (.ok (.ref "Array" st.heap.length), S) ∧
      S.heap = st.heap ++ [.arr ((intsFrom a ((if x then e - 1 else e) - a + 1).toNat).drop (((if x then e - 1 else e) - a + 1).toNat - n))] ∧
      S.out = st.out ∧ S.frames = st.frames := by
  generalize he' : (if x then e - 1 else e) = e' at hfe hfs hcnt hfuel ⊢
  have hadj : ∃ v E, denote D (.ite (.send .self "exclude_end?" []) (.assign enumL (.binop .sub (.var enumL) (.int 1))) .nil) c
      { st with env := [("%s", .int a), ("%l", .int e), ("self", sv), ("%a", .int n)] } = (.ok v, { st with env := E }) ∧
      List.lookup "%s" E = some (.int a) ∧ List.lookup "%l" E = some (.int e') ∧ List.lookup "%a" E = some (.int n) := by
    cases x
    · simp at he'; subst he'
      simp [rubym, denote, selfVal, evalSelf, liftE, Env.lookup, List.lookup, selfKey, hex, denoteArgs_nil]
      exact ⟨_, _, ⟨rfl, rfl⟩, by simp [List.lookup], by simp [List.lookup], by simp [List.lookup]⟩
    · simp at he'; subst he'
      simp [rubym, denote, selfVal, evalSelf, liftE, Env.lookup, List.lookup, selfKey, hex, enumL, var, binop, binopO,
        evalBinOp_sub hfe, Env.set, denoteArgs_nil]
      exact ⟨_, _, ⟨rfl, rfl⟩, by simp [List.lookup], by simp [List.lookup], by simp [List.lookup]⟩
  obtain ⟨v0, E, hadj, hs, hl, ha⟩ := hadj
  rw [rangeIntLastE, rangeIntLast_guard (a := a) (e := e) hex (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])]
  by_cases hout : a ≥ e ∧ x = true
  · obtain ⟨hae, rfl⟩ := hout
    simp at he'
    have : (e' - a + 1).toNat = 0 := by omega
    simp [hae, this, intsFrom]
  rw [ite_eq_right hout, denote_seq, hadj, bindO_ok]
  have hclamp := fun s hs hl hnn => rangeIntLast_clamp (D := D) (c := c) (s := s) (a := a) (n := n) hs hl hnn hn hfs
  generalize Expr.andOp (.notOp (.isA (.var enumS) "NilClass")) (.orOp _ _) = cnd at hclamp ⊢
  have hnA : isAVH st.heap (Value.int a) "NilClass" = false := rfl
  have hiI : isAV (Value.int n) "Integer" = true := rfl
  have hf0 : Fits c.mode 0 := fits_zero' _
  have hfn : Fits c.mode n := fits_of_or (.inr ⟨by omega, by omega⟩)
  by_cases hemp : a > e'
  · simp [rubym, denote, liftE, Env.lookup, var, hs, hl, binop, binopO, hemp, arrLit, allocO, hnA, enumS, enumL, denoteArgs_nil]
    have : (e' - a + 1).toNat = 0 := by omega
    simp [this]
    omega
  · have h1 : ¬ (n : Int) < -9223372036854775808 := by omega
    have h2 : ¬ (n : Int) < 0 := by omega
    have h3 : ¬ (9223372036854775807 : Int) < n := by omega
    simp [rubym, denote, liftE, Env.lookup, var, hs, hl, ha, binop, binopO, hemp, hnA, hiI, enumS, enumL, cmpA, enumN,
      lit_run hf0, lookup_set_ite, hclamp, h1, h2, h3]
    by_cases hcl : e' - n < a
    · have hfa : Fits c.mode (e' - a) := fits_mid hf0 hfn (by omega) (by omega)
      have hfa1 : Fits c.mode (e' - a + 1) := fits_mid hf0 hfn (by omega) (by omega)
      have hL : ((e' - a + 1).toNat : Int) = e' - a + 1 := by omega
      have hge : ¬ (16777216 : Int) ≤ e' - a + 1 := by omega
      simp [hcl, evalBinOp_sub hfa, evalBinOp_add hfa1, lookup_set_ite, hge, evalBinOp_ge]
      refine (rangeLastCollect_run (D := D) (c := c) (e := e') (cnt := (e' - a + 1).toNat)
        (s := { env := (E.set "%n" (.int n)).set "%n" (.int (e' - a + 1)), out := st.out, heap := st.heap, frames := st.frames }) ?_ ?_ ?_ hfe ?_ ?_).imp ?_
      · simp [lookup_set_ite, hl]
      · simp [lookup_set_ite, hL]
      · rw [hL]; exact fits_mid hfs hfe (by omega) (by omega)
      · rw [hL]; exact hfa1
      · rw [Nat.min_eq_right (by omega)] at hfuel; exact hfuel
      · rintro S ⟨h1, h2, h3, h4⟩
        refine ⟨h1, ?_, h3, h4⟩
        rw [h2]
        have h0 : (e' - a + 1).toNat - n = 0 := by omega
        simp [h0, hL]
        congr 1; omega
    · have hge : ¬ (16777216 : Int) ≤ n := by omega
      simp [hcl, hge]
      refine (rangeLastCollect_run (D := D) (c := c) (e := e') (cnt := n)
        (s := { env := E.set "%n" (.int n), out := st.out, heap := st.heap, frames := st.frames }) ?_ ?_ hfs hfe hfn ?_).imp ?_
      · simp [lookup_set_ite, hl]
      · simp [lookup_set_ite]
      · rw [Nat.min_eq_left (by omega)] at hfuel; exact hfuel
      · rintro S ⟨h1, h2, h3, h4⟩
        refine ⟨h1, ?_, h3, h4⟩
        rw [h2, intsFrom_drop]
        have hx1 : a + (((e' - a + 1).toNat - n : Nat) : Int) = e' - n + 1 := by omega
        have hx2 : (e' - a + 1).toNat - ((e' - a + 1).toNat - n) = n := by omega
        simp only [hx1, hx2]

/-- 始まりのない Range の `rangeIntLastE`: 終わり（端を含まなければ1つ手前）までの `n` 個の新しい配列。 -/
theorem rangeIntLast_nil_run {D : Callee} {c : Ctx} {st : St} {e : Int} {n : Nat} {x : Bool} {sv : Value}
    (hex : ∀ s, dispatch D sv "exclude_end?" [] c s = (.ok (.bool x), s))
    (hfe : Fits c.mode (if x then e - 1 else e)) (hfs : Fits c.mode ((if x then e - 1 else e) - n))
    (hcnt : n < 16777216) (hfuel : n < c.fuel) :
    ∃ S, denote D rangeIntLastE c { st with env := [("%s", .nil), ("%l", .int e), ("self", sv), ("%a", .int n)] } =
      (.ok (.ref "Array" st.heap.length), S) ∧
      S.heap = st.heap ++ [.arr (intsFrom ((if x then e - 1 else e) - n + 1) n)] ∧ S.out = st.out ∧ S.frames = st.frames := by
  generalize he' : (if x then e - 1 else e) = e' at hfe hfs ⊢
  have hadj : ∃ v E, denote D (.ite (.send .self "exclude_end?" []) (.assign enumL (.binop .sub (.var enumL) (.int 1))) .nil) c
      { st with env := [("%s", .nil), ("%l", .int e), ("self", sv), ("%a", .int n)] } = (.ok v, { st with env := E }) ∧
      List.lookup "%s" E = some .nil ∧ List.lookup "%l" E = some (.int e') ∧ List.lookup "%a" E = some (.int n) := by
    cases x
    · simp at he'; subst he'
      simp [rubym, denote, selfVal, evalSelf, liftE, Env.lookup, List.lookup, selfKey, hex, denoteArgs_nil]
      exact ⟨_, _, ⟨rfl, rfl⟩, by simp [List.lookup], by simp [List.lookup], by simp [List.lookup]⟩
    · simp at he'; subst he'
      simp [rubym, denote, selfVal, evalSelf, liftE, Env.lookup, List.lookup, selfKey, hex, enumL, var, binop, binopO,
        evalBinOp_sub hfe, Env.set, denoteArgs_nil]
      exact ⟨_, _, ⟨rfl, rfl⟩, by simp [List.lookup], by simp [List.lookup], by simp [List.lookup]⟩
  obtain ⟨v0, E, hadj, hs, hl, ha⟩ := hadj
  have hnN : isAVH st.heap Value.nil "NilClass" = true := rfl
  have hguard : ∀ G T, denote D (.ite (.andOp (.notOp (.isA (.var enumS) "NilClass")) G) (.arr []) T) c
      { st with env := [("%s", .nil), ("%l", .int e), ("self", sv), ("%a", .int n)] } =
      denote D T c { st with env := [("%s", .nil), ("%l", .int e), ("self", sv), ("%a", .int n)] } := by
    intro G T
    simp [rubym, denote, Env.lookup, List.lookup, var, hnN, enumS]
  rw [rangeIntLastE, hguard, denote_seq, hadj, bindO_ok]
  have hiI : isAV (Value.int n) "Integer" = true := rfl
  have hf0 : Fits c.mode 0 := fits_zero' _
  have hfn : Fits c.mode n := fits_of_or (.inr ⟨by omega, by omega⟩)
  have h1 : ¬ (n : Int) < -9223372036854775808 := by omega
  have h2 : ¬ (n : Int) < 0 := by omega
  have h3 : ¬ (9223372036854775807 : Int) < n := by omega
  have hge : ¬ (16777216 : Int) ≤ n := by omega
  simp [rubym, denote, liftE, Env.lookup, var, hs, ha, binop, binopO, hnN, hiI, enumS, enumL, cmpA, enumN,
    lit_run hf0, lookup_set_ite, h1, h2, h3, hge, evalBinOp_ge]
  refine (rangeLastCollect_run (D := D) (c := c) (e := e') (cnt := n)
    (s := { env := E.set "%n" (.int n), out := st.out, heap := st.heap, frames := st.frames }) ?_ ?_ hfs hfe hfn hfuel).imp ?_
  · simp [lookup_set_ite, hl]
  · simp [lookup_set_ite]
  · rintro S ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

theorem builtinEnumTarget_rangeLast : builtinEnumTarget? "Range#last" = some (rangeLastM, false) := by
  kernel_rfl

/-- **`(a..b).last(n)`**（`a...b` も。`0 <= n`、`n` は long に収まる）: Range の値の列 `rangeVals a b x` の末尾の `n` 個（`n` が
長さより大きければ全部）の新しい配列（番地はいまのヒープの長さ）。状態はヒープの末尾が伸びるだけ。集める個数は `2^24` と繰り返しの
上限より小さく、Spinel モードでは終わり（端を含まなければ1つ手前）とそこから `n` を引いた値が int64 に収まること。 -/
theorem range_last_call {ms : Methods} {k : Nat} {a b : Int} {x : Bool} {n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#last") (hn : n ≤ 9223372036854775807)
    (hfe : Fits c.mode (if x then b - 1 else b)) (hfs : Fits c.mode ((if x then b - 1 else b) - n))
    (hcnt : min n (rangeLen a b x) < 16777216) (hfuel : min n (rangeLen a b x) < c.fuel) :
    table ms (k + 1) (methodKey "Range" "last") [.range a b x, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((rangeVals a b x).drop (rangeLen a b x - n))] }) := by
  have hL : rangeLen a b x = ((if x then b - 1 else b) - a + 1).toNat := by cases x <;> simp [rangeLen] <;> omega
  have hV : rangeVals a b x = intsFrom a (rangeLen a b x) := rfl
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeLast, invokeBuiltinO, invokeDefO, Methods.find?]
  have hpr : rangeIntLastE.hasProcRet = false := by decide
  simp [rangeLastM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList, hpr]
  have hend : ∀ s, dispatch (table ms k) (.range a b x) "end" [] c s = (.ok (.int b), s) :=
    fun s => by rw [dispatch_range (f := "end")]; rfl
  have hbeg : ∀ s, dispatch (table ms k) (.range a b x) "begin" [] c s = (.ok (.int a), s) :=
    fun s => by rw [dispatch_range (f := "begin")]; rfl
  have hex : ∀ s, dispatch (table ms k) (.range a b x) "exclude_end?" [] c s = (.ok (.bool x), s) :=
    fun s => by rw [dispatch_range (f := "exclude_end?")]; rfl
  rw [hL] at hcnt hfuel
  obtain ⟨S, hS, hSh, hSo, hSf⟩ := rangeIntLast_run (D := table ms k) (st := st) (sv := .range a b x) (n := n) hex hn hfe hfs hcnt hfuel
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumU, cmpA, enumL, enumS,
    denoteArgs_nil, hbeg, hend, var]
  have hnb : isAVH st.heap (Value.int b) "NilClass" = false := rfl
  have hna : isAVH st.heap (Value.int a) "NilClass" = false := rfl
  simp only [hnb, hna, Bool.false_eq_true, ite_false]
  rw [hS, hV, hL]
  cases st; cases S; simp_all

/-- **`(..b).last(n)`**（`...b` も。`0 <= n < 2^24`）: 終わり（端を含まなければ `b - 1`）までの `n` 個の Integer の新しい配列。 -/
theorem beginless_last_call {ms : Methods} {k : Nat} {b : Int} {x : Bool} {n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#last")
    (hfe : Fits c.mode (if x then b - 1 else b)) (hfs : Fits c.mode ((if x then b - 1 else b) - n))
    (hcnt : n < 16777216) (hfuel : n < c.fuel) :
    table ms (k + 1) (methodKey "Range" "last") [.frange .nil (.int b) x, .int n] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (intsFrom ((if x then b - 1 else b) - n + 1) n)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeLast, invokeBuiltinO, invokeDefO, Methods.find?]
  have hpr : rangeIntLastE.hasProcRet = false := by decide
  simp [rangeLastM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList, hpr]
  have hend : ∀ s, dispatch (table ms k) (.frange .nil (.int b) x) "end" [] c s = (.ok (.int b), s) :=
    fun s => by rw [dispatch_frange (f := "end") (vs := [])]; rfl
  have hbeg : ∀ s, dispatch (table ms k) (.frange .nil (.int b) x) "begin" [] c s = (.ok .nil, s) :=
    fun s => by rw [dispatch_frange (f := "begin") (vs := [])]; rfl
  have hex : ∀ s, dispatch (table ms k) (.frange .nil (.int b) x) "exclude_end?" [] c s = (.ok (.bool x), s) :=
    fun s => by rw [dispatch_frange (f := "exclude_end?") (vs := [])]; rfl
  obtain ⟨S, hS, hSh, hSo, hSf⟩ := rangeIntLast_nil_run (D := table ms k) (st := st) (sv := .frange .nil (.int b) x) (n := n)
    hex hfe hfs hcnt hfuel
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumU, cmpA, enumL, enumS,
    denoteArgs_nil, hbeg, hend, var]
  have hnb : isAVH st.heap (Value.int b) "NilClass" = false := rfl
  have hnn : isAVH st.heap Value.nil "NilClass" = true := rfl
  simp only [hnb, hnn, Bool.false_eq_true, ite_false, ite_true]
  rw [hS]
  cases st; cases S; simp_all
end SpinelSem
