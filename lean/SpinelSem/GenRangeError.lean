import SpinelSem.GenProof

namespace SpinelSem.DSL

-- 相互再帰の定理を section の variable で書くため（引数を使わない側の定理にも入る）
set_option linter.unusedSectionVars false

open SpinelSem (IntMode Methods MethodDef St eval evalArgs evalLit evalBinOp intBinOp liftE inInt64 Value invokeO invokeDefO)

/-!
# 範囲外の入力で Spinel が RangeError になること（GenFn）

`GenCodegenRangeErrorSpinel`（`Correct.lean`）の証明。
CRuby モードのモデルが値を持つ（多倍長なら計算が終わる）のに、Spinel モードのモデルが値を持たないなら、
その差は int64 の検査（`chkM`）が失敗したことだけから来る。評価器の Spinel モードでは、
同じ場所で `RangeError: integer overflow in <op>` が投げられる。

式のレベル（`GExpr.raise_toExpr`）では、CRuby モードの評価をなぞりながら Spinel モードの評価が
最初に失敗する場所を探す。そこより前の部分式は `GExpr.eval_toExpr`（Spinel モード）で正常に評価される。
-/

/-- Spinel モードで、十分な fuel を与えると `RangeError` で止まり、出力は変えない。 -/
def RaisesRange (ms : Methods) (st : St) (e : Expr) : Prop :=
  ∃ N, ∀ fuel, N ≤ fuel → ∃ msg st',
    eval .spinel ms fuel e st = (.error (.exc "RangeError" msg), st') ∧ st'.out = st.out

/-- 引数の列の評価が `RangeError` で止まる。 -/
def ArgsRaiseRange (ms : Methods) (st : St) (es : List Expr) : Prop :=
  ∃ N, ∀ fuel, N ≤ fuel → ∃ msg st',
    evalArgs .spinel ms fuel es st = (.error (.exc "RangeError" msg), st') ∧ st'.out = st.out

theorem chkM_spinel_none {n : Int} (h : chkM .spinel n = none) (op : String) :
    IntMode.spinel.check op n = .error (.exc "RangeError" s!"integer overflow in {op}") := by
  simp only [chkM, chk] at h
  split at h
  · simp at h
  · simp [IntMode.check, *]

/-! ## 評価器の補題: エラーの伝わり方 -/

section
variable {ms : Methods} {st : St}

theorem raises_binop_left {op : BinOp} {a b : Expr} (ha : RaisesRange ms st a) :
    RaisesRange ms st (.binop op a b) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [eval, h], hout⟩

theorem raises_binop_right {op : BinOp} {a b : Expr} {va : Value} (ha : EvalsTo .spinel ms st a va)
    (hb : RaisesRange ms st b) : RaisesRange ms st (.binop op a b) := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨N, hN⟩ := hb
  refine ⟨max Na N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [eval, hNa j (by omega), h], hout⟩

theorem raises_binop_op {op : BinOp} {a b : Expr} {x y : Int}
    (ha : EvalsTo .spinel ms st a (.int x)) (hb : EvalsTo .spinel ms st b (.int y))
    (h : ∃ msg, evalBinOp .spinel op (.int x) (.int y) = .error (.exc "RangeError" msg)) :
    RaisesRange ms st (.binop op a b) := by
  obtain ⟨msg, h⟩ := h
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨Nb, hNb⟩ := hb
  refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  exact ⟨msg, st, by simp only [eval, hNa j (by omega), hNb j (by omega), binopO, h, liftE], rfl⟩

theorem raises_ite_cond {c t e : Expr} (hc : RaisesRange ms st c) : RaisesRange ms st (.ite c t e) := by
  obtain ⟨N, hN⟩ := hc
  refine ⟨N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [eval, h], hout⟩

theorem raises_ite_branch {c t e : Expr} {b : Bool} (hc : EvalsTo .spinel ms st c (.bool b))
    (hbr : RaisesRange ms st (if b then t else e)) : RaisesRange ms st (.ite c t e) := by
  obtain ⟨Nc, hNc⟩ := hc
  obtain ⟨N, hN⟩ := hbr
  refine ⟨max Nc N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  have ht : (Value.bool b).truthy = b := by cases b <;> rfl
  exact ⟨msg, st', by simp only [eval, hNc j (by omega), ht, h], hout⟩

theorem raises_args_head {a : Expr} {as : List Expr} (ha : RaisesRange ms st a) :
    ArgsRaiseRange ms st (a :: as) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [evalArgs, h], hout⟩

theorem raises_args_tail {a : Expr} {as : List Expr} {v : Value} (ha : EvalsTo .spinel ms st a v)
    (has : ArgsRaiseRange ms st as) : ArgsRaiseRange ms st (a :: as) := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨N, hN⟩ := has
  refine ⟨max Na N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [evalArgs, hNa j (by omega), h], hout⟩

theorem raises_call_args {fn : String} {args : List Expr} (h : ArgsRaiseRange ms st args) :
    RaisesRange ms st (.call fn args) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [eval, h], hout⟩

theorem raises_call_body {fn : String} {md : MethodDef} {args : List Expr} {vs : List Value}
    (hms : SpinelSem.Methods.find? ms fn = some md) (hmd : md.body.hasProcRet = false) (hmr : md.rest = none)
    (hargs : ∃ N, ∀ fuel, N ≤ fuel → evalArgs .spinel ms fuel args st = (.ok vs, st))
    (hlen : md.params.length = vs.length)
    (hbody : RaisesRange ms { st with env := md.params.zip vs } md.body) :
    RaisesRange ms st (.call fn args) := by
  obtain ⟨Na, hNa⟩ := hargs
  obtain ⟨N, hN⟩ := hbody
  refine ⟨max Na N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, { st' with env := st.env, frames := st.frames },
    by simp only [eval, hNa j (by omega), invokeO, invokeDefO, hms, hmd, hmr, SpinelSem.withHomeO_false, hlen, ↓reduceIte, h, catchRetO_exc,
      SpinelSem.excFix_exc], hout⟩

theorem raises_puts_args {args : List Expr} (h : ArgsRaiseRange ms st args) :
    RaisesRange ms st (.puts args) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨msg, st', h, hout⟩ := hN j (by omega)
  exact ⟨msg, st', by simp only [eval, h], hout⟩
end

/-! ## モデルの補題: Spinel モードの値は CRuby モードの値と同じ -/

section
variable {cC cS : List Int → Option Int} (hagree : ∀ vs w, cS vs = some w → cC vs = some w) {ρ : Env}

include hagree in
theorem GExpr.den_agree {e : GExpr} {v w : Int}
    (hs : e.den .spinel cS ρ = some w) (hc : e.den .cruby cC ρ = some v) : w = v := by
  rw [GExpr.den_mono chkM_spinel_cruby hagree ρ e hs] at hc; exact Option.some.inj hc

include hagree in
theorem GCond.den_agree {c : GCond} {v w : Bool}
    (hs : c.den .spinel cS ρ = some w) (hc : c.den .cruby cC ρ = some v) : w = v := by
  rw [GCond.den_mono chkM_spinel_cruby hagree ρ c hs] at hc; exact Option.some.inj hc

include hagree in
theorem GArgs.den_agree {as : GArgs} {v w : List Int}
    (hs : as.den .spinel cS ρ = some w) (hc : as.den .cruby cC ρ = some v) : w = v := by
  rw [GArgs.den_mono chkM_spinel_cruby hagree ρ as hs] at hc; exact Option.some.inj hc
end

/-! ## Spinel モードの値は int64 に収まる

Spinel モードの意味は、リテラルと演算の結果を `chkM` で検査するので、変数と呼び出しの結果が収まれば、値も int64 に収まる。
評価器は int64 の外の被演算子（Bignum）を含む演算を検査しない（`IntMode.checkArgs`）ので、RangeError になる場所では
被演算子が収まることを使う（docs/decisions/2026-12-18-bignum.md）。 -/

theorem chkM_spinel_range {n v : Int} (h : chkM .spinel n = some v) : inInt64 v = true := by
  simp only [chkM, chk] at h
  split at h
  · cases h; assumption
  · cases h

/-- 0 は int64 に収まる。 -/
theorem inInt64_zero : inInt64 0 = true := by decide

/-- 引数の名前と値の組の環境で、値がすべて int64 に収まれば、どの変数の値も収まる（ない変数は 0）。 -/
theorem get_zip_range (ps : List String) (xs : List Int) (h : ∀ x ∈ xs, inInt64 x = true) (y : String) :
    inInt64 (Env.get (ps.zip xs) y) = true := by
  induction ps generalizing xs with
  | nil => simpa [Env.get] using inInt64_zero
  | cons p ps ih =>
    cases xs with
    | nil => simpa [Env.get] using inInt64_zero
    | cons x xs =>
      simp only [List.zip_cons_cons, Env.get, List.lookup]
      split
      · simpa using h x (by simp)
      · exact ih xs (fun z hz => h z (by simp [hz]))

section
variable {cS : List Int → Option Int}
  (hcS : ∀ vs w, (∀ x ∈ vs, inInt64 x = true) → cS vs = some w → inInt64 w = true)
  {ρ : Env} (hρ : ∀ x, inInt64 (ρ.get x) = true)

include hcS hρ in
mutual
theorem GExpr.den_spinel_range : (e : GExpr) → {v : Int} → e.den .spinel cS ρ = some v → inInt64 v = true
  | .lit _, _, h => chkM_spinel_range h
  | .var x, _, h => by
    simp only [GExpr.den, Option.some.injEq] at h
    subst h; exact hρ x
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    exact chkM_spinel_range h
  | .div a b, _, h | .mod a b, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h
    · exact chkM_spinel_range h
  | .ite c t e, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, _, h⟩ := h
    cases b
    · exact GExpr.den_spinel_range e (by simpa using h)
    · exact GExpr.den_spinel_range t (by simpa using h)
  | .call as, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, h⟩ := h
    exact hcS vs _ (GArgs.den_spinel_range as hvs) h

theorem GArgs.den_spinel_range :
    (as : GArgs) → {vs : List Int} → as.den .spinel cS ρ = some vs → ∀ x ∈ vs, inInt64 x = true
  | .nil, _, h => by
    simp only [GArgs.den, Option.some.injEq] at h
    subst h; simp
  | .cons a as, _, h => by
    simp only [GArgs.den, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs', rfl⟩ := h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact GExpr.den_spinel_range a hv
    · exact GArgs.den_spinel_range as hvs' x hx
end
end

/-! ## 式のレベル -/

section
variable (ms : Methods) (md : MethodDef) (fn : String)
  (hms : SpinelSem.Methods.find? ms fn = some md)
  (hmd : md.body.hasProcRet = false)
  (hmr : md.rest = none)
  (cC cS : List Int → Option Int)
  (hagree : ∀ vs w, cS vs = some w → cC vs = some w)
  (hcallS : ∀ (vs : List Int) (v : Int), vs.length = md.params.length → cS vs = some v →
    ∀ st : St, EvalsTo .spinel ms { st with env := md.params.zip (vs.map Value.int) } md.body (.int v))
  (hcallR : ∀ (vs : List Int) (v : Int), vs.length = md.params.length → (∀ x ∈ vs, inInt64 x = true) →
    cC vs = some v → cS vs = none →
    ∀ st : St, RaisesRange ms { st with env := md.params.zip (vs.map Value.int) } md.body)
  (hcSr : ∀ vs w, (∀ x ∈ vs, inInt64 x = true) → cS vs = some w → inInt64 w = true)
  (st : St) (ρ : Env) (hρr : ∀ x, inInt64 (ρ.get x) = true)

include hms hmd hmr hagree hcallS hcallR hcSr hρr in
mutual
theorem GExpr.raise_toExpr :
    (e : GExpr) → (v : Int) →
    (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ e.arities, k = md.params.length) →
    (∀ n ∈ e.lits, inInt64 n = true) →
    e.den .cruby cC ρ = some v → e.den .spinel cS ρ = none →
    RaisesRange ms st (e.toExpr fn)
  | .lit n, _, _, _, hl, _, hs => by
    simp [GExpr.den, chkM, chk, hl n (by simp [GExpr.lits])] at hs
  | .var _, _, _, _, _, _, hs => by simp [GExpr.den] at hs
  | .add a b, v, hx, har, hl, hc, hs | .sub a b, v, hx, har, hl, hc, hs
  | .mul a b, v, hx, har, hl, hc, hs => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨va, ha, vb, hb, hv⟩ := hc
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have hxb : ∀ x ∈ b.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have hara : ∀ k ∈ a.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have harb : ∀ k ∈ b.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    have hlb : ∀ n ∈ b.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    simp only [GExpr.toExpr]
    cases hsa : a.den .spinel cS ρ with
    | none => exact raises_binop_left (GExpr.raise_toExpr a va hxa hara hla ha hsa)
    | some va' =>
      obtain rfl := GExpr.den_agree hagree hsa ha
      have Ea := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ a va' hxa hara hsa
      cases hsb : b.den .spinel cS ρ with
      | none => exact raises_binop_right Ea (GExpr.raise_toExpr b vb hxb harb hlb hb hsb)
      | some vb' =>
        obtain rfl := GExpr.den_agree hagree hsb hb
        have Eb := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ b vb' hxb harb hsb
        have hn := hs
        simp only [GExpr.den, bind, Option.bind, hsa, hsb] at hn
        have hra := GExpr.den_spinel_range hcSr hρr a hsa
        have hrb := GExpr.den_spinel_range hcSr hρr b hsb
        exact raises_binop_op Ea Eb (by simp [evalBinOp, intBinOp, IntMode.checkArgs, hra, hrb, chkM_spinel_none hn])
  | .div a b, v, hx, har, hl, hc, hs | .mod a b, v, hx, har, hl, hc, hs => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨va, ha, vb, hb, hv⟩ := hc
    have hb0 : vb ≠ 0 := fun h => by simp [h] at hv
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have hxb : ∀ x ∈ b.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have hara : ∀ k ∈ a.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have harb : ∀ k ∈ b.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    have hlb : ∀ n ∈ b.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    simp only [GExpr.toExpr]
    cases hsa : a.den .spinel cS ρ with
    | none => exact raises_binop_left (GExpr.raise_toExpr a va hxa hara hla ha hsa)
    | some va' =>
      obtain rfl := GExpr.den_agree hagree hsa ha
      have Ea := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ a va' hxa hara hsa
      cases hsb : b.den .spinel cS ρ with
      | none => exact raises_binop_right Ea (GExpr.raise_toExpr b vb hxb harb hlb hb hsb)
      | some vb' =>
        obtain rfl := GExpr.den_agree hagree hsb hb
        have Eb := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ b vb' hxb harb hsb
        have hn := hs
        simp only [GExpr.den, bind, Option.bind, hsa, hsb, hb0, ↓reduceIte] at hn
        have hra := GExpr.den_spinel_range hcSr hρr a hsa
        have hrb := GExpr.den_spinel_range hcSr hρr b hsb
        exact raises_binop_op Ea Eb (by simp [evalBinOp, intBinOp, hb0, IntMode.checkArgs, hra, hrb, chkM_spinel_none hn])
  | .ite c t e, v, hx, har, hl, hc, hs => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨bc, hcc, hv⟩ := hc
    have hxc : ∀ x ∈ c.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have harc : ∀ k ∈ c.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have hlc : ∀ n ∈ c.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    simp only [GExpr.toExpr]
    cases hsc : c.den .spinel cS ρ with
    | none => exact raises_ite_cond (GCond.raise_toExpr c bc hxc harc hlc hcc hsc)
    | some bc' =>
      obtain rfl := GCond.den_agree hagree hsc hcc
      have Ec := GCond.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ c bc' hxc harc hsc
      have hn := hs
      simp only [GExpr.den, bind, Option.bind, hsc] at hn
      cases bc' with
      | true =>
        simp only [↓reduceIte] at hn hv
        exact raises_ite_branch Ec (GExpr.raise_toExpr t v
          (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h]))
          (fun n h => hl n (by simp [GExpr.lits, h])) hv hn)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hn hv
        exact raises_ite_branch Ec (GExpr.raise_toExpr e v
          (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h]))
          (fun n h => hl n (by simp [GExpr.lits, h])) hv hn)
  | .call as, v, hx, har, hl, hc, hs => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨vs, hvs, hv⟩ := hc
    have hxs : ∀ x ∈ as.vars, _ := fun x h => hx x (by simp [GExpr.vars, h])
    have hars : ∀ k ∈ as.arities, _ := fun k h => har k (by simp [GExpr.arities, h])
    have hls : ∀ n ∈ as.lits, _ := fun n h => hl n (by simp [GExpr.lits, h])
    simp only [GExpr.toExpr]
    cases hss : as.den .spinel cS ρ with
    | none => exact raises_call_args (GArgs.raise_toExprs as vs hxs hars hls hvs hss)
    | some vs' =>
      obtain rfl := GArgs.den_agree hagree hss hvs
      have hn := hs
      simp only [GExpr.den, bind, Option.bind, hss] at hn
      have hF := GArgs.eval_toExprs .spinel ms md fn hms hmd hmr cS hcallS st ρ as vs' hxs hars hss
      have hlen : vs'.length = md.params.length := by
        have h1 := Forall2.length_eq hF
        simp only [GArgs.toExprs_length, List.length_map] at h1
        rw [← h1]; exact har as.len (by simp [GExpr.arities])
      exact raises_call_body hms hmd hmr (evalArgs_of_forall2 .spinel ms st hF) (by simp [hlen])
        (hcallR vs' v hlen (GArgs.den_spinel_range hcSr hρr as hss) hv hn st)

theorem GCond.raise_toExpr :
    (c : GCond) → (v : Bool) →
    (∀ x ∈ c.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ c.arities, k = md.params.length) →
    (∀ n ∈ c.lits, inInt64 n = true) →
    c.den .cruby cC ρ = some v → c.den .spinel cS ρ = none →
    RaisesRange ms st (c.toExpr fn)
  | .lt a b, v, hx, har, hl, hc, hs | .le a b, v, hx, har, hl, hc, hs
  | .eq a b, v, hx, har, hl, hc, hs => by
    simp only [GCond.den, bind, pure, Option.bind_eq_some_iff] at hc
    obtain ⟨va, ha, vb, hb, hv⟩ := hc
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [GCond.vars, h])
    have hxb : ∀ x ∈ b.vars, _ := fun x h => hx x (by simp [GCond.vars, h])
    have hara : ∀ k ∈ a.arities, _ := fun k h => har k (by simp [GCond.arities, h])
    have harb : ∀ k ∈ b.arities, _ := fun k h => har k (by simp [GCond.arities, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [GCond.lits, h])
    have hlb : ∀ n ∈ b.lits, _ := fun n h => hl n (by simp [GCond.lits, h])
    simp only [GCond.toExpr]
    cases hsa : a.den .spinel cS ρ with
    | none => exact raises_binop_left (GExpr.raise_toExpr a va hxa hara hla ha hsa)
    | some va' =>
      have Ea := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ a va' hxa hara hsa
      cases hsb : b.den .spinel cS ρ with
      | none => exact raises_binop_right Ea (GExpr.raise_toExpr b vb hxb harb hlb hb hsb)
      | some vb' => simp [GCond.den, hsa, hsb] at hs

theorem GArgs.raise_toExprs :
    (as : GArgs) → (vs : List Int) →
    (∀ x ∈ as.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ as.arities, k = md.params.length) →
    (∀ n ∈ as.lits, inInt64 n = true) →
    as.den .cruby cC ρ = some vs → as.den .spinel cS ρ = none →
    ArgsRaiseRange ms st (as.toExprs fn)
  | .nil, _, _, _, _, _, hs => by simp [GArgs.den] at hs
  | .cons a as, vs, hx, har, hl, hc, hs => by
    simp only [GArgs.den, bind, pure, Option.bind_eq_some_iff] at hc
    obtain ⟨v, hva, vs', hvs, _⟩ := hc
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [GArgs.vars, h])
    have hxs : ∀ x ∈ as.vars, _ := fun x h => hx x (by simp [GArgs.vars, h])
    have hara : ∀ k ∈ a.arities, _ := fun k h => har k (by simp [GArgs.arities, h])
    have hars : ∀ k ∈ as.arities, _ := fun k h => har k (by simp [GArgs.arities, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [GArgs.lits, h])
    have hls : ∀ n ∈ as.lits, _ := fun n h => hl n (by simp [GArgs.lits, h])
    simp only [GArgs.toExprs]
    cases hsa : a.den .spinel cS ρ with
    | none => exact raises_args_head (GExpr.raise_toExpr a v hxa hara hla hva hsa)
    | some v' =>
      have Ea := GExpr.eval_toExpr .spinel ms md fn hms hmd hmr cS hcallS st ρ a v' hxa hara hsa
      cases hss : as.den .spinel cS ρ with
      | none => exact raises_args_tail Ea (GArgs.raise_toExprs as vs' hxs hars hls hvs hss)
      | some _ => simp [GArgs.den, hsa, hss] at hs
end
end

/-! ## 関数とプログラムのレベル -/

/-- int64 に収まる入力で、Spinel モードの意味の値は int64 に収まる。 -/
theorem GenFn.denoteM_spinel_range (f : GenFn) :
    (k : Nat) → (xs : List Int) → (∀ x ∈ xs, inInt64 x = true) → {w : Int} → f.denoteM .spinel k xs = some w →
    inInt64 w = true
  | 0, _, _, _, h => by simp [GenFn.denoteM] at h
  | k + 1, xs, hxs, _, h => by
    simp only [GenFn.denoteM] at h
    exact GExpr.den_spinel_range (fun vs w hr h' => f.denoteM_spinel_range k vs hr h')
      (get_zip_range f.params xs hxs) f.body h

theorem GenFn.raise_body (f : GenFn) (hwf : f.WF) (hlits : f.LitsInRange) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) :
    (k : Nat) → (vs : List Int) → (v : Int) → vs.length = f.params.length → (∀ x ∈ vs, inInt64 x = true) →
    f.denoteM .cruby k vs = some v → f.denoteM .spinel k vs = none →
    ∀ st : St, RaisesRange ms { st with env := f.params.zip (vs.map Value.int) } f.codegen.body
  | 0, _, _, _, _, hc, _, _ => by simp [GenFn.denoteM] at hc
  | k + 1, vs, v, hl, hvs, hc, hs, st => by
    simp only [GenFn.denoteM] at hc hs
    exact GExpr.raise_toExpr ms f.codegen f.name hms f.codegen_noProcRet f.codegen_rest (f.denoteM .cruby k) (f.denoteM .spinel k)
      (fun _ _ h => f.denoteM_mono chkM_spinel_cruby k k (Nat.le_refl _) h)
      (fun vs' v' hl' hv' st' => f.eval_body hwf .spinel ms hms k vs' v' hl' hv' st')
      (fun vs' v' hl' hr' hc' hs' st' => f.raise_body hwf hlits ms hms k vs' v' hl' hr' hc' hs' st')
      (fun vs' w hr' h => f.denoteM_spinel_range k vs' hr' h)
      { st with env := f.params.zip (vs.map Value.int) } (f.params.zip vs) (get_zip_range f.params vs hvs) f.body v
      (fun x hx => by
        have := lookup_zip_map x f.params vs hl.symm (hwf.2.2.2.2.2.1 x hx)
        simpa [Env.get] using this)
      hwf.2.2.2.2.2.2 hlits hc hs

theorem GenFn.runProgram_raises (f : GenFn) (hwf : f.WF) (hlits : f.LitsInRange) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ xs, chkM .spinel x = some x)
    {k : Nat} {v : Int} (hc : f.denote k xs = some v) (hs : f.denoteChecked k xs = none) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      SpinelSem.runProgram .spinel fuel (f.program xs) =
        { stdout := "", error := some (.exc "RangeError" msg) } := by
  let st0 : St := { env := [], out := [] }
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, GenFn.codegen]
  have hargs := evalArgs_of_forall2 .spinel [f.codegen] st0 (lits_evals .spinel [f.codegen] st0 _ hin)
  have hxs : ∀ x ∈ xs, inInt64 x = true := fun x hx => chkM_spinel_range (hin x hx)
  have hbody := f.raise_body hwf hlits [f.codegen] hms k xs v hl hxs hc hs st0
  have hcall : RaisesRange [f.codegen] st0 (.call f.name (xs.map Expr.int)) :=
    raises_call_body hms f.codegen_noProcRet f.codegen_rest hargs (by simp [GenFn.codegen, hl]) hbody
  obtain ⟨N, hN⟩ := raises_puts_args (raises_args_head (as := []) hcall)
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨msg, st', h, hout⟩ := hN fuel hf
  refine ⟨msg, ?_⟩
  rw [SpinelSem.runProgram_of_noWhile (f.program_noWhile xs) (f.program_noHandler xs)]
  simp only [SpinelSem.spinelPromotion_of_noBig (f.program_noWhile xs) (f.program_noBig hlits xs hxs)]
  simp only [GenFn.program, SpinelSem.runTop, f.codegen_topDefOk hwf, ↓reduceIte]
  rw [h]
  simp [SpinelSem.St.stdout, hout, st0]

/-! ## 範囲外の定理 -/

theorem gen_codegen_range_error_spinel : GenCodegenRangeErrorSpinel := by
  intro f xs v hwf hl hlits hxs ⟨k, hk⟩ hnot
  have hs : f.denoteChecked k xs = none := by
    cases h : f.denoteChecked k xs with
    | none => rfl
    | some w => exact absurd ⟨hxs, k, by simp [h]⟩ hnot
  exact f.runProgram_raises hwf hlits xs hl (fun x hx => by simp [chkM, chk, hxs x hx]) hk hs

/-! ## 統一版の境界の定理 -/

/-- 範囲の制限に収まるなら `gen_codegen_correct`、収まらないなら `gen_codegen_range_error_spinel`
（CRuby モードは常に前者）。 -/
theorem gen_codegen_exact : GenCodegenExact := by
  intro f xs v m hwf hl hlits hxs hd
  by_cases hr : f.InRangeIn m xs
  · obtain ⟨N, hN⟩ := gen_codegen_correct f xs v m hwf hl hd hr
    exact ⟨N, fun fuel hf => ⟨fun _ => hN fuel hf, fun h => absurd hr h⟩⟩
  · cases m with
    | cruby => exact absurd trivial hr
    | spinel =>
      obtain ⟨N, hN⟩ := gen_codegen_range_error_spinel f xs v hwf hl hlits hxs hd hr
      refine ⟨N, fun fuel hf => ⟨fun h => absurd h hr, fun _ => ?_⟩⟩
      obtain ⟨msg, h⟩ := hN fuel hf
      exact ⟨by rw [h], msg, by rw [h]⟩

/-! ## Spinel モードのモデルの値は int64 に収まる（具体例で InRange でないことを示すのに使う） -/

theorem lookup_zip_mem (y : String) {w : Int} : (ks : List String) → (xs : List Int) →
    List.lookup y (ks.zip xs) = some w → w ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | k :: ks, x :: xs, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · simp only [Option.some.injEq] at h; simp [h]
    · exact List.mem_cons_of_mem _ (lookup_zip_mem y ks xs h)

theorem get_zip_inInt64 (ks : List String) (xs : List Int) (h : ∀ x ∈ xs, inInt64 x = true)
    (y : String) : inInt64 (Env.get (ks.zip xs) y) = true := by
  unfold Env.get
  cases hl : List.lookup y (ks.zip xs) with
  | none => decide
  | some w =>
    exact h w (lookup_zip_mem y ks xs hl)

section
variable {call : List Int → Option Int}
  (hcall : ∀ vs w, (∀ x ∈ vs, inInt64 x = true) → call vs = some w → inInt64 w = true)
  {ρ : Env} (hρ : ∀ y, inInt64 (ρ.get y) = true)

include hcall hρ in
mutual
theorem GExpr.den_spinel_inInt64 : (e : GExpr) → {v : Int} → e.den .spinel call ρ = some v → inInt64 v = true
  | .lit _, _, h | .add _ _, _, h | .sub _ _, _, h | .mul _ _, _, h | .div _ _, _, h
  | .mod _ _, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    first
    | exact (chkM_spinel_some.mp h).2 ▸ (chkM_spinel_some.mp h).1
    | obtain ⟨_, _, _, _, h⟩ := h
      first
      | exact (chkM_spinel_some.mp h).2 ▸ (chkM_spinel_some.mp h).1
      | split at h
        · simp at h
        · exact (chkM_spinel_some.mp h).2 ▸ (chkM_spinel_some.mp h).1
  | .var y, _, h => by simp only [GExpr.den, Option.some.injEq] at h; exact h ▸ hρ y
  | .ite c t e, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨bc, _, h⟩ := h
    cases bc
    · exact GExpr.den_spinel_inInt64 e (by simpa using h)
    · exact GExpr.den_spinel_inInt64 t (by simpa using h)
  | .call as, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, h⟩ := h
    exact hcall vs _ (GArgs.den_spinel_inInt64 as hvs) h

theorem GArgs.den_spinel_inInt64 : (as : GArgs) → {vs : List Int} → as.den .spinel call ρ = some vs →
    ∀ x ∈ vs, inInt64 x = true
  | .nil, _, h => by
    intro x hx
    simp only [GArgs.den, Option.some.injEq] at h
    subst h; simp at hx
  | .cons a as, _, h => by
    simp only [GArgs.den, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, vs, hvs, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact GExpr.den_spinel_inInt64 a hv
    · exact GArgs.den_spinel_inInt64 as hvs x hx
end
end

/-- 入力が int64 に収まるなら、Spinel モードのモデルの値も int64 に収まる。 -/
theorem GenFn.denoteChecked_inInt64 (f : GenFn) :
    (k : Nat) → {xs : List Int} → {v : Int} → (∀ x ∈ xs, inInt64 x = true) →
    f.denoteChecked k xs = some v → inInt64 v = true
  | 0, _, _, _, h => by simp [GenFn.denoteChecked, GenFn.denoteM] at h
  | k + 1, xs, _, hxs, h => by
    simp only [GenFn.denoteChecked, GenFn.denoteM] at h
    exact GExpr.den_spinel_inInt64
      (fun vs w hvs hw => f.denoteChecked_inInt64 k hvs hw)
      (get_zip_inInt64 f.params xs hxs) f.body h

end SpinelSem.DSL
