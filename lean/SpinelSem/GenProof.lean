import SpinelSem.CodegenProof

namespace SpinelSem.DSL

-- 相互再帰の定理を section の variable で書くため（引数を使わない側の定理にも入る）
set_option linter.unusedSectionVars false

open SpinelSem (IntMode Methods MethodDef St eval evalArgs evalLit evalBinOp intBinOp liftE inInt64 Value invokeO invokeDefO)

/-!
# `GenFn` のコード生成器の正しさの証明

`RecFn` の証明（`CodegenProof.lean`）の部品（`EvalsTo`、`Forall2`、`evalArgs_of_forall2`、
`lookup_zip_map`、`lits_evals`）を使い回す。

1. 式のレベル（`GExpr.eval_toExpr`）: 本体の中の呼び出しの意味 `call` が
   「生成したメソッドの本体を評価した値」と一致すると仮定すれば、生成した式はモデルの値に評価される
2. 関数のレベル（`GenFn.eval_body`）: 深さの上限 `k` についての帰納法で、1 の仮定を外す
3. モデルの単調性（`GenFn.denoteM_mono`）: 深さを増やしても、範囲の検査を外しても値は変わらない
-/

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} :
    {as : List α} → {bs : List β} → Forall2 R as bs → as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [Forall2.length_eq h]

theorem GArgs.toExprs_length (fn : String) : (as : GArgs) → (as.toExprs fn).length = as.len
  | .nil => rfl
  | .cons _ as => by simp [GArgs.toExprs, GArgs.len, GArgs.toExprs_length fn as]

/-! ## 式のレベル -/

section
variable (m : IntMode) (ms : Methods) (md : MethodDef) (fn : String)
  (hms : SpinelSem.Methods.find? ms fn = some md)
  -- 呼び出しの印を置かないメソッド（生成したメソッドはそう。`GenFn.codegen_noProcRet`）
  (hmd : md.body.hasProcRet = false)
  -- 可変長引数のないメソッド（生成したメソッドはそう。`GenFn.codegen_rest`）
  (hmr : md.rest = none)
  (call : List Int → Option Int)
  (hcall : ∀ (vs : List Int) (v : Int), vs.length = md.params.length → call vs = some v →
    ∀ st : St, EvalsTo m ms { st with env := md.params.zip (vs.map Value.int) } md.body (.int v))
  (st : St) (ρ : Env)

include hms hmd hmr hcall in
mutual
theorem GExpr.eval_toExpr :
    (e : GExpr) → (v : Int) →
    (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ e.arities, k = md.params.length) →
    e.den m call ρ = some v →
    EvalsTo m ms st (e.toExpr fn) (.int v)
  | .lit n, v, _, _, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [GExpr.toExpr, eval, evalLit_of_chkM hv, liftE]⟩
  | .var x, v, hx, _, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [GExpr.den, Option.some.injEq] at hv
    subst hv
    simp [GExpr.toExpr, eval, hx x (by simp [GExpr.vars])]⟩
  | .add a b, v, hx, har, hv | .sub a b, v, hx, har, hv | .mul a b, v, hx, har, hv => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := GExpr.eval_toExpr a va
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) ha
    obtain ⟨Nb, hNb⟩ := GExpr.eval_toExpr b vb
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [GExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, checkArgs_of_chkM hv]
  | .div a b, v, hx, har, hv | .mod a b, v, hx, har, hv => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    have hb0 : vb ≠ 0 := fun h => by simp [h] at hv
    simp only [hb0, ↓reduceIte] at hv
    obtain ⟨Na, hNa⟩ := GExpr.eval_toExpr a va
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) ha
    obtain ⟨Nb, hNb⟩ := GExpr.eval_toExpr b vb
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [GExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, hb0, checkArgs_of_chkM hv]
  | .ite c t e, v, hx, har, hv => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨bc, hc, hv⟩ := hv
    obtain ⟨Nc, hNc⟩ := GCond.eval_toExpr c bc
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) hc
    cases bc with
    | true =>
      obtain ⟨Nt, hNt⟩ := GExpr.eval_toExpr t v
        (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h]))
        (by simpa using hv)
      refine ⟨max Nc Nt + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [GExpr.toExpr, eval, hNc k (by omega)]
      simpa [Value.truthy] using hNt k (by omega)
    | false =>
      obtain ⟨Ne, hNe⟩ := GExpr.eval_toExpr e v
        (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h]))
        (by simpa using hv)
      refine ⟨max Nc Ne + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [GExpr.toExpr, eval, hNc k (by omega)]
      simpa [Value.truthy] using hNe k (by omega)
  | .call as, v, hx, har, hv => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨vs, hvs, hv⟩ := hv
    have hF := GArgs.eval_toExprs as vs
      (fun x h => hx x (by simp [GExpr.vars, h])) (fun k h => har k (by simp [GExpr.arities, h])) hvs
    obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m ms st hF
    have hlen : vs.length = md.params.length := by
      have h1 := Forall2.length_eq hF
      simp only [GArgs.toExprs_length, List.length_map] at h1
      rw [← h1]; exact har as.len (by simp [GExpr.arities])
    obtain ⟨Nb, hNb⟩ := hcall vs v hlen hv st
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    simp only [GExpr.toExpr, eval, hNa j (by omega), invokeO, invokeDefO, hms, hmr, hmd, SpinelSem.withHomeO_false]
    have hlen' : md.params.length = (vs.map Value.int).length := by simp [hlen]
    simp only [hlen', ↓reduceIte]
    rw [hNb j (by omega)]
    rfl

theorem GCond.eval_toExpr :
    (c : GCond) → (v : Bool) →
    (∀ x ∈ c.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ c.arities, k = md.params.length) →
    c.den m call ρ = some v →
    EvalsTo m ms st (c.toExpr fn) (.bool v)
  | .lt a b, v, hx, har, hv | .le a b, v, hx, har, hv | .eq a b, v, hx, har, hv => by
    simp only [GCond.den, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := GExpr.eval_toExpr a va
      (fun x h => hx x (by simp [GCond.vars, h])) (fun k h => har k (by simp [GCond.arities, h])) ha
    obtain ⟨Nb, hNb⟩ := GExpr.eval_toExpr b vb
      (fun x h => hx x (by simp [GCond.vars, h])) (fun k h => har k (by simp [GCond.arities, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [GCond.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp_all [SpinelSem.binopO, liftE, evalBinOp, intBinOp]

theorem GArgs.eval_toExprs :
    (as : GArgs) → (vs : List Int) →
    (∀ x ∈ as.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ k ∈ as.arities, k = md.params.length) →
    as.den m call ρ = some vs →
    Forall2 (EvalsTo m ms st) (as.toExprs fn) (vs.map Value.int)
  | .nil, vs, _, _, hv => by
    simp only [GArgs.den, Option.some.injEq] at hv
    subst hv; exact .nil
  | .cons a as, vs, hx, har, hv => by
    simp only [GArgs.den, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨v, hva, vs', hvs, hv⟩ := hv
    simp only [Option.some.injEq] at hv
    subst hv
    exact .cons
      (GExpr.eval_toExpr a v (fun x h => hx x (by simp [GArgs.vars, h]))
        (fun k h => har k (by simp [GArgs.arities, h])) hva)
      (GArgs.eval_toExprs as vs' (fun x h => hx x (by simp [GArgs.vars, h]))
        (fun k h => har k (by simp [GArgs.arities, h])) hvs)
end
end

/-! ## 関数のレベル -/

/-- 生成した本体を、引数の値を束縛した環境で評価すると、モデルの値になる（深さ `k` についての帰納法）。 -/
theorem GenFn.eval_body (f : GenFn) (hwf : f.WF) (m : IntMode) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) :
    (k : Nat) → (vs : List Int) → (v : Int) → vs.length = f.params.length →
    f.denoteM m k vs = some v →
    ∀ st : St, EvalsTo m ms { st with env := f.params.zip (vs.map Value.int) } f.codegen.body (.int v)
  | 0, _, _, _, hv, _ => by simp [GenFn.denoteM] at hv
  | k + 1, vs, v, hl, hv, st => by
    have hvars := hwf.2.2.2.2.2.1
    have har := hwf.2.2.2.2.2.2
    simp only [GenFn.denoteM] at hv
    exact GExpr.eval_toExpr m ms f.codegen f.name hms f.codegen_noProcRet f.codegen_rest (f.denoteM m k)
      (fun vs' v' hl' hv' st' => f.eval_body hwf m ms hms k vs' v' hl' hv' st')
      { st with env := f.params.zip (vs.map Value.int) } (f.params.zip vs) f.body v
      (fun x hx => by
        have := lookup_zip_map x f.params vs hl.symm (hvars x hx)
        simpa [Env.get] using this)
      har hv

/-- 生成したプログラム `def f ...; puts f(xs)` は、モードつきのモデルの値を出力して正常終了する。 -/
theorem GenFn.runProgram_correct (f : GenFn) (hwf : f.WF) (m : IntMode) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ xs, chkM m x = some x)
    {k : Nat} {v : Int} (hv : f.denoteM m k xs = some v) :
    ∃ N, ∀ fuel, N ≤ fuel → SpinelSem.runProgram m fuel (f.program xs) = expected v := by
  let st0 : St := { env := [], out := [] }
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, GenFn.codegen]
  obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m [f.codegen] st0 (lits_evals m [f.codegen] st0 _ hin)
  obtain ⟨Nb, hNb⟩ := f.eval_body hwf m [f.codegen] hms k xs v hl hv st0
  have hcall : EvalsTo m [f.codegen] st0 (.call f.name (xs.map Expr.int)) (.int v) := by
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    simp only [eval, hNa j (by omega), invokeO, invokeDefO, hms, f.codegen_rest, GenFn.codegen_noProcRet, SpinelSem.withHomeO_false]
    have hlen' : f.codegen.params.length = (xs.map Value.int).length := by
      simp [GenFn.codegen, hl]
    simp only [hlen', ↓reduceIte]
    have hz : f.codegen.params = f.params := rfl
    rw [hz, hNb j (by omega)]
    rfl
  obtain ⟨Np, hNp⟩ := evalArgs_of_forall2 m [f.codegen] st0 (.cons hcall .nil)
  refine ⟨Np + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  rw [SpinelSem.runProgram_of_noWhile (f.program_noWhile xs) (f.program_noHandler xs)]
  simp only [GenFn.program, SpinelSem.runTop, f.codegen_topDefOk hwf, ↓reduceIte, eval]
  rw [hNp j (by omega)]
  simp [expected, SpinelSem.St.stdout, st0]

/-! ## モデルの単調性 -/

section
variable {m₁ m₂ : IntMode} (hm : ∀ n w, chkM m₁ n = some w → chkM m₂ n = some w)
  {c₁ c₂ : List Int → Option Int} (hc : ∀ vs w, c₁ vs = some w → c₂ vs = some w) (ρ : Env)

include hm hc in
mutual
theorem GExpr.den_mono : (e : GExpr) → {v : Int} → e.den m₁ c₁ ρ = some v → e.den m₂ c₂ ρ = some v
  | .lit _, _, h => hm _ _ h
  | .var _, _, h => h
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨va, ha, vb, hb, h⟩ := h
    exact ⟨va, GExpr.den_mono a ha, vb, GExpr.den_mono b hb, hm _ _ h⟩
  | .div a b, _, h | .mod a b, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨va, ha, vb, hb, h⟩ := h
    refine ⟨va, GExpr.den_mono a ha, vb, GExpr.den_mono b hb, ?_⟩
    by_cases h0 : vb = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte] at h ⊢; exact hm _ _ h
  | .ite c t e, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨bc, hbc, h⟩ := h
    refine ⟨bc, GCond.den_mono c hbc, ?_⟩
    cases bc
    · simpa using GExpr.den_mono e (by simpa using h)
    · simpa using GExpr.den_mono t (by simpa using h)
  | .call as, _, h => by
    simp only [GExpr.den, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, h⟩ := h
    exact ⟨vs, GArgs.den_mono as hvs, hc _ _ h⟩

theorem GCond.den_mono : (c : GCond) → {v : Bool} → c.den m₁ c₁ ρ = some v → c.den m₂ c₂ ρ = some v
  | .lt a b, _, h | .le a b, _, h | .eq a b, _, h => by
    simp only [GCond.den, bind, pure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨va, ha, vb, hb, h⟩ := h
    exact ⟨va, GExpr.den_mono a ha, vb, GExpr.den_mono b hb, h⟩

theorem GArgs.den_mono : (as : GArgs) → {vs : List Int} → as.den m₁ c₁ ρ = some vs → as.den m₂ c₂ ρ = some vs
  | .nil, _, h => h
  | .cons a as, _, h => by
    simp only [GArgs.den, bind, pure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, vs, hvs, h⟩ := h
    exact ⟨v, GExpr.den_mono a hv, vs, GArgs.den_mono as hvs, h⟩
end
end

/-- 深さの上限を増やしても、範囲の検査を（同じか、より緩いものに）変えても、値は変わらない。 -/
theorem GenFn.denoteM_mono (f : GenFn) {m₁ m₂ : IntMode}
    (hm : ∀ n w, chkM m₁ n = some w → chkM m₂ n = some w) :
    (k k' : Nat) → k ≤ k' → {xs : List Int} → {v : Int} →
    f.denoteM m₁ k xs = some v → f.denoteM m₂ k' xs = some v
  | 0, _, _, _, _, h => by simp [GenFn.denoteM] at h
  | k + 1, 0, hk, _, _, _ => by omega
  | k + 1, k' + 1, hk, xs, _, h => by
    simp only [GenFn.denoteM] at h ⊢
    exact GExpr.den_mono hm (fun vs w hw => f.denoteM_mono hm k k' (by omega) hw) _ f.body h

theorem chkM_refl (m : IntMode) : ∀ n w, chkM m n = some w → chkM m n = some w := fun _ _ h => h

theorem chkM_spinel_cruby : ∀ n w, chkM .spinel n = some w → chkM .cruby n = some w := by
  intro n w h
  rw [chkM_some h]; rfl

/-- モデルの値は深さによらず一つ。 -/
theorem GenFn.denote_unique (f : GenFn) {xs : List Int} {k k' : Nat} {v w : Int}
    (h : f.denote k xs = some v) (h' : f.denote k' xs = some w) : v = w := by
  have h1 := f.denoteM_mono (chkM_refl .cruby) k (max k k') (by omega) h
  have h2 := f.denoteM_mono (chkM_refl .cruby) k' (max k k') (by omega) h'
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## 主要定理（GenFn） -/

/-- 統一版。モードで場合分けするだけで、中身は `runProgram_correct`。 -/
theorem gen_codegen_correct : GenCodegenCorrect := by
  intro f xs v m hwf hl ⟨k, hk⟩ hr
  cases m with
  | cruby => exact f.runProgram_correct hwf .cruby xs hl (fun _ _ => rfl) hk
  | spinel =>
    obtain ⟨hxs, k', hsome⟩ : f.InRange xs := hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    have hwc : f.denote k' xs = some w := f.denoteM_mono chkM_spinel_cruby k' k' (Nat.le_refl _) hw
    rw [f.denote_unique hk hwc]
    have hin : ∀ x ∈ xs, chkM .spinel x = some x := fun x hx => by simp [chkM, chk, hxs x hx]
    exact f.runProgram_correct hwf .spinel xs hl hin hw

/-- 統一版の系（CRuby モード）。 -/
theorem gen_codegen_correct_cruby : GenCodegenCorrectCRuby :=
  fun f xs v hwf hl hd => gen_codegen_correct f xs v .cruby hwf hl hd trivial

/-- 統一版の系（Spinel モード）。 -/
theorem gen_codegen_correct_spinel : GenCodegenCorrectSpinel :=
  fun f xs v hwf hl hd hr => gen_codegen_correct f xs v .spinel hwf hl hd hr

end SpinelSem.DSL
