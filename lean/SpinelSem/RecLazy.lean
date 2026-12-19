import SpinelSem.GenRangeError

namespace SpinelSem.DSL

set_option linter.unusedSectionVars false

open SpinelSem (IntMode Methods MethodDef St eval evalArgs evalLit evalBinOp intBinOp liftE inInt64 Value invokeO invokeDefO)

/-!
# RecFn: 遅延の範囲条件での正しさと、範囲の境界

`CodegenCorrect` / `CodegenExact`（`Correct.lean`）の証明。
`RecFn.denoteL` は Ruby と同じく `recur` を評価する位置でだけ再帰を見るモデル。
-/

/-! ## モデルの補題 -/

mutual
/-- 再帰の値が決まっていれば、遅延版は正格版と同じ。 -/
theorem IExpr.denoteL_some (m : IntMode) (ρ : Env) (r : Int) :
    (e : IExpr) → e.denoteL m ρ (fun _ => some r) = e.denoteM m ρ r
  | .lit _ | .var _ | .recur => rfl
  | .add a b | .sub a b | .mul a b => by
    simp only [IExpr.denoteL, IExpr.denoteM, a.denoteL_some m ρ r, b.denoteL_some m ρ r]
  | .ite c t e => by
    simp only [IExpr.denoteL, IExpr.denoteM, c.denoteL_some m ρ r, t.denoteL_some m ρ r,
      e.denoteL_some m ρ r]

theorem BExpr.denoteL_some (m : IntMode) (ρ : Env) (r : Int) :
    (c : BExpr) → c.denoteL m ρ (fun _ => some r) = c.denoteM m ρ r
  | .lt a b | .le a b | .eq a b => by
    simp only [BExpr.denoteL, BExpr.denoteM, a.denoteL_some m ρ r, b.denoteL_some m ρ r]
end

mutual
/-- `recur` を含まない式では、再帰の値はどうでもよい。 -/
theorem IExpr.denoteL_noRec (m : IntMode) (ρ : Env) (r : Unit → Option Int) (r0 : Int) :
    (e : IExpr) → e.hasRec = false → e.denoteL m ρ r = e.denoteM m ρ r0
  | .lit _, _ | .var _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [IExpr.hasRec, Bool.or_eq_false_iff] at h
    simp only [IExpr.denoteL, IExpr.denoteM, a.denoteL_noRec m ρ r r0 h.1, b.denoteL_noRec m ρ r r0 h.2]
  | .ite c t e, h => by
    simp only [IExpr.hasRec, Bool.or_eq_false_iff] at h
    simp only [IExpr.denoteL, IExpr.denoteM, c.denoteL_noRec m ρ r r0 h.1.1,
      t.denoteL_noRec m ρ r r0 h.1.2, e.denoteL_noRec m ρ r r0 h.2]
  | .recur, h => by simp [IExpr.hasRec] at h

theorem BExpr.denoteL_noRec (m : IntMode) (ρ : Env) (r : Unit → Option Int) (r0 : Int) :
    (c : BExpr) → c.hasRec = false → c.denoteL m ρ r = c.denoteM m ρ r0
  | .lt a b, h | .le a b, h | .eq a b, h => by
    simp only [BExpr.hasRec, Bool.or_eq_false_iff] at h
    simp only [BExpr.denoteL, BExpr.denoteM, a.denoteL_noRec m ρ r r0 h.1, b.denoteL_noRec m ρ r r0 h.2]
end

theorem mapM_congr' {α β : Type} {g h : α → Option β} :
    (l : List α) → (∀ a ∈ l, g a = h a) → l.mapM g = l.mapM h
  | [], _ => rfl
  | a :: l, H => by
    simp only [List.mapM_cons, H a (by simp), mapM_congr' l (fun b hb => H b (by simp [hb]))]

theorem mapM_mono' {α β : Type} {g h : α → Option β} (H : ∀ a b, g a = some b → h a = some b) :
    (l : List α) → {bs : List β} → l.mapM g = some bs → l.mapM h = some bs
  | [], _, hl => hl
  | a :: l, _, hl => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at hl ⊢
    obtain ⟨b, hb, bs, hbs, hl⟩ := hl
    exact ⟨b, H a b hb, bs, mapM_mono' H l hbs, hl⟩

theorem RecFn.recArgs_denoteL (f : RecFn) (hwf : f.WF) (m : IntMode) (ρ : Env) :
    f.recArgs.mapM (·.denoteL m ρ noRec) = f.recArgs.mapM (·.denoteM m ρ 0) :=
  mapM_congr' _ fun e he => e.denoteL_noRec m ρ noRec 0
    (by simpa using (List.all_eq_true.mp hwf.2.2.2.2.2.2.2.1) e he)

/-- 正格版で値があれば、遅延版でも同じ値。 -/
theorem RecFn.denoteL_of_denoteM (f : RecFn) (hwf : f.WF) (m : IntMode) :
    (n : Nat) → {xs : List Int} → {v : Int} → f.denoteM m n xs = some v → f.denoteL m n xs = some v
  | 0, xs, v, h => by
    simp only [RecFn.denoteM] at h
    simp only [RecFn.denoteL, f.base.denoteL_noRec m _ noRec 0 hwf.2.2.2.2.2.2.1, h]
  | k + 1, xs, v, h => by
    simp only [RecFn.denoteM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨as, has, r, hr, h⟩ := h
    simp only [RecFn.denoteL, f.recArgs_denoteL hwf, has, bind, Option.bind_some,
      f.denoteL_of_denoteM hwf m k hr, IExpr.denoteL_some, h]

/-- CRuby モードの遅延版は、素朴なモデル `denote` と同じ。 -/
theorem RecFn.denoteL_cruby (f : RecFn) (hwf : f.WF) (n : Nat) (xs : List Int) :
    f.denoteL .cruby n xs = some (f.denote n xs) :=
  f.denoteL_of_denoteM hwf .cruby n (f.denoteM_cruby n xs)

theorem RecFn.inRangeLazy_of_inRange (f : RecFn) (hwf : f.WF) {n : Nat} {xs : List Int}
    (h : f.InRange n xs) : f.InRangeLazy n xs := by
  obtain ⟨hn, hxs, hsome⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  rw [← f.denoteM_spinel] at hv
  exact ⟨hn, hxs, by simp [f.denoteL_of_denoteM hwf .spinel n hv]⟩

section
variable {m₁ m₂ : IntMode} (hm : ∀ n w, chkM m₁ n = some w → chkM m₂ n = some w) (ρ : Env)
  {r₁ r₂ : Unit → Option Int} (hr : ∀ w, r₁ () = some w → r₂ () = some w)

include hm hr in
mutual
theorem IExpr.denoteL_mono : (e : IExpr) → {v : Int} → e.denoteL m₁ ρ r₁ = some v → e.denoteL m₂ ρ r₂ = some v
  | .lit _, _, h => hm _ _ h
  | .var _, _, h => h
  | .recur, _, h => hr _ h
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨va, ha, vb, hb, h⟩ := h
    exact ⟨va, IExpr.denoteL_mono a ha, vb, IExpr.denoteL_mono b hb, hm _ _ h⟩
  | .ite c t e, _, h => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨bc, hbc, h⟩ := h
    refine ⟨bc, BExpr.denoteL_mono c hbc, ?_⟩
    cases bc
    · simpa using IExpr.denoteL_mono e (by simpa using h)
    · simpa using IExpr.denoteL_mono t (by simpa using h)

theorem BExpr.denoteL_mono : (c : BExpr) → {v : Bool} → c.denoteL m₁ ρ r₁ = some v → c.denoteL m₂ ρ r₂ = some v
  | .lt a b, _, h | .le a b, _, h | .eq a b, _, h => by
    simp only [BExpr.denoteL, bind, pure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨va, ha, vb, hb, h⟩ := h
    exact ⟨va, IExpr.denoteL_mono a ha, vb, IExpr.denoteL_mono b hb, h⟩
end
end

theorem RecFn.denoteL_mono (f : RecFn) {m₁ m₂ : IntMode}
    (hm : ∀ n w, chkM m₁ n = some w → chkM m₂ n = some w) :
    (n : Nat) → {xs : List Int} → {v : Int} → f.denoteL m₁ n xs = some v → f.denoteL m₂ n xs = some v
  | 0, _, _, h => by
    simp only [RecFn.denoteL] at h ⊢
    exact IExpr.denoteL_mono hm _ (fun _ h => h) f.base h
  | k + 1, xs, _, h => by
    simp only [RecFn.denoteL] at h ⊢
    refine IExpr.denoteL_mono hm _ (fun w hw => ?_) f.step h
    simp only [bind, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨as, has, hw⟩ := hw
    exact ⟨as, mapM_mono' (fun e b hb => IExpr.denoteL_mono hm _ (fun _ h => h) e hb) _ has,
      f.denoteL_mono hm k hw⟩

/-! ## 式のレベル: 遅延版のモデルの値に評価される -/

mutual
/-- 生成した式の評価はモデル（遅延版）の値になり、状態を変えない。
`recur` の位置に置いた式 `rE` は、再帰の値 `r` が決まっているときだけその値に評価されればよい。 -/
theorem IExpr.evalL_toExpr (m : IntMode) (ms : Methods) (st : St) (ρ : Env) (r : Unit → Option Int) (rE : Expr)
    (hr : ∀ r0, r () = some r0 → EvalsTo m ms st rE (.int r0)) :
    (e : IExpr) → (v : Int) →
    (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    e.denoteL m ρ r = some v →
    EvalsTo m ms st (e.toExpr rE) (.int v)
  | .lit n, v, _, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [IExpr.toExpr, eval, evalLit_of_chkM hv, liftE]⟩
  | .var x, v, hρ, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.denoteL, Option.some.injEq] at hv
    subst hv
    simp [IExpr.toExpr, eval, hρ x (by simp [IExpr.vars])]⟩
  | .add a b, v, hρ, hv | .sub a b, v, hρ, hv | .mul a b, v, hρ, hv => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.evalL_toExpr m ms st ρ r rE hr va (fun x hx => hρ x (by simp [IExpr.vars, hx])) ha
    obtain ⟨Nb, hNb⟩ := b.evalL_toExpr m ms st ρ r rE hr vb (fun x hx => hρ x (by simp [IExpr.vars, hx])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, checkArgs_of_chkM hv]
  | .ite c t e, v, hρ, hv => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨bc, hc, hv⟩ := hv
    obtain ⟨Nc, hNc⟩ := c.evalL_toExpr m ms st ρ r rE hr bc (fun x hx => hρ x (by simp [IExpr.vars, hx])) hc
    cases bc with
    | true =>
      obtain ⟨Nt, hNt⟩ := t.evalL_toExpr m ms st ρ r rE hr v
        (fun x hx => hρ x (by simp [IExpr.vars, hx])) (by simpa using hv)
      refine ⟨max Nc Nt + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [IExpr.toExpr, eval, hNc k (by omega)]
      simpa [SpinelSem.Value.truthy] using hNt k (by omega)
    | false =>
      obtain ⟨Ne, hNe⟩ := e.evalL_toExpr m ms st ρ r rE hr v
        (fun x hx => hρ x (by simp [IExpr.vars, hx])) (by simpa using hv)
      refine ⟨max Nc Ne + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [IExpr.toExpr, eval, hNc k (by omega)]
      simpa [SpinelSem.Value.truthy] using hNe k (by omega)
  | .recur, v, _, hv => hr v hv

theorem BExpr.evalL_toExpr (m : IntMode) (ms : Methods) (st : St) (ρ : Env) (r : Unit → Option Int) (rE : Expr)
    (hr : ∀ r0, r () = some r0 → EvalsTo m ms st rE (.int r0)) :
    (c : BExpr) → (v : Bool) →
    (∀ x ∈ c.vars, st.env.lookup x = .int (ρ.get x)) →
    c.denoteL m ρ r = some v →
    EvalsTo m ms st (c.toExpr rE) (.bool v)
  | .lt a b, v, hρ, hv | .le a b, v, hρ, hv | .eq a b, v, hρ, hv => by
    simp only [BExpr.denoteL, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.evalL_toExpr m ms st ρ r rE hr va (fun x hx => hρ x (by simp [BExpr.vars, hx])) ha
    obtain ⟨Nb, hNb⟩ := b.evalL_toExpr m ms st ρ r rE hr vb (fun x hx => hρ x (by simp [BExpr.vars, hx])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [BExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp_all [SpinelSem.binopO, liftE, evalBinOp, intBinOp]
end

/-! ## 関数のレベル -/

theorem RecFn.counter_pred_evals (f : RecFn) (m : IntMode) (ms : Methods) (k : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (hn : chkM m ((k + 1 : Nat) : Int) = some ((k + 1 : Nat) : Int))
    (st : St) :
    EvalsTo m ms { st with env := f.bodyEnv (k + 1) xs } (.binop .sub (.var f.counter) (.int 1)) (.int (k : Int)) :=
  IExpr.eval_toExpr m ms _ (f.env (k + 1) xs) 0 .nil (.sub (.var f.counter) (.lit 1)) k
    (fun x hx => f.bodyEnv_lookup (k + 1) xs hl x (by simp [IExpr.vars] at hx; simp [hx]))
    (fun h => by simp [IExpr.hasRec] at h)
    (by
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      simp [IExpr.denoteM, chkM_one, env_get_counter, chkM_pred hn])

/-- 再帰呼び出しの式 `f(n - 1, a1, ..., ak)` の評価: 引数がモデルの値に評価され、本体が `r` に評価されるなら、`r`。 -/
theorem RecFn.recCall_evals (f : RecFn) (hwf : f.WF) (m : IntMode) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) (k : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (hn : chkM m ((k + 1 : Nat) : Int) = some ((k + 1 : Nat) : Int))
    (st : St) {as : List Int} {r : Int}
    (has : f.recArgs.mapM (·.denoteM m (f.env (k + 1) xs) 0) = some as)
    (hbody : EvalsTo m ms { st with env := f.bodyEnv k as } f.codegen.body (.int r)) :
    EvalsTo m ms { st with env := f.bodyEnv (k + 1) xs } f.recCall (.int r) := by
  obtain ⟨_, _, _, _, _, hlen, _, hargs, hvars⟩ := hwf
  have htail := recArgs_evals m ms { st with env := f.bodyEnv (k + 1) xs } (f.env (k + 1) xs) f.recArgs has
    (fun e he => ⟨by simpa using (List.all_eq_true.mp hargs) e he,
      fun x hx => f.bodyEnv_lookup (k + 1) xs hl x
        (hvars x (by simp; exact Or.inr (Or.inr ⟨e, he, hx⟩)))⟩)
  obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m ms { st with env := f.bodyEnv (k + 1) xs } (.cons (f.counter_pred_evals m ms k xs hl hn st) htail)
  have hasl : as.length = f.params.length := by rw [mapM_length _ has, hlen]
  obtain ⟨Nr, hNr⟩ := hbody
  refine ⟨max Na Nr + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  simp only [RecFn.recCall, eval, hNa j (by omega), invokeO, invokeDefO, hms, f.codegen_noProcRet, SpinelSem.withHomeO_false]
  have hlen' : (f.codegen.params.length = (Value.int (k : Int) :: as.map Value.int).length) := by
    simp [RecFn.codegen, hasl]
  simp only [hlen', ↓reduceIte]
  have hz : ({ st with env := f.codegen.params.zip (Value.int (k : Int) :: as.map Value.int) } : St) =
      { st with env := f.bodyEnv k as } := by simp [RecFn.codegen, RecFn.bodyEnv]
  rw [hz, hNr j (by omega)]
  rfl

/-- 生成した本体の条件 `n == 0` の評価。 -/
theorem RecFn.cond_evals (f : RecFn) (m : IntMode) (ms : Methods) (n : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (st : St) :
    EvalsTo m ms { st with env := f.bodyEnv n xs } (.binop .eq (.var f.counter) (.int 0))
      (.bool (decide ((n : Int) = 0))) := by
  have := BExpr.eval_toExpr m ms { st with env := f.bodyEnv n xs } (f.env n xs) 0 .nil
    (.eq (.var f.counter) (.lit 0)) (decide ((n : Int) = 0))
    (fun x hx => f.bodyEnv_lookup n xs hl x (by simp [BExpr.vars, IExpr.vars] at hx; simp [hx]))
    (fun h => by simp [BExpr.hasRec, IExpr.hasRec] at h)
    (by simp [BExpr.denoteM, IExpr.denoteM, chkM_zero, env_get_counter])
  simp only [BExpr.toExpr, IExpr.toExpr] at this
  exact this

/-- 生成した本体を評価すると、遅延版のモデルの値になる（n についての帰納法）。 -/
theorem RecFn.eval_bodyL (f : RecFn) (hwf : f.WF) (m : IntMode) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) :
    (n : Nat) → (xs : List Int) → (v : Int) → xs.length = f.params.length →
    chkM m (n : Int) = some (n : Int) → f.denoteL m n xs = some v →
    (st : St) → EvalsTo m ms { st with env := f.bodyEnv n xs } f.codegen.body (.int v)
  | n, xs, v, hl, hn, hv, st => by
    have hvars := hwf.2.2.2.2.2.2.2.2
    obtain ⟨Nc, hNc⟩ := f.cond_evals m ms n xs hl st
    match n, hn, hv, hNc with
    | 0, hn, hv, hNc =>
      simp only [RecFn.denoteL, f.base.denoteL_noRec m _ noRec 0 hwf.2.2.2.2.2.2.1] at hv
      obtain ⟨Nb, hNb⟩ := IExpr.eval_toExpr m ms { st with env := f.bodyEnv 0 xs } (f.env 0 xs) 0 .nil
        f.base v (fun x hx => f.bodyEnv_lookup 0 xs hl x (hvars x (by simp [hx])))
        (fun h => by simp [hwf.2.2.2.2.2.2.1] at h) hv
      refine ⟨max Nc Nb + 1, fun fuel hf => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      simp only [RecFn.codegen, eval, hNc j (by omega)]
      simpa [Value.truthy] using hNb j (by omega)
    | k + 1, hn, hv, hNc =>
      simp only [RecFn.denoteL] at hv
      have hrec : ∀ r0, (do let as ← f.recArgs.mapM (·.denoteL m (f.env (k + 1) xs) noRec); f.denoteL m k as)
          = some r0 → EvalsTo m ms { st with env := f.bodyEnv (k + 1) xs } f.recCall (.int r0) := by
        intro r0 h
        simp only [f.recArgs_denoteL hwf, bind, Option.bind_eq_some_iff] at h
        obtain ⟨as, has, hr⟩ := h
        have hasl : as.length = f.params.length := by rw [mapM_length _ has, hwf.2.2.2.2.2.1]
        exact f.recCall_evals hwf m ms hms k xs hl hn st has
          (f.eval_bodyL hwf m ms hms k as r0 hasl (chkM_pred hn) hr _)
      obtain ⟨Ns, hNs⟩ := IExpr.evalL_toExpr m ms { st with env := f.bodyEnv (k + 1) xs } (f.env (k + 1) xs) _
        f.recCall hrec f.step v (fun x hx => f.bodyEnv_lookup (k + 1) xs hl x (hvars x (by simp [hx]))) hv
      have hne : decide ((k : Int) + 1 = 0) = false := by simp; omega
      refine ⟨max Nc Ns + 1, fun fuel hf => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      simp only [RecFn.codegen, eval, hNc j (by omega)]
      simpa [Value.truthy, hne] using hNs j (by omega)

/-! ## プログラムのレベル -/

/-- 生成したプログラム `def f ...; puts f(n, xs)` は、遅延版のモデルの値を出力して正常終了する。 -/
theorem RecFn.runProgram_correctL (f : RecFn) (hwf : f.WF) (m : IntMode) (n : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ ((n : Int) :: xs), chkM m x = some x)
    {v : Int} (hv : f.denoteL m n xs = some v) :
    ∃ N, ∀ fuel, N ≤ fuel → SpinelSem.runProgram m fuel (f.program n xs) = expected v := by
  let st0 : St := { env := [], out := [] }
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, RecFn.codegen]
  obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m [f.codegen] st0 (lits_evals m [f.codegen] st0 _ hin)
  obtain ⟨Nb, hNb⟩ := f.eval_bodyL hwf m [f.codegen] hms n xs v hl (hin n (by simp)) hv st0
  have hcall : EvalsTo m [f.codegen] st0 (.call f.name (((n : Int) :: xs).map Expr.int)) (.int v) := by
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    simp only [eval, hNa j (by omega), invokeO, invokeDefO, hms, f.codegen_noProcRet, SpinelSem.withHomeO_false]
    have hlen' : f.codegen.params.length = (((n : Int) :: xs).map Value.int).length := by
      simp [RecFn.codegen, hl]
    simp only [hlen', ↓reduceIte]
    have hz : ({ st0 with env := f.codegen.params.zip (((n : Int) :: xs).map Value.int) } : St) =
        { st0 with env := f.bodyEnv n xs } := by simp [RecFn.codegen, RecFn.bodyEnv]
    rw [hz, hNb j (by omega)]
    rfl
  obtain ⟨Np, hNp⟩ := evalArgs_of_forall2 m [f.codegen] st0 (.cons hcall .nil)
  simp only [List.map_cons] at hNp
  refine ⟨Np + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  rw [SpinelSem.runProgram_of_noWhile (f.program_noWhile n xs) (f.program_noHandler n xs)]
  simp only [RecFn.program, SpinelSem.runTop, f.codegen_topDefOk hwf, ↓reduceIte, eval, List.map_cons]
  rw [hNp j (by omega)]
  simp [expected, SpinelSem.St.stdout, st0]

theorem inputs_chkM_spinel {n : Nat} {xs : List Int} (hn : inInt64 n = true)
    (hxs : ∀ x ∈ xs, inInt64 x = true) : ∀ x ∈ ((n : Int) :: xs), chkM .spinel x = some x := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [chkM, chk, hn]
  · simp [chkM, chk, hxs x hx]

/-! ## 統一版の主要定理（RecFn） -/

theorem codegen_correct : CodegenCorrect := by
  intro f n xs m hwf hl hr
  cases m with
  | cruby => exact f.runProgram_correct hwf .cruby n xs hl (fun _ _ => rfl) (f.denoteM_cruby n xs)
  | spinel =>
    obtain ⟨hn, hxs, hsome⟩ : f.InRangeLazy n xs := hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hvc := f.denoteL_mono chkM_spinel_cruby n hv
    rw [f.denoteL_cruby hwf] at hvc
    obtain rfl := Option.some.inj hvc
    exact f.runProgram_correctL hwf .spinel n xs hl (inputs_chkM_spinel hn hxs) hv

/-! ## 範囲外: Spinel モードの値は int64 に収まる（docs/decisions/2026-12-18-bignum.md） -/

section
variable {ρ : Env} (hρ : ∀ x, inInt64 (ρ.get x) = true) {r : Unit → Option Int}
  (hr : ∀ w, r () = some w → inInt64 w = true)

include hρ hr in
theorem IExpr.denoteL_spinel_range : (e : IExpr) → {v : Int} → e.denoteL .spinel ρ r = some v → inInt64 v = true
  | .lit _, _, h => chkM_spinel_range h
  | .var x, _, h => by
    simp only [IExpr.denoteL, Option.some.injEq] at h
    subst h; exact hρ x
  | .recur, _, h => hr _ h
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    exact chkM_spinel_range h
  | .ite c t e, _, h => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, _, h⟩ := h
    cases b
    · exact IExpr.denoteL_spinel_range e (by simpa using h)
    · exact IExpr.denoteL_spinel_range t (by simpa using h)
end

theorem noRec_range : ∀ w, noRec () = some w → inInt64 w = true := by simp [noRec]

theorem mapM_denoteL_spinel_range {ρ : Env} (hρ : ∀ x, inInt64 (ρ.get x) = true) :
    (l : List IExpr) → {as : List Int} → l.mapM (·.denoteL .spinel ρ noRec) = some as → ∀ x ∈ as, inInt64 x = true
  | [], _, h => by simp at h; subst h; simp
  | e :: l, _, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact IExpr.denoteL_spinel_range hρ noRec_range e hv
    · exact mapM_denoteL_spinel_range hρ l hvs x hx

theorem RecFn.env_range (f : RecFn) {n : Nat} {xs : List Int} (hn : inInt64 (n : Int) = true)
    (hxs : ∀ x ∈ xs, inInt64 x = true) (y : String) : inInt64 ((f.env n xs).get y) = true := by
  simp only [RecFn.env, Env.get, List.lookup]
  split
  · simpa using hn
  · simpa [Env.get] using get_zip_range f.params xs hxs y

/-- int64 に収まる入力で、Spinel モードの遅延版のモデルの値は int64 に収まる。 -/
theorem RecFn.denoteL_spinel_range (f : RecFn) :
    (n : Nat) → (xs : List Int) → inInt64 (n : Int) = true → (∀ x ∈ xs, inInt64 x = true) → {w : Int} →
    f.denoteL .spinel n xs = some w → inInt64 w = true
  | 0, xs, hn, hxs, _, h => by
    simp only [RecFn.denoteL] at h
    exact IExpr.denoteL_spinel_range (f.env_range hn hxs) noRec_range f.base h
  | k + 1, xs, hn, hxs, _, h => by
    simp only [RecFn.denoteL] at h
    refine IExpr.denoteL_spinel_range (f.env_range hn hxs) ?_ f.step h
    intro w hw
    simp only [bind, Option.bind_eq_some_iff] at hw
    obtain ⟨as, has, hw⟩ := hw
    have hk : inInt64 (k : Int) = true := by
      simp only [inInt64, SpinelSem.int64Min, SpinelSem.int64Max, Bool.and_eq_true] at hn ⊢
      have h1 := of_decide_eq_true hn.1
      have h2 := of_decide_eq_true hn.2
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    exact f.denoteL_spinel_range k as hk (mapM_denoteL_spinel_range (f.env_range hn hxs) _ has) hw

/-! ## 範囲外: 式のレベル -/

section
variable (ms : Methods) (st : St) (ρ : Env) (rE : Expr) (rC rS : Unit → Option Int)
  (hagree : ∀ w, rS () = some w → rC () = some w)
  (hS : ∀ w, rS () = some w → EvalsTo .spinel ms st rE (.int w))
  (hR : ∀ w, rC () = some w → rS () = none → RaisesRange ms st rE)
  (hρr : ∀ x, inInt64 (ρ.get x) = true) (hrSr : ∀ w, rS () = some w → inInt64 w = true)

include hagree hS hR hρr hrSr in
mutual
/-- CRuby モードのモデル（遅延版）が値を持つのに Spinel モードが持たないなら、生成した式の評価は
`RangeError` で止まる。 -/
theorem IExpr.raiseL_toExpr :
    (e : IExpr) → (v : Int) →
    (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ n ∈ e.lits, inInt64 n = true) →
    e.denoteL .cruby ρ rC = some v → e.denoteL .spinel ρ rS = none →
    RaisesRange ms st (e.toExpr rE)
  | .lit n, _, _, hl, _, hs => by
    simp [IExpr.denoteL, chkM, chk, hl n (by simp [IExpr.lits])] at hs
  | .var _, _, _, _, _, hs => by simp [IExpr.denoteL] at hs
  | .recur, v, _, _, hc, hs => hR v hc hs
  | .add a b, v, hx, hl, hc, hs | .sub a b, v, hx, hl, hc, hs | .mul a b, v, hx, hl, hc, hs => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨va, ha, vb, hb, hv⟩ := hc
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [IExpr.vars, h])
    have hxb : ∀ x ∈ b.vars, _ := fun x h => hx x (by simp [IExpr.vars, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [IExpr.lits, h])
    have hlb : ∀ n ∈ b.lits, _ := fun n h => hl n (by simp [IExpr.lits, h])
    simp only [IExpr.toExpr]
    cases hsa : a.denoteL .spinel ρ rS with
    | none => exact raises_binop_left (IExpr.raiseL_toExpr a va hxa hla ha hsa)
    | some va' =>
      have := IExpr.denoteL_mono chkM_spinel_cruby ρ hagree a hsa
      rw [ha] at this; obtain rfl := Option.some.inj this
      have Ea := IExpr.evalL_toExpr .spinel ms st ρ rS rE hS a va hxa hsa
      cases hsb : b.denoteL .spinel ρ rS with
      | none => exact raises_binop_right Ea (IExpr.raiseL_toExpr b vb hxb hlb hb hsb)
      | some vb' =>
        have := IExpr.denoteL_mono chkM_spinel_cruby ρ hagree b hsb
        rw [hb] at this; obtain rfl := Option.some.inj this
        have Eb := IExpr.evalL_toExpr .spinel ms st ρ rS rE hS b vb hxb hsb
        have hn := hs
        simp only [IExpr.denoteL, bind, Option.bind, hsa, hsb] at hn
        have hra := IExpr.denoteL_spinel_range hρr hrSr a hsa
        have hrb := IExpr.denoteL_spinel_range hρr hrSr b hsb
        exact raises_binop_op Ea Eb (by simp [evalBinOp, intBinOp, IntMode.checkArgs, hra, hrb, chkM_spinel_none hn])
  | .ite c t e, v, hx, hl, hc, hs => by
    simp only [IExpr.denoteL, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨bc, hcc, hv⟩ := hc
    have hxc : ∀ x ∈ c.vars, _ := fun x h => hx x (by simp [IExpr.vars, h])
    have hlc : ∀ n ∈ c.lits, _ := fun n h => hl n (by simp [IExpr.lits, h])
    simp only [IExpr.toExpr]
    cases hsc : c.denoteL .spinel ρ rS with
    | none => exact raises_ite_cond (BExpr.raiseL_toExpr c bc hxc hlc hcc hsc)
    | some bc' =>
      have := BExpr.denoteL_mono chkM_spinel_cruby ρ hagree c hsc
      rw [hcc] at this; obtain rfl := Option.some.inj this
      have Ec := BExpr.evalL_toExpr .spinel ms st ρ rS rE hS c bc hxc hsc
      have hn := hs
      simp only [IExpr.denoteL, bind, Option.bind, hsc] at hn
      cases bc with
      | true =>
        simp only [↓reduceIte] at hn hv
        exact raises_ite_branch Ec (IExpr.raiseL_toExpr t v
          (fun x h => hx x (by simp [IExpr.vars, h])) (fun n h => hl n (by simp [IExpr.lits, h])) hv hn)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hn hv
        exact raises_ite_branch Ec (IExpr.raiseL_toExpr e v
          (fun x h => hx x (by simp [IExpr.vars, h])) (fun n h => hl n (by simp [IExpr.lits, h])) hv hn)

theorem BExpr.raiseL_toExpr :
    (c : BExpr) → (v : Bool) →
    (∀ x ∈ c.vars, st.env.lookup x = .int (ρ.get x)) →
    (∀ n ∈ c.lits, inInt64 n = true) →
    c.denoteL .cruby ρ rC = some v → c.denoteL .spinel ρ rS = none →
    RaisesRange ms st (c.toExpr rE)
  | .lt a b, v, hx, hl, hc, hs | .le a b, v, hx, hl, hc, hs | .eq a b, v, hx, hl, hc, hs => by
    simp only [BExpr.denoteL, bind, pure, Option.bind_eq_some_iff] at hc
    obtain ⟨va, ha, vb, hb, hv⟩ := hc
    have hxa : ∀ x ∈ a.vars, _ := fun x h => hx x (by simp [BExpr.vars, h])
    have hxb : ∀ x ∈ b.vars, _ := fun x h => hx x (by simp [BExpr.vars, h])
    have hla : ∀ n ∈ a.lits, _ := fun n h => hl n (by simp [BExpr.lits, h])
    have hlb : ∀ n ∈ b.lits, _ := fun n h => hl n (by simp [BExpr.lits, h])
    simp only [BExpr.toExpr]
    cases hsa : a.denoteL .spinel ρ rS with
    | none => exact raises_binop_left (IExpr.raiseL_toExpr a va hxa hla ha hsa)
    | some va' =>
      have Ea := IExpr.evalL_toExpr .spinel ms st ρ rS rE hS a va' hxa hsa
      cases hsb : b.denoteL .spinel ρ rS with
      | none => exact raises_binop_right Ea (IExpr.raiseL_toExpr b vb hxb hlb hb hsb)
      | some vb' => simp [BExpr.denoteL, hsa, hsb] at hs
end
end

/-! ## 範囲外: 関数とプログラムのレベル -/

/-- 再帰呼び出しに渡す引数の列（`recur` を含まない）のどれかが Spinel モードで止まるなら、引数の評価は
`RangeError` で止まる。 -/
theorem recArgs_raise (ms : Methods) (st : St) (ρ : Env) (hρ : ∀ x, inInt64 (ρ.get x) = true) :
    (l : List IExpr) → {cs : List Int} →
    (∀ e ∈ l, e.hasRec = false ∧ (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) ∧
      ∀ n ∈ e.lits, inInt64 n = true) →
    l.mapM (·.denoteL .cruby ρ noRec) = some cs → l.mapM (·.denoteL .spinel ρ noRec) = none →
    ArgsRaiseRange ms st (l.map (·.toExpr .nil))
  | [], _, _, _, hs => by simp at hs
  | e :: l, _, H, hc, hs => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at hc
    obtain ⟨c, hce, cs, hcs, _⟩ := hc
    have he := H e (by simp)
    have hnone : ∀ w, noRec () = some w → noRec () = some w := fun _ h => h
    have hS : ∀ w, noRec () = some w → EvalsTo .spinel ms st .nil (.int w) := by simp [noRec]
    have hR : ∀ w, noRec () = some w → noRec () = none → RaisesRange ms st .nil := by simp [noRec]
    simp only [List.map_cons]
    cases hse : e.denoteL .spinel ρ noRec with
    | none => exact raises_args_head (IExpr.raiseL_toExpr ms st ρ .nil noRec noRec hnone hS hR hρ noRec_range e c he.2.1 he.2.2 hce hse)
    | some w =>
      have Ee := IExpr.evalL_toExpr .spinel ms st ρ noRec .nil hS e w he.2.1 hse
      have hsl : l.mapM (·.denoteL .spinel ρ noRec) = none := by
        cases h : l.mapM (·.denoteL .spinel ρ noRec) with
        | none => rfl
        | some _ => simp [List.mapM_cons, hse, h] at hs
      exact raises_args_tail Ee (recArgs_raise ms st ρ hρ l (fun e' he' => H e' (by simp [he'])) hcs hsl)

/-- Spinel モードの遅延版のモデルが値を持たないなら、生成した本体の評価は `RangeError` で止まる
（CRuby モードのモデルは常に値を持つ）。n についての帰納法。 -/
theorem RecFn.raise_body (f : RecFn) (hwf : f.WF) (hlits : f.LitsInRange) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) :
    (n : Nat) → (xs : List Int) → xs.length = f.params.length → (∀ x ∈ xs, inInt64 x = true) →
    chkM .spinel (n : Int) = some (n : Int) → f.denoteL .spinel n xs = none →
    ∀ st : St, RaisesRange ms { st with env := f.bodyEnv n xs } f.codegen.body
  | n, xs, hl, hxs, hn, hs, st => by
    have hρ := f.env_range (chkM_spinel_range hn) hxs
    have hvars := hwf.2.2.2.2.2.2.2.2
    have hc := f.denoteL_cruby hwf n xs
    have hnone : ∀ w, noRec () = some w → noRec () = some w := fun _ h => h
    have hS : ∀ rE w, noRec () = some w → EvalsTo .spinel ms st rE (.int w) := by simp [noRec]
    have hcond := f.cond_evals .spinel ms n xs hl st
    match n, hn, hs, hc, hcond with
    | 0, hn, hs, hc, hcond =>
      simp only [RecFn.denoteL] at hs hc
      have hR : ∀ w, noRec () = some w → noRec () = none →
          RaisesRange ms { st with env := f.bodyEnv 0 xs } .nil := by simp [noRec]
      have hb := IExpr.raiseL_toExpr ms { st with env := f.bodyEnv 0 xs } (f.env 0 xs) .nil noRec noRec hnone
        (by simp [noRec]) hR hρ noRec_range f.base _ (fun x hx => f.bodyEnv_lookup 0 xs hl x (hvars x (by simp [hx])))
        (fun n h => hlits n (by simp [h])) hc hs
      simp only [RecFn.codegen]
      exact raises_ite_branch hcond (by simpa using hb)
    | k + 1, hn, hs, hc, hcond =>
      simp only [RecFn.denoteL] at hs hc
      let ρ := f.env (k + 1) xs
      let st' : St := { st with env := f.bodyEnv (k + 1) xs }
      have hagree : ∀ w, (do let as ← f.recArgs.mapM (·.denoteL .spinel ρ noRec); f.denoteL .spinel k as) = some w →
          (do let as ← f.recArgs.mapM (·.denoteL .cruby ρ noRec); f.denoteL .cruby k as) = some w := by
        intro w h
        simp only [bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨as, has, h⟩ := h
        exact ⟨as, mapM_mono' (fun e b hb => IExpr.denoteL_mono chkM_spinel_cruby ρ (fun _ h => h) e hb) _ has,
          f.denoteL_mono chkM_spinel_cruby k h⟩
      have hSr : ∀ w, (do let as ← f.recArgs.mapM (·.denoteL .spinel ρ noRec); f.denoteL .spinel k as) = some w →
          EvalsTo .spinel ms st' f.recCall (.int w) := by
        intro r0 h
        simp only [f.recArgs_denoteL hwf, bind, Option.bind_eq_some_iff] at h
        obtain ⟨as, has, hr⟩ := h
        have hasl : as.length = f.params.length := by rw [mapM_length _ has, hwf.2.2.2.2.2.1]
        exact f.recCall_evals hwf .spinel ms hms k xs hl hn st has
          (f.eval_bodyL hwf .spinel ms hms k as r0 hasl (chkM_pred hn) hr _)
      have hRr : ∀ w, (do let as ← f.recArgs.mapM (·.denoteL .cruby ρ noRec); f.denoteL .cruby k as) = some w →
          (do let as ← f.recArgs.mapM (·.denoteL .spinel ρ noRec); f.denoteL .spinel k as) = none →
          RaisesRange ms st' f.recCall := by
        intro w hcw hsw
        simp only [bind, Option.bind_eq_some_iff] at hcw
        obtain ⟨cs, hcs, _⟩ := hcw
        have hpred := f.counter_pred_evals .spinel ms k xs hl hn st
        have H : ∀ e ∈ f.recArgs, e.hasRec = false ∧ (∀ x ∈ e.vars, st'.env.lookup x = .int (ρ.get x)) ∧
            ∀ n ∈ e.lits, inInt64 n = true := fun e he =>
          ⟨by simpa using (List.all_eq_true.mp hwf.2.2.2.2.2.2.2.1) e he,
            fun x hx => f.bodyEnv_lookup (k + 1) xs hl x (hvars x (by simp; exact Or.inr (Or.inr ⟨e, he, hx⟩))),
            fun n hn' => hlits n (by simp; exact Or.inr (Or.inr ⟨e, he, hn'⟩))⟩
        cases hsa : f.recArgs.mapM (·.denoteL .spinel ρ noRec) with
        | none =>
          exact raises_call_args (raises_args_tail hpred (recArgs_raise ms st' ρ hρ f.recArgs H hcs hsa))
        | some as =>
          simp only [hsa, bind, Option.bind_some] at hsw
          have has : f.recArgs.mapM (·.denoteM .spinel ρ 0) = some as := by rw [← f.recArgs_denoteL hwf]; exact hsa
          have hasl : as.length = f.params.length := by rw [mapM_length _ has, hwf.2.2.2.2.2.1]
          have htail := recArgs_evals .spinel ms st' ρ f.recArgs has (fun e he => ⟨(H e he).1, (H e he).2.1⟩)
          have hargs := evalArgs_of_forall2 .spinel ms st' (.cons hpred htail)
          have hbody := f.raise_body hwf hlits ms hms k as hasl (mapM_denoteL_spinel_range hρ _ hsa) (chkM_pred hn) hsw st'
          have hz : ({ st' with env := f.codegen.params.zip (Value.int (k : Int) :: as.map Value.int) } : St) =
              { st' with env := f.bodyEnv k as } := by simp [RecFn.codegen, RecFn.bodyEnv]
          exact raises_call_body hms f.codegen_noProcRet f.codegen_rest hargs (by simp [RecFn.codegen, hasl]) (by rw [hz]; exact hbody)
      have hrSr : ∀ w, (do let as ← f.recArgs.mapM (·.denoteL .spinel ρ noRec); f.denoteL .spinel k as) = some w →
          inInt64 w = true := by
        intro w h
        simp only [bind, Option.bind_eq_some_iff] at h
        obtain ⟨as, has, h⟩ := h
        exact f.denoteL_spinel_range k as (chkM_spinel_range (chkM_pred hn)) (mapM_denoteL_spinel_range hρ _ has) h
      have hb := IExpr.raiseL_toExpr ms st' ρ f.recCall _ _ hagree hSr hRr hρ hrSr f.step _
        (fun x hx => f.bodyEnv_lookup (k + 1) xs hl x (hvars x (by simp [hx])))
        (fun n h => hlits n (by simp [h])) hc hs
      have hne : ¬ ((k : Int) + 1 = 0) := by omega
      simp only [RecFn.codegen]
      exact raises_ite_branch hcond (by simpa [hne, st'] using hb)

theorem RecFn.runProgram_raisesL (f : RecFn) (hwf : f.WF) (hlits : f.LitsInRange) (n : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ ((n : Int) :: xs), chkM .spinel x = some x)
    (hs : f.denoteL .spinel n xs = none) :
    ∃ N, ∀ fuel, N ≤ fuel → IsRangeError (SpinelSem.runProgram .spinel fuel (f.program n xs)) := by
  let st0 : St := { env := [], out := [] }
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, RecFn.codegen]
  have hargs := evalArgs_of_forall2 .spinel [f.codegen] st0 (lits_evals .spinel [f.codegen] st0 _ hin)
  have hxs : ∀ x ∈ xs, inInt64 x = true := fun x hx => chkM_spinel_range (hin x (by simp [hx]))
  have hbody := f.raise_body hwf hlits [f.codegen] hms n xs hl hxs (hin n (by simp)) hs st0
  have hz : ({ st0 with env := f.codegen.params.zip (((n : Int) :: xs).map Value.int) } : St) =
      { st0 with env := f.bodyEnv n xs } := by simp [RecFn.codegen, RecFn.bodyEnv]
  have hcall : RaisesRange [f.codegen] st0 (.call f.name (((n : Int) :: xs).map Expr.int)) :=
    raises_call_body hms f.codegen_noProcRet f.codegen_rest hargs (by simp [RecFn.codegen, hl]) (by rw [hz]; exact hbody)
  obtain ⟨N, hN⟩ := raises_puts_args (raises_args_head (as := []) hcall)
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨msg, st', h, hout⟩ := hN fuel hf
  rw [SpinelSem.runProgram_of_noWhile (f.program_noWhile n xs) (f.program_noHandler n xs)]
  simp only [SpinelSem.spinelPromotion_of_noBig (f.program_noWhile n xs)
    (f.program_noBig hlits n xs (chkM_spinel_range (hin n (by simp))) hxs)]
  simp only [RecFn.program, SpinelSem.runTop, f.codegen_topDefOk hwf, ↓reduceIte]
  rw [h]
  exact ⟨by simp [SpinelSem.St.stdout, hout, st0], msg, rfl⟩

/-! ## 統一版の境界の定理（RecFn） -/

theorem codegen_exact : CodegenExact := by
  intro f n xs m hwf hl hlits hn hxs
  by_cases hr : f.InRangeIn m n xs
  · obtain ⟨N, hN⟩ := codegen_correct f n xs m hwf hl hr
    exact ⟨N, fun fuel hf => ⟨fun _ => hN fuel hf, fun h => absurd hr h⟩⟩
  · cases m with
    | cruby => exact absurd trivial hr
    | spinel =>
      have hs : f.denoteL .spinel n xs = none := by
        cases h : f.denoteL .spinel n xs with
        | none => rfl
        | some w => exact absurd (show f.InRangeLazy n xs from ⟨hn, hxs, by simp [h]⟩) hr
      obtain ⟨N, hN⟩ := f.runProgram_raisesL hwf hlits n xs hl (inputs_chkM_spinel hn hxs) hs
      exact ⟨N, fun fuel hf => ⟨fun h => absurd h hr, fun _ => hN fuel hf⟩⟩

/-! ## 系: 出力先ごとの主張（RecFn、2026-11-29 に凍結したもの） -/

/-- 統一版の系（CRuby モード）。 -/
theorem codegen_correct_cruby : CodegenCorrectCRuby :=
  fun f n xs hwf hl => codegen_correct f n xs .cruby hwf hl trivial

/-- 統一版の系（Spinel モード）。`InRange`（正格版）は `InRangeLazy` を含む。 -/
theorem codegen_correct_spinel : CodegenCorrectSpinel :=
  fun f n xs hwf hl hr => codegen_correct f n xs .spinel hwf hl (f.inRangeLazy_of_inRange hwf hr)

/-! ## 例: 正格版の `InRange` では足りず、遅延版で初めて言える場合 -/

namespace Examples

/-- `n ≤ 100` なら再帰せずに 1 を返す。再帰の引数 `x * x` は、Ruby では再帰するときだけ計算される。 -/
def lazyRec : RecFn where
  name := "lazy_rec"
  counter := "n"
  params := ["x"]
  base := .lit 0
  step := .ite (.le (.var "n") (.lit 100)) (.lit 1) .recur
  recArgs := [.mul (.var "x") (.var "x")]

theorem lazyRec_wf : lazyRec.WF := by decide +kernel

/-- `x = 2^40` では、正格版は使われない再帰の引数 `x * x = 2^80` で int64 を超えて `InRange` が偽になるが、
遅延版の `InRangeLazy` は成り立つ。 -/
theorem lazyRec_strict : ¬ lazyRec.InRange 1 [2 ^ 40] ∧ lazyRec.InRangeLazy 1 [2 ^ 40] := by
  unfold RecFn.InRange RecFn.InRangeLazy
  decide +kernel

/-- そのため、生成した `lazy_rec(1, 2**40)` が Spinel モードで 1 を出力することは、統一版の定理で初めて言える。 -/
theorem lazyRec_codegen_spinel :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .spinel fuel (lazyRec.program 1 [2 ^ 40]) = expected 1 :=
  codegen_correct lazyRec 1 [2 ^ 40] .spinel lazyRec_wf rfl lazyRec_strict.2

end Examples

end SpinelSem.DSL
