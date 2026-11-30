import SpinelSem.CodegenLemmas
import SpinelSem.Correct

namespace SpinelSem.DSL

open SpinelSem (IntMode Methods St eval evalArgs evalLit evalBinOp intBinOp liftE inInt64 Value)

/-!
# 生成器の正しさの証明（関数・プログラムのレベル）

`CodegenLemmas.lean` の式のレベルの補題を、n についての帰納法で再帰呼び出しまで広げる。
-/

/-! ## モードつきの関数のモデル -/

def RecFn.denoteM (f : RecFn) (m : IntMode) : Nat → List Int → Option Int
  | 0, xs => f.base.denoteM m (f.env 0 xs) 0
  | k + 1, xs => do
    let ρ := f.env (k + 1) xs
    let as ← f.recArgs.mapM (·.denoteM m ρ 0)
    let r ← f.denoteM m k as
    f.step.denoteM m ρ r

theorem mapM_some {α β : Type} (g : α → β) : (l : List α) → l.mapM (fun a => some (g a)) = some (l.map g)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_some g l]

theorem RecFn.denoteM_cruby (f : RecFn) : (n : Nat) → (xs : List Int) →
    f.denoteM .cruby n xs = some (f.denote n xs)
  | 0, xs => by simp [RecFn.denoteM, RecFn.denote, IExpr.denoteM_cruby]
  | k + 1, xs => by
    simp only [RecFn.denoteM, RecFn.denote, IExpr.denoteM_cruby, mapM_some, Option.bind_eq_bind,
      Option.bind_some, RecFn.denoteM_cruby f k]

theorem RecFn.denoteM_spinel (f : RecFn) : (n : Nat) → (xs : List Int) →
    f.denoteM .spinel n xs = f.denoteChecked n xs
  | 0, xs => by simp [RecFn.denoteM, RecFn.denoteChecked, IExpr.denoteM_spinel]
  | k + 1, xs => by
    have hk : (fun as => f.denoteM .spinel k as) = (fun as => f.denoteChecked k as) :=
      funext fun as => RecFn.denoteM_spinel f k as
    simp only [RecFn.denoteM, RecFn.denoteChecked, IExpr.denoteM_spinel]
    simp only [hk]

/-! ## モデルの健全性: 検査つきの値は、検査なしの値と同じ -/

mutual
theorem IExpr.denoteM_sound {m : IntMode} {ρ : Env} {r : Int} :
    (e : IExpr) → {v : Int} → e.denoteM m ρ r = some v → v = e.denote ρ r
  | .lit _, _, h => chkM_some h
  | .var _, _, h => by simp [IExpr.denoteM] at h; simp [IExpr.denote, h]
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, vb, hb, h⟩ := h
    simp [IExpr.denote, ← a.denoteM_sound ha, ← b.denoteM_sound hb, chkM_some h]
  | .ite c t e, _, h => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨bc, hc, h⟩ := h
    simp only [IExpr.denote, ← c.denoteM_sound hc]
    cases bc <;> simp at h ⊢
    · exact e.denoteM_sound h
    · exact t.denoteM_sound h
  | .recur, _, h => by simp [IExpr.denoteM] at h; simp [IExpr.denote, h]

theorem BExpr.denoteM_sound {m : IntMode} {ρ : Env} {r : Int} :
    (c : BExpr) → {v : Bool} → c.denoteM m ρ r = some v → v = c.denote ρ r
  | .lt a b, _, h | .le a b, _, h | .eq a b, _, h => by
    simp only [BExpr.denoteM, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, vb, hb, h⟩ := h
    simp_all [BExpr.denote, ← a.denoteM_sound ha, ← b.denoteM_sound hb]
end

theorem mapM_denoteM_sound {m : IntMode} {ρ : Env} :
    (l : List IExpr) → {as : List Int} → l.mapM (·.denoteM m ρ 0) = some as →
    as = l.map (·.denote ρ 0)
  | [], _, h => by simp at h; simp [h]
  | e :: l, _, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, vs, hvs, h⟩ := h
    simp at h
    simp [← h, e.denoteM_sound hv, mapM_denoteM_sound l hvs]

theorem RecFn.denoteM_sound (f : RecFn) (m : IntMode) : (n : Nat) → {xs : List Int} → {v : Int} →
    f.denoteM m n xs = some v → v = f.denote n xs
  | 0, _, _, h => by simp only [RecFn.denoteM] at h; simp [RecFn.denote, IExpr.denoteM_sound _ h]
  | k + 1, _, _, h => by
    simp only [RecFn.denoteM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨as, has, r, hr, h⟩ := h
    simp [RecFn.denote, IExpr.denoteM_sound _ h, RecFn.denoteM_sound f m k hr,
      mapM_denoteM_sound _ has]

/-! ## 評価器の補題 -/

/-- 2つのリストの要素ごとの関係（core に `List.Forall₂` が無いので定義する）。 -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-- fuel を十分に与えれば、状態を変えずに `v` に評価される。 -/
def EvalsTo (m : IntMode) (ms : Methods) (st : St) (e : Expr) (v : Value) : Prop :=
  ∃ N, ∀ fuel, N ≤ fuel → eval m ms fuel e st = (.ok v, st)

theorem evalArgs_of_forall2 (m : IntMode) (ms : Methods) (st : St) :
    {es : List Expr} → {vs : List Value} → Forall2 (EvalsTo m ms st) es vs →
    ∃ N, ∀ fuel, N ≤ fuel → evalArgs m ms fuel es st = (.ok vs, st)
  | [], [], .nil => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [evalArgs]⟩
  | _ :: _, _ :: _, .cons ⟨Ne, hNe⟩ hrest => by
    obtain ⟨Nr, hNr⟩ := evalArgs_of_forall2 m ms st hrest
    refine ⟨max Ne Nr + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [evalArgs, hNe k (by omega), hNr k (by omega)]

theorem lookup_zip_map (x : String) : (ks : List String) → (ys : List Int) →
    ks.length = ys.length → x ∈ ks →
    SpinelSem.Env.lookup (ks.zip (ys.map Value.int)) x = .int ((List.lookup x (ks.zip ys)).getD 0)
  | k :: ks, y :: ys, hl, hx => by
    by_cases h : x = k
    · subst h; simp [SpinelSem.Env.lookup]
    · have hx' : x ∈ ks := by simpa [h] using hx
      have ih := lookup_zip_map x ks ys (by simpa using hl) hx'
      have hb : (x == k) = false := by simpa using h
      simp only [SpinelSem.Env.lookup, List.map_cons, List.zip_cons_cons, List.lookup, hb] at ih ⊢
      exact ih

/-- 生成した本体を評価するときの環境。 -/
def RecFn.bodyEnv (f : RecFn) (n : Nat) (xs : List Int) : SpinelSem.Env :=
  (f.counter :: f.params).zip (((n : Int) :: xs).map Value.int)

theorem RecFn.bodyEnv_lookup (f : RecFn) (n : Nat) (xs : List Int) (hl : xs.length = f.params.length)
    (x : String) (hx : x ∈ f.counter :: f.params) :
    SpinelSem.Env.lookup (f.bodyEnv n xs) x = .int ((f.env n xs).get x) := by
  have := lookup_zip_map x (f.counter :: f.params) ((n : Int) :: xs) (by simp [hl]) hx
  simpa [RecFn.bodyEnv, RecFn.env, Env.get] using this

theorem chkM_zero (m : IntMode) : chkM m 0 = some 0 := by
  cases m <;> simp [chkM, chk] <;> decide

theorem chkM_one (m : IntMode) : chkM m 1 = some 1 := by
  cases m <;> simp [chkM, chk] <;> decide

theorem inInt64_iff (n : Int) : inInt64 n = true ↔ SpinelSem.int64Min ≤ n ∧ n ≤ SpinelSem.int64Max := by
  simp [inInt64]

theorem int64Min_nonpos : SpinelSem.int64Min ≤ 0 := by decide

theorem chkM_spinel_some {n v : Int} : chkM .spinel n = some v ↔ inInt64 n = true ∧ n = v := by
  simp [chkM, chk]

theorem chkM_pred {m : IntMode} {k : Nat} (h : chkM m ((k + 1 : Nat) : Int) = some ((k + 1 : Nat) : Int)) :
    chkM m (k : Int) = some (k : Int) := by
  cases m
  · rfl
  · rw [chkM_spinel_some, inInt64_iff] at h ⊢
    have := int64Min_nonpos
    omega

theorem mapM_length {α β : Type} {g : α → Option β} : (l : List α) → {bs : List β} →
    l.mapM g = some bs → bs.length = l.length
  | [], _, h => by simp at h; simp [h]
  | a :: l, _, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨b, _, bs, hbs, h⟩ := h
    simp at h
    simp [← h, mapM_length l hbs]

mutual
theorem IExpr.toExpr_of_hasRec_false (r r' : Expr) :
    (e : IExpr) → e.hasRec = false → e.toExpr r = e.toExpr r'
  | .lit _, _ | .var _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [IExpr.hasRec, Bool.or_eq_false_iff] at h
    simp [IExpr.toExpr, a.toExpr_of_hasRec_false r r' h.1, b.toExpr_of_hasRec_false r r' h.2]
  | .ite c t e, h => by
    simp only [IExpr.hasRec, Bool.or_eq_false_iff] at h
    simp [IExpr.toExpr, c.toExpr_of_hasRec_false r r' h.1.1, t.toExpr_of_hasRec_false r r' h.1.2,
      e.toExpr_of_hasRec_false r r' h.2]
  | .recur, h => by simp [IExpr.hasRec] at h

theorem BExpr.toExpr_of_hasRec_false (r r' : Expr) :
    (c : BExpr) → c.hasRec = false → c.toExpr r = c.toExpr r'
  | .lt a b, h | .le a b, h | .eq a b, h => by
    simp only [BExpr.hasRec, Bool.or_eq_false_iff] at h
    simp [BExpr.toExpr, a.toExpr_of_hasRec_false r r' h.1, b.toExpr_of_hasRec_false r r' h.2]
end

/-! ## 再帰呼び出しを含む本体の評価 -/

theorem recArgs_evals (m : IntMode) (ms : Methods) (st : St) (ρ : Env) :
    (l : List IExpr) → {as : List Int} → l.mapM (·.denoteM m ρ 0) = some as →
    (∀ e ∈ l, e.hasRec = false ∧ ∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    Forall2 (EvalsTo m ms st) (l.map (·.toExpr .nil)) (as.map Value.int)
  | [], _, h, _ => by simp at h; subst h; exact .nil
  | e :: l, _, h, hl => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, vs, hvs, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    have he := hl e (by simp)
    exact .cons (IExpr.eval_toExpr m ms st ρ 0 .nil e v he.2 (fun h => by simp [he.1] at h) hv)
      (recArgs_evals m ms st ρ l hvs (fun e' he' => hl e' (by simp [he'])))

theorem env_get_counter (f : RecFn) (n : Nat) (xs : List Int) : (f.env n xs).get f.counter = n := by
  simp [RecFn.env, Env.get]

/-- 生成した本体を、n と引数の値を束縛した環境で評価すると、モデルの値になる（n についての帰納法）。 -/
theorem RecFn.eval_body (f : RecFn) (hwf : f.WF) (m : IntMode) (ms : Methods)
    (hms : SpinelSem.Methods.find? ms f.name = some f.codegen) :
    (n : Nat) → (xs : List Int) → (v : Int) → xs.length = f.params.length →
    chkM m (n : Int) = some (n : Int) → f.denoteM m n xs = some v →
    (st : St) → EvalsTo m ms { st with env := f.bodyEnv n xs } f.codegen.body (.int v)
  | n, xs, v, hl, hn, hv, st => by
    obtain ⟨_, _, _, _, hlen, hbase, hargs, hvars⟩ := hwf
    have hρ : ∀ x ∈ f.counter :: f.params,
        SpinelSem.Env.lookup ({ st with env := f.bodyEnv n xs } : St).env x = .int ((f.env n xs).get x) :=
      fun x hx => f.bodyEnv_lookup n xs hl x hx
    have hc := BExpr.eval_toExpr m ms { st with env := f.bodyEnv n xs } (f.env n xs) 0 .nil
      (.eq (.var f.counter) (.lit 0)) (decide ((n : Int) = 0))
      (fun x hx => hρ x (by simp [BExpr.vars, IExpr.vars] at hx; simp [hx]))
      (fun h => by simp [BExpr.hasRec, IExpr.hasRec] at h)
      (by simp [BExpr.denoteM, IExpr.denoteM, chkM_zero, env_get_counter])
    obtain ⟨Nc, hNc⟩ := hc
    simp only [BExpr.toExpr, IExpr.toExpr] at hNc
    match n, hn, hv, hNc, hρ with
    | 0, hn, hv, hNc, hρ =>
      simp only [RecFn.denoteM] at hv
      obtain ⟨Nb, hNb⟩ := IExpr.eval_toExpr m ms { st with env := f.bodyEnv 0 xs } (f.env 0 xs) 0 .nil
        f.base v (fun x hx => hρ x (hvars x (by simp [hx]))) (fun h => by simp [hbase] at h) hv
      refine ⟨max Nc Nb + 1, fun fuel hf => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      simp only [RecFn.codegen, eval, hNc j (by omega)]
      simpa [Value.truthy] using hNb j (by omega)
    | k + 1, hn, hv, hNc, hρ =>
      simp only [RecFn.denoteM, bind, Option.bind_eq_some_iff] at hv
      obtain ⟨as, has, r, hr, hv⟩ := hv
      let st' : St := { st with env := f.bodyEnv (k + 1) xs }
      -- 再帰呼び出しの引数
      have hhead : EvalsTo m ms st' (.binop .sub (.var f.counter) (.int 1)) (.int (k : Int)) :=
        IExpr.eval_toExpr m ms st' (f.env (k + 1) xs) 0 .nil (.sub (.var f.counter) (.lit 1)) k
          (fun x hx => hρ x (by simp [IExpr.vars] at hx; simp [hx]))
          (fun h => by simp [IExpr.hasRec] at h)
          (by
            have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
            simp [IExpr.denoteM, chkM_one, env_get_counter, chkM_pred hn])
      have htail := recArgs_evals m ms st' (f.env (k + 1) xs) f.recArgs has
        (fun e he => ⟨by simpa using (List.all_eq_true.mp hargs) e he,
          fun x hx => hρ x (hvars x (by simp; exact Or.inr (Or.inr ⟨e, he, hx⟩)))⟩)
      obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m ms st' (.cons hhead htail)
      -- 帰納法の仮定
      have hasl : as.length = f.params.length := by rw [mapM_length _ has, hlen]
      obtain ⟨Nr, hNr⟩ := f.eval_body ⟨‹_›, ‹_›, ‹_›, ‹_›, hlen, hbase, hargs, hvars⟩ m ms hms k as r hasl
        (chkM_pred hn) hr st'
      have hrec : EvalsTo m ms st' f.recCall (.int r) := by
        refine ⟨max Na Nr + 1, fun fuel hf => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
        simp only [RecFn.recCall, eval, hNa j (by omega), hms]
        have hlen' : (f.codegen.params.length = (Value.int (k : Int) :: as.map Value.int).length) := by
          simp [RecFn.codegen, hasl]
        simp only [hlen', ↓reduceIte]
        have hz : ({ st' with env := f.codegen.params.zip (Value.int (k : Int) :: as.map Value.int) } : St) =
            { st' with env := f.bodyEnv k as } := by simp [RecFn.codegen, RecFn.bodyEnv]
        rw [hz, hNr j (by omega)]
      obtain ⟨Ns, hNs⟩ := IExpr.eval_toExpr m ms st' (f.env (k + 1) xs) r f.recCall f.step v
        (fun x hx => hρ x (hvars x (by simp [hx]))) (fun _ => hrec) hv
      have hne : decide ((k : Int) + 1 = 0) = false := by simp; omega
      refine ⟨max Nc Ns + 1, fun fuel hf => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      simp only [RecFn.codegen, eval, hNc j (by omega)]
      simpa [Value.truthy, hne] using hNs j (by omega)

/-! ## プログラム全体 -/

theorem lits_evals (m : IntMode) (ms : Methods) (st : St) :
    (l : List Int) → (∀ x ∈ l, chkM m x = some x) →
    Forall2 (EvalsTo m ms st) (l.map Expr.int) (l.map Value.int)
  | [], _ => .nil
  | x :: l, h => .cons
    ⟨1, fun fuel hf => by
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp [eval, evalLit_of_chkM (h x (by simp)), liftE]⟩
    (lits_evals m ms st l (fun y hy => h y (by simp [hy])))

/-- 生成したプログラム `def f ...; puts f(n, xs)` は、モードつきのモデルの値を出力して正常終了する。 -/
theorem RecFn.runProgram_correct (f : RecFn) (hwf : f.WF) (m : IntMode) (n : Nat) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ ((n : Int) :: xs), chkM m x = some x)
    {v : Int} (hv : f.denoteM m n xs = some v) :
    ∃ N, ∀ fuel, N ≤ fuel → SpinelSem.runProgram m fuel (f.program n xs) = expected v := by
  let st0 : St := { env := [], out := [] }
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, RecFn.codegen]
  obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m [f.codegen] st0 (lits_evals m [f.codegen] st0 _ hin)
  obtain ⟨Nb, hNb⟩ := f.eval_body hwf m [f.codegen] hms n xs v hl (hin n (by simp)) hv st0
  have hcall : EvalsTo m [f.codegen] st0 (.call f.name (((n : Int) :: xs).map Expr.int)) (.int v) := by
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    simp only [eval, hNa j (by omega), hms]
    have hlen' : f.codegen.params.length = (((n : Int) :: xs).map Value.int).length := by
      simp [RecFn.codegen, hl]
    simp only [hlen', ↓reduceIte]
    have hz : ({ st0 with env := f.codegen.params.zip (((n : Int) :: xs).map Value.int) } : St) =
        { st0 with env := f.bodyEnv n xs } := by simp [RecFn.codegen, RecFn.bodyEnv]
    rw [hz, hNb j (by omega)]
  obtain ⟨Np, hNp⟩ := evalArgs_of_forall2 m [f.codegen] st0 (.cons hcall .nil)
  simp only [List.map_cons] at hNp
  refine ⟨Np + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  simp only [SpinelSem.runProgram, RecFn.program, SpinelSem.runTop, eval, List.map_cons]
  rw [hNp j (by omega)]
  simp [expected, SpinelSem.St.stdout, Value.toS, st0]

/-! ## 主要定理: 一般の正しさ -/

theorem codegen_correct : CodegenCorrect := by
  intro m f n xs hwf hl hr
  cases m with
  | cruby => exact f.runProgram_correct hwf .cruby n xs hl (fun _ _ => rfl) (f.denoteM_cruby n xs)
  | spinel =>
    obtain ⟨hn, hxs, hsome⟩ := hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    rw [← f.denoteM_spinel] at hv
    have hin : ∀ x ∈ ((n : Int) :: xs), chkM .spinel x = some x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [chkM, chk, hn]
      · simp [chkM, chk, hxs x hx]
    rw [f.denoteM_sound .spinel n hv] at hv
    exact f.runProgram_correct hwf .spinel n xs hl hin hv

/-! ## 系: 出力先ごとの主張 -/

theorem codegen_correct_cruby : CodegenCorrectCRuby :=
  fun f n xs hwf hl => codegen_correct .cruby f n xs hwf hl trivial

theorem codegen_correct_spinel : CodegenCorrectSpinel :=
  fun f n xs hwf hl hr => codegen_correct .spinel f n xs hwf hl hr

end SpinelSem.DSL
