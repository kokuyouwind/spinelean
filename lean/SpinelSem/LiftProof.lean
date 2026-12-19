import SpinelSem.GenProof

namespace SpinelSem.DSL

open SpinelSem (IntMode Methods MethodDef St eval evalArgs Value invokeO invokeDefO)

/-!
# 持ち上げの正しさ

1. `liftExpr_sound` / `liftMethod_sound`: 持ち上げた結果を生成し直すと、元の AST とちょうど一致する
2. `liftProgram_sound`: プログラム全体なら `f.programMany calls` と一致する
3. `GenFn.programMany_correct`: `def f ...` に続く `puts f(...)` の列は、モデルの値を順に出力する
4. `lift_method_correct : LiftMethodCorrect` / `lift_program_correct : LiftProgramCorrect`（`Correct.lean` の主張）
-/

/-! ## 生成し直すと元に戻る -/

mutual
theorem liftExpr_sound (fn : String) : (e : Expr) → {g : GExpr} → liftExpr fn e = some g → g.toExpr fn = e
  | .int n, g, h => by simp [liftExpr] at h; subst h; rfl
  | .var x, g, h => by simp [liftExpr] at h; subst h; rfl
  | .binop .add a b, g, h | .binop .sub a b, g, h | .binop .mul a b, g, h
  | .binop .div a b, g, h | .binop .mod a b, g, h => by
    simp only [liftExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ga, ha, gb, hb, rfl⟩ := h
    simp [GExpr.toExpr, liftExpr_sound fn a ha, liftExpr_sound fn b hb]
  | .ite c t e, g, h => by
    simp only [liftExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨gc, hc, gt, ht, ge, he, rfl⟩ := h
    simp [GExpr.toExpr, liftCond_sound fn c hc, liftExpr_sound fn t ht, liftExpr_sound fn e he]
  | .call f as, g, h => by
    by_cases hf : f = fn
    · subst hf
      simp only [liftExpr, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨gs, hs, rfl⟩ := h
      simp [GExpr.toExpr, liftArgs_sound f as hs]
    · simp [liftExpr, hf] at h
  | .binop .lt _ _, _, h | .binop .le _ _, _, h | .binop .gt _ _, _, h | .binop .ge _ _, _, h
  | .binop .eq _ _, _, h | .binop .ne _ _, _, h => by simp [liftExpr] at h
  | .bool _, _, h | .nil, _, h | .assign _ _, _, h | .neg _, _, h | .seq _ _, _, h
  | .puts _, _, h => by simp [liftExpr] at h

theorem liftCond_sound (fn : String) : (e : Expr) → {g : GCond} → liftCond fn e = some g → g.toExpr fn = e
  | .binop .lt a b, g, h | .binop .le a b, g, h | .binop .eq a b, g, h => by
    simp only [liftCond, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ga, ha, gb, hb, rfl⟩ := h
    simp [GCond.toExpr, liftExpr_sound fn a ha, liftExpr_sound fn b hb]
  | .binop .add _ _, _, h | .binop .sub _ _, _, h | .binop .mul _ _, _, h | .binop .div _ _, _, h
  | .binop .mod _ _, _, h | .binop .gt _ _, _, h | .binop .ge _ _, _, h | .binop .ne _ _, _, h => by
    simp [liftCond] at h
  | .int _, _, h | .var _, _, h | .ite _ _ _, _, h | .call _ _, _, h
  | .bool _, _, h | .nil, _, h | .assign _ _, _, h | .neg _, _, h | .seq _ _, _, h
  | .puts _, _, h => by simp [liftCond] at h

theorem liftArgs_sound (fn : String) : (es : List Expr) → {g : GArgs} → liftArgs fn es = some g →
    g.toExprs fn = es
  | [], g, h => by simp [liftArgs] at h; subst h; rfl
  | a :: as, g, h => by
    simp only [liftArgs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ga, ha, gs, hs, rfl⟩ := h
    simp [GArgs.toExprs, liftExpr_sound fn a ha, liftArgs_sound fn as hs]
end

/-- **持ち上げの正しさ**: 持ち上げた関数は整形式で、生成し直すと元のメソッド定義とちょうど一致する。 -/
theorem liftMethod_sound {d : MethodDef} {f : GenFn} (h : liftMethod d = some f) :
    f.WF ∧ f.codegen = d := by
  unfold liftMethod at h
  split at h
  · simp at h
  rename_i hbp
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨body, hb, h⟩ := h
  split at h
  · rename_i hwf
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hwf, ?_⟩
    cases d
    simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      not_or, Classical.not_not] at hbp
    obtain ⟨⟨⟨hbp, hdf⟩, har⟩, hrs⟩ := hbp
    simp [GenFn.codegen, liftExpr_sound _ _ hb, hbp, hdf, har, hrs]
  · simp at h

theorem liftInts_sound : (es : List Expr) → {xs : List Int} → liftInts es = some xs → xs.map Expr.int = es
  | [], xs, h => by simp [liftInts] at h; subst h; rfl
  | .int n :: es, xs, h => by
    simp only [liftInts, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ys, hy, rfl⟩ := h
    simp [liftInts_sound es hy]
  | .bool _ :: _, _, h | .nil :: _, _, h | .var _ :: _, _, h | .assign _ _ :: _, _, h
  | .neg _ :: _, _, h | .binop _ _ _ :: _, _, h | .ite _ _ _ :: _, _, h | .seq _ _ :: _, _, h
  | .call _ _ :: _, _, h | .puts _ :: _, _, h => by simp [liftInts] at h

theorem liftCall_sound (f : GenFn) {s : TopStmt} {xs : List Int} (h : liftCall f s = some xs) :
    xs.length = f.params.length ∧ s = .expr (.puts [.call f.name (xs.map Expr.int)]) := by
  unfold liftCall at h
  split at h
  · rename_i g args
    by_cases hg : g = f.name
    · subst hg
      simp only [↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨ys, hy, h⟩ := h
      split at h
      · rename_i hl
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨hl, by rw [liftInts_sound args hy]⟩
      · simp at h
    · simp [hg] at h
  · simp at h

theorem liftCalls_sound (f : GenFn) : (ss : List TopStmt) → {calls : List (List Int)} →
    liftCalls f ss = some calls →
    (∀ xs ∈ calls, xs.length = f.params.length) ∧
    ss = calls.map fun xs => .expr (.puts [.call f.name (xs.map Expr.int)])
  | [], calls, h => by simp [liftCalls] at h; subst h; simp
  | s :: ss, calls, h => by
    simp only [liftCalls, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨xs, hx, cs, hcs, rfl⟩ := h
    obtain ⟨hl, rfl⟩ := liftCall_sound f hx
    obtain ⟨hls, rfl⟩ := liftCalls_sound f ss hcs
    refine ⟨?_, rfl⟩
    intro ys hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hl
    · exact hls ys hy

/-- **プログラム全体の持ち上げの正しさ**: 持ち上げた関数は整形式で、呼び出しの引数の数は params と同じで、
プログラムは `f.programMany calls` とちょうど一致する。 -/
theorem liftProgram_sound {p : Program} {f : GenFn} {calls : List (List Int)}
    (h : liftProgram p = some (f, calls)) :
    f.WF ∧ (∀ xs ∈ calls, xs.length = f.params.length) ∧ p = f.programMany calls := by
  match p, h with
  | .defn d :: rest, h =>
    simp only [liftProgram, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f', hf, cs, hcs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hwf, hcg⟩ := liftMethod_sound hf
    obtain ⟨hl, hrest⟩ := liftCalls_sound f' rest hcs
    exact ⟨hwf, hl, by rw [GenFn.programMany, hcg, hrest]⟩

/-! ## 呼び出しの列の評価 -/

/-- 状態によらず、生成した関数の呼び出し `f(xs)` は `v` に評価される（`GenFn.runProgram_correct` の中身を一般化）。 -/
theorem GenFn.call_evals (f : GenFn) (hwf : f.WF) (m : IntMode) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ xs, chkM m x = some x)
    {k : Nat} {v : Int} (hv : f.denoteM m k xs = some v) (st : St) :
    EvalsTo m [f.codegen] st (.call f.name (xs.map Expr.int)) (.int v) := by
  have hms : SpinelSem.Methods.find? [f.codegen] f.name = some f.codegen := by
    simp [SpinelSem.Methods.find?, GenFn.codegen]
  obtain ⟨Na, hNa⟩ := evalArgs_of_forall2 m [f.codegen] st (lits_evals m [f.codegen] st _ hin)
  obtain ⟨Nb, hNb⟩ := f.eval_body hwf m [f.codegen] hms k xs v hl hv st
  refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  simp only [eval, hNa j (by omega), invokeO, invokeDefO, hms, f.codegen_rest, GenFn.codegen_noProcRet, SpinelSem.withHomeO_false]
  have hlen' : f.codegen.params.length = (xs.map Value.int).length := by
    simp [GenFn.codegen, hl]
  simp only [hlen', ↓reduceIte]
  have hz : f.codegen.params = f.params := rfl
  rw [hz, hNb j (by omega)]
  rfl

/-- `puts f(xs)` は `v` を1行出力する。 -/
theorem GenFn.puts_call_evals (f : GenFn) (hwf : f.WF) (m : IntMode) (xs : List Int)
    (hl : xs.length = f.params.length) (hin : ∀ x ∈ xs, chkM m x = some x)
    {k : Nat} {v : Int} (hv : f.denoteM m k xs = some v) (st : St) :
    ∃ N, ∀ fuel, N ≤ fuel →
      eval m [f.codegen] fuel (.puts [.call f.name (xs.map Expr.int)]) st =
        (.ok .nil, { st with out := (toString v ++ "\n") :: st.out }) := by
  obtain ⟨Np, hNp⟩ := evalArgs_of_forall2 m [f.codegen] st
    (.cons (f.call_evals hwf m xs hl hin hv st) .nil)
  refine ⟨Np + 1, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  simp only [eval]
  rw [hNp j (by omega)]
  simp

/-- 1回の呼び出しが評価できる条件（引数の数・引数がモードの範囲内・モデルの値）。 -/
def GenFn.CallOK (f : GenFn) (m : IntMode) (xs : List Int) (v : Int) : Prop :=
  xs.length = f.params.length ∧ (∀ x ∈ xs, chkM m x = some x) ∧ ∃ k, f.denoteM m k xs = some v

theorem GenFn.runTop_calls (f : GenFn) (hwf : f.WF) (m : IntMode) :
    {calls : List (List Int)} → {vs : List Int} → Forall2 (f.CallOK m) calls vs →
    ∀ st : St, ∃ N, ∀ fuel, N ≤ fuel →
      SpinelSem.runTop m fuel [f.codegen]
          (calls.map fun xs => .expr (.puts [.call f.name (xs.map Expr.int)])) st =
        (.ok (), { st with out := (vs.map (toString · ++ "\n")).reverse ++ st.out })
  | [], [], .nil, st => ⟨0, fun fuel _ => by simp [SpinelSem.runTop]⟩
  | xs :: calls, v :: vs, .cons ⟨hl, hin, k, hv⟩ hrest, st => by
    obtain ⟨N1, hN1⟩ := f.puts_call_evals hwf m xs hl hin hv st
    obtain ⟨N2, hN2⟩ := f.runTop_calls hwf m hrest { st with out := (toString v ++ "\n") :: st.out }
    refine ⟨max N1 N2, fun fuel hf => ?_⟩
    simp only [List.map_cons, SpinelSem.runTop]
    rw [hN1 fuel (by omega)]
    simp only
    rw [hN2 fuel (by omega)]
    simp

/-- モデルの値と範囲の条件から、1回の呼び出しの評価の条件を出す（`gen_codegen_correct` と同じ場合分け）。 -/
theorem GenFn.callOK_of_denotes (f : GenFn) (m : IntMode) {xs : List Int} {v : Int}
    (hl : xs.length = f.params.length) (hd : f.Denotes xs v) (hr : f.InRangeIn m xs) :
    f.CallOK m xs v := by
  obtain ⟨k, hk⟩ := hd
  cases m with
  | cruby => exact ⟨hl, fun _ _ => rfl, k, hk⟩
  | spinel =>
    obtain ⟨hxs, k', hsome⟩ : f.InRange xs := hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    have hwc : f.denote k' xs = some w := f.denoteM_mono chkM_spinel_cruby k' k' (Nat.le_refl _) hw
    rw [f.denote_unique hk hwc]
    exact ⟨hl, fun x hx => by simp [chkM, chk, hxs x hx], k', hw⟩

/-- `def f ...` に続く `puts f(xs1); puts f(xs2); ...` は、モデルの値を順に1行ずつ出力して正常終了する。 -/
theorem GenFn.programMany_correct (f : GenFn) (hwf : f.WF) (m : IntMode)
    {calls : List (List Int)} {vs : List Int}
    (h : Forall2 (fun xs v => xs.length = f.params.length ∧ f.Denotes xs v ∧ f.InRangeIn m xs) calls vs) :
    ∃ N, ∀ fuel, N ≤ fuel → SpinelSem.runProgram m fuel (f.programMany calls) = expectedMany vs := by
  have hok : Forall2 (f.CallOK m) calls vs := by
    clear hwf
    induction h with
    | nil => exact .nil
    | cons hx _ ih => exact .cons (f.callOK_of_denotes m hx.1 hx.2.1 hx.2.2) ih
  obtain ⟨N, hN⟩ := f.runTop_calls hwf m hok { env := [], out := [] }
  refine ⟨N, fun fuel hf => ?_⟩
  rw [SpinelSem.runProgram_of_noWhile (f.programMany_noWhile calls) (f.programMany_noHandler calls)]
  simp only [GenFn.programMany, SpinelSem.runTop, f.codegen_topDefOk hwf, ↓reduceIte]
  rw [hN fuel hf]
  simp [expectedMany, SpinelSem.St.stdout]

/-! ## 主張（`Correct.lean`）の証明 -/

/-- **持ち上げの定理（メソッド1つ）**。`liftMethod_sound` で生成結果に書き換えて `gen_codegen_correct` を使う。 -/
theorem lift_method_correct : LiftMethodCorrect := by
  intro d f xs v m h hl hd hr
  obtain ⟨hwf, rfl⟩ := liftMethod_sound h
  exact gen_codegen_correct f xs v m hwf hl hd hr

/-- **持ち上げの定理（プログラム全体）**。 -/
theorem lift_program_correct : LiftProgramCorrect := by
  intro p f calls vs m h hc
  obtain ⟨hwf, hl, rfl⟩ := liftProgram_sound h
  refine f.programMany_correct hwf m ?_
  clear hwf h
  induction hc with
  | nil => exact .nil
  | @cons xs v _ _ hx _ ih =>
    exact .cons ⟨hl xs (by simp), hx⟩ (ih (fun ys hy => hl ys (by simp [hy])))

end SpinelSem.DSL
