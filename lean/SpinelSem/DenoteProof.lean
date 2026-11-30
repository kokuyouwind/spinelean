import SpinelSem.RubyM

namespace SpinelSem

/-!
# 一般の定理: 評価器の結果 = 翻訳した Lean のコードの結果（BalasRuby 段階1）

`eval`（fuel を式の入れ子ごとに数える big-step の評価器）と、`denote`（while の繰り返しと
メソッド呼び出しだけを数える RubyM の Lean のコード）が、fuel 切れでない結果について一致することを示す。

1. 評価器を `bindO` の形に書き直す（`eval_binop` など。`match` の形をそろえるだけ）
2. 評価器の単調性（`eval_mono`）: fuel を増やしても、fuel 切れでない結果は変わらない
3. 評価器 → Lean のコード（`denote_of_eval`）: 評価器が fuel `F` で結果を出すなら、呼び出しの深さと
   while の上限が `F` 以上の Lean のコードも同じ結果
4. Lean のコード → 評価器（`eval_of_denote`）: Lean のコードが結果を出すなら、十分大きな fuel の評価器も同じ結果
5. プログラム全体（`runProgram` と `runDenote`）でも同じ
-/

/-- fuel 切れでない結果。 -/
def Conv (r : Outcome α) : Prop := r.1 ≠ .error .outOfFuel

/-- 十分大きいすべての自然数で成り立つ。 -/
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ F, N ≤ F → P F

theorem Eventually.shift {P : Nat → Prop} (h : Eventually (fun F => P (F + 1))) : Eventually P := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun F hF => ?_⟩
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  exact hN G (by omega)

theorem Eventually.and {P Q : Nat → Prop} (hp : Eventually P) (hq : Eventually Q) :
    Eventually (fun F => P F ∧ Q F) := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  exact ⟨max N M, fun F hF => ⟨hN F (by omega), hM F (by omega)⟩⟩

theorem Eventually.mono {P Q : Nat → Prop} (hp : Eventually P) (h : ∀ F, P F → Q F) : Eventually Q := by
  obtain ⟨N, hN⟩ := hp
  exact ⟨N, fun F hF => h F (hN F hF)⟩

theorem Eventually.of {P : Nat → Prop} (h : ∀ F, P F) : Eventually P := ⟨0, fun F _ => h F⟩

@[simp] theorem conv_ok (a : α) (st : St) : Conv ((.ok a, st) : Outcome α) := by
  simp [Conv]

@[simp] theorem conv_error_iff {e : Error} {st : St} : Conv ((.error e, st) : Outcome α) ↔ e ≠ .outOfFuel := by
  simp [Conv]

/-! ## bindO の一般の補題 -/

@[simp] theorem bindO_ok (a : α) (st : St) (k : α → St → Outcome β) : bindO (.ok a, st) k = k a st := rfl

@[simp] theorem bindO_error (e : Error) (st : St) (k : α → St → Outcome β) :
    bindO (.error e, st) k = (.error e, st) := rfl

/-- 前半が fuel 切れでないなら、結果が fuel 切れでないことは後半の性質。 -/
theorem conv_bindO {x : Outcome α} {k : α → St → Outcome β} (h : Conv (bindO x k)) :
    Conv x ∧ ∀ a s, x = (.ok a, s) → Conv (k a s) := by
  rcases x with ⟨_ | a, s⟩
  · simp only [bindO_error, conv_error_iff] at h
    exact ⟨by simpa using h, fun _ _ h' => by cases h'⟩
  · exact ⟨conv_ok _ _, fun a' s' h' => by cases h'; exact h⟩

/-- 前半と後半がそれぞれ（fuel 切れでなければ）等しいなら、全体も等しい。 -/
theorem bindO_congr {x x' : Outcome α} {k k' : α → St → Outcome β}
    (hx : Conv x → x' = x) (hk : ∀ a s, x = (.ok a, s) → Conv (k a s) → k' a s = k a s)
    (h : Conv (bindO x k)) : bindO x' k' = bindO x k := by
  obtain ⟨hcx, hck⟩ := conv_bindO h
  rw [hx hcx]
  rcases hxe : x with ⟨_ | a, s⟩
  · rfl
  · exact hk a s hxe (hck a s hxe)

/-- `bindO_congr` の「十分大きい fuel」版。 -/
theorem bindO_eventually {x : Outcome α} {X : Nat → Outcome α} {k : α → St → Outcome β}
    {K : Nat → α → St → Outcome β}
    (hx : Conv x → Eventually (fun F => X F = x))
    (hk : ∀ a s, x = (.ok a, s) → Conv (k a s) → Eventually (fun F => K F a s = k a s))
    (h : Conv (bindO x k)) : Eventually (fun F => bindO (X F) (K F) = bindO x k) := by
  obtain ⟨hcx, hck⟩ := conv_bindO h
  rcases hxe : x with ⟨_ | a, s⟩
  · subst hxe
    exact (hx hcx).mono fun F h => by rw [h]; rfl
  · subst hxe
    exact ((hx hcx).and (hk a s rfl (hck a s rfl))).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2

/-! ## 評価器を bindO の形に書き直す -/

section Shape
variable {mode : IntMode} {ms : Methods} {F : Nat} {st : St}

theorem eval_assign (x : String) (e : Expr) :
    eval mode ms (F + 1) (.assign x e) st =
      bindO (eval mode ms F e st) (fun v st' => (.ok v, { st' with env := st'.env.set x v })) := by
  simp only [eval]; rcases eval mode ms F e st with ⟨_ | _, _⟩ <;> rfl

theorem eval_neg (e : Expr) :
    eval mode ms (F + 1) (.neg e) st = bindO (eval mode ms F e st) (fun v st' => liftE st' (evalNeg mode v)) := by
  simp only [eval]; rcases eval mode ms F e st with ⟨_ | _, _⟩ <;> rfl

theorem eval_binop (op : BinOp) (a b : Expr) :
    eval mode ms (F + 1) (.binop op a b) st =
      bindO (eval mode ms F a st) (fun va st1 =>
        bindO (eval mode ms F b st1) (fun vb st2 => liftE st2 (evalBinOp mode op va vb))) := by
  simp only [eval]
  rcases eval mode ms F a st with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases eval mode ms F b st1 with ⟨_ | _, _⟩ <;> rfl

theorem eval_ite (c t e : Expr) :
    eval mode ms (F + 1) (.ite c t e) st =
      bindO (eval mode ms F c st) (fun vc st1 => eval mode ms F (if vc.truthy then t else e) st1) := by
  simp only [eval]; rcases eval mode ms F c st with ⟨_ | _, _⟩ <;> rfl

theorem eval_seq (a b : Expr) :
    eval mode ms (F + 1) (.seq a b) st = bindO (eval mode ms F a st) (fun _ st1 => eval mode ms F b st1) := by
  simp only [eval]; rcases eval mode ms F a st with ⟨_ | _, _⟩ <;> rfl

theorem eval_call (f : String) (args : List Expr) :
    eval mode ms (F + 1) (.call f args) st =
      bindO (evalArgs mode ms F args st) (fun vs st1 => invokeO mode ms (fun m s => eval mode ms F m.body s) f vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st with ⟨_ | _, _⟩ <;> rfl

theorem eval_puts (args : List Expr) :
    eval mode ms (F + 1) (.puts args) st =
      bindO (evalArgs mode ms F args st) (fun vs st1 => puts vs ⟨mode, 0⟩ st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st with ⟨_ | _, _⟩ <;> rfl

theorem eval_while (c b : Expr) :
    eval mode ms (F + 1) (.whileLoop c b) st =
      bindO (eval mode ms F c st) (fun vc st1 =>
        if vc.truthy then bindO (eval mode ms F b st1) (fun _ st2 => eval mode ms F (.whileLoop c b) st2)
        else (.ok .nil, st1)) := by
  simp only [eval]
  rcases eval mode ms F c st with ⟨_ | vc, st1⟩
  · rfl
  · simp only [bindO_ok]
    split
    · rcases eval mode ms F b st1 with ⟨_ | _, _⟩ <;> rfl
    · rfl

theorem eval_interp (parts : List Expr) :
    eval mode ms (F + 1) (.interp parts) st =
      bindO (evalArgs mode ms F parts st) (fun vs st1 => interp vs ⟨mode, 0⟩ st1) := by
  simp only [eval]; rcases evalArgs mode ms F parts st with ⟨_ | _, _⟩ <;> rfl

theorem eval_send (r : Expr) (f : String) (args : List Expr) :
    eval mode ms (F + 1) (.send r f args) st =
      bindO (eval mode ms F r st) (fun v st1 =>
        bindO (evalArgs mode ms F args st1) (fun vs st2 =>
          dispatchO mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms F m.body s') g ws s) v f vs st2)) := by
  simp only [eval]
  rcases eval mode ms F r st with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F args st1 with ⟨_ | _, _⟩ <;> rfl

theorem eval_ivarSet (x : String) (e : Expr) :
    eval mode ms (F + 1) (.ivarSet x e) st = bindO (eval mode ms F e st) (fun v st' => ivarSetO st' x v) := by
  simp only [eval]; rcases eval mode ms F e st with ⟨_ | _, _⟩ <;> rfl

theorem eval_new (cls : String) (args : List Expr) :
    eval mode ms (F + 1) (.new cls args) st =
      bindO (evalArgs mode ms F args st) (fun vs st1 =>
        invokeO mode ms (fun m s => eval mode ms F m.body s) (ctorName cls) (.obj cls [] :: vs) st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st with ⟨_ | _, _⟩ <;> rfl

theorem eval_arr (es : List Expr) :
    eval mode ms (F + 1) (.arr es) st = bindO (evalArgs mode ms F es st) (fun vs st1 => allocO "Array" (.arr vs) st1) := by
  simp only [eval]; rcases evalArgs mode ms F es st with ⟨_ | _, _⟩ <;> rfl

theorem eval_sendBlock (r : Expr) (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    eval mode ms (F + 1) (.sendBlock r f args ps ls body) st =
      bindO (eval mode ms F r st) (fun v st1 =>
        bindO (evalArgs mode ms F args st1) (fun vs st2 =>
          blockSendO (blockO ps ls (fun s => eval mode ms F body s)) F v f vs st2)) := by
  simp only [eval]
  rcases eval mode ms F r st with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F args st1 with ⟨_ | _, _⟩ <;> rfl

theorem evalArgs_cons (a : Expr) (as : List Expr) :
    evalArgs mode ms (F + 1) (a :: as) st =
      bindO (eval mode ms F a st) (fun v st1 =>
        bindO (evalArgs mode ms F as st1) (fun vs st2 => (.ok (v :: vs), st2))) := by
  simp only [evalArgs]
  rcases eval mode ms F a st with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F as st1 with ⟨_ | _, _⟩ <;> rfl

theorem runTop_expr (e : Expr) (rest : Program) :
    runTop mode F ms (.expr e :: rest) st = bindO (eval mode ms F e st) (fun _ st1 => runTop mode F ms rest st1) := by
  simp only [runTop]; rcases eval mode ms F e st with ⟨_ | _, _⟩ <;> rfl

end Shape

/-! ## invokeO と whileLoop の補題 -/

theorem invokeO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {f : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeO mode ms run f vs st)) :
    invokeO mode ms run' f vs st = invokeO mode ms run f vs st := by
  unfold invokeO at h ⊢
  cases hf : ms.find? f with
  | none => rfl
  | some m =>
    rw [hf] at h
    by_cases hl : m.params.length = vs.length
    · simp only [hl, ite_true] at h ⊢
      have hc : Conv (run m { st with env := m.params.zip vs }) := by
        revert h
        rcases run m { st with env := m.params.zip vs } with ⟨_ | _, _⟩
        · exact id
        · intro _; exact conv_ok _ _
      rw [hr m _ hc]
    · simp only [hl, ite_false]

theorem invokeO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {f : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeO mode ms run f vs st)) :
    Eventually (fun F => invokeO mode ms (R F) f vs st = invokeO mode ms run f vs st) := by
  unfold invokeO at h ⊢
  cases hf : ms.find? f with
  | none => exact Eventually.of fun _ => rfl
  | some m =>
    rw [hf] at h
    by_cases hl : m.params.length = vs.length
    · simp only [hl, ite_true] at h ⊢
      have hc : Conv (run m { st with env := m.params.zip vs }) := by
        revert h
        rcases run m { st with env := m.params.zip vs } with ⟨_ | _, _⟩
        · exact id
        · intro _; exact conv_ok _ _
      exact (hr m _ hc).mono fun F hF => by rw [hF]
    · exact Eventually.of fun _ => by simp only [hl, ite_false]

/-- レシーバつきの呼び出しは、呼び出し先が（fuel 切れでなければ）等しいなら等しい。 -/
theorem dispatchO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {v : Value}
    {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (dispatchO mode inv v f vs st)) :
    dispatchO mode inv' v f vs st = dispatchO mode inv v f vs st := by
  unfold dispatchO at h ⊢
  cases v with
  | obj c fs =>
    simp only at h ⊢
    split
    · rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · rfl
      · rename_i hf
        simp only [hf, ite_false] at h
        exact hi _ _ _ h
  | ref c a =>
    simp only at h ⊢
    split
    · rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · rfl
      · rename_i hf
        simp only [hf, ite_false] at h
        exact hi _ _ _ h
  | _ => rfl

theorem dispatchO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {v : Value} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (dispatchO mode inv v f vs st)) :
    Eventually (fun F => dispatchO mode (I F) v f vs st = dispatchO mode inv v f vs st) := by
  unfold dispatchO at h ⊢
  cases v with
  | obj c fs =>
    simp only at h ⊢
    split
    · exact Eventually.of fun _ => rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · exact Eventually.of fun _ => rfl
      · rename_i hf
        simp only [hf, ite_false] at h
        exact hi _ _ _ h
  | ref c a =>
    simp only at h ⊢
    split
    · exact Eventually.of fun _ => rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · exact Eventually.of fun _ => rfl
      · rename_i hf
        simp only [hf, ite_false] at h
        exact hi _ _ _ h
  | _ => exact Eventually.of fun _ => rfl

/-! ## ブロックの補題（段階4） -/

theorem blockO_congr {ps ls : List String} {run run' : St → Outcome Value} {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → run' s = run s) (h : Conv (blockO ps ls run ws st)) :
    blockO ps ls run' ws st = blockO ps ls run ws st := by
  unfold blockO at h ⊢
  split
  · rename_i hp
    simp only [hp, ite_true] at h
    exact bindO_congr (hr _) (fun _ _ _ _ => rfl) h
  · rfl

theorem blockO_eventually {ps ls : List String} {run : St → Outcome Value} {R : Nat → St → Outcome Value}
    {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → Eventually (fun F => R F s = run s)) (h : Conv (blockO ps ls run ws st)) :
    Eventually (fun F => blockO ps ls (R F) ws st = blockO ps ls run ws st) := by
  unfold blockO at h ⊢
  split
  · rename_i hp
    simp only [hp, ite_true] at h
    exact bindO_eventually (hr _) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  · exact Eventually.of fun _ => rfl

/-- 繰り返しは、ブロックが（fuel 切れでなければ）等しく、上限が大きければ等しい。 -/
theorem blockLoop_congr {blk blk' : List Value → St → Outcome Value} {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' i : Nat) (st : St), n ≤ n' → Conv (blockLoop blk next i n st) →
      blockLoop blk' next i n' st = blockLoop blk next i n st
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, n', i, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    simp only [blockLoop] at h ⊢
    split
    · rfl
    · rename_i x hx
      simp only [hx] at h
      exact bindO_congr (hb _ _) (fun _ s1 _ hc => bindO_congr
        (blockLoop_congr hb n n' (i + 1) s1 (by omega)) (fun _ _ _ _ => rfl) hc) h

/-- `blockLoop_congr` の「十分大きい fuel」版。評価器の側は、ブロックの fuel と繰り返しの上限の両方が大きいとき。 -/
theorem blockLoop_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n i : Nat) (st : St), Conv (blockLoop blk next i n st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → blockLoop (BLK G) next i F st = blockLoop blk next i n st
  | 0, _, _, h => absurd rfl h
  | n + 1, i, st, h => by
    simp only [blockLoop] at h
    cases hx : next i st with
    | none => exact ⟨1, fun F G hF _ => by
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [blockLoop, hx]⟩
    | some x =>
      simp only [hx] at h
      obtain ⟨hc1, hk⟩ := conv_bindO h
      obtain ⟨N1, hN1⟩ := hb [x] st hc1
      rcases hbx : blk [x] st with ⟨_ | v, st1⟩
      · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [blockLoop, hx, hN1 G (by omega), hbx, bindO_error]
      · have hc2 := hk v st1 hbx
        obtain ⟨hc3, _⟩ := conv_bindO hc2
        obtain ⟨N2, hN2⟩ := blockLoop_eventually hb n (i + 1) st1 hc3
        refine ⟨N1 + N2 + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [blockLoop, hx, hN1 G (by omega), hbx, bindO_ok, hN2 F G (by omega) (by omega)]

theorem blockSendO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (blockSendO blk n v f vs st)) : blockSendO blk' n' v f vs st = blockSendO blk n v f vs st := by
  unfold blockSendO at h ⊢
  split
  · exact bindO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ _ => rfl) h
  · exact bindO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ _ => rfl) h
  · exact bindO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ _ => rfl) h
  · rfl

theorem blockLoop_eventually' {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value} {n i : Nat} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (blockLoop blk next i n st)) :
    Eventually (fun F => blockLoop (BLK F) next i F st = blockLoop blk next i n st) := by
  obtain ⟨N, hN⟩ := blockLoop_eventually hb n i st h
  exact ⟨N, fun F hF => hN F F hF hF⟩

theorem blockSendO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (blockSendO blk n v f vs st)) :
    Eventually (fun F => blockSendO (BLK F) F v f vs st = blockSendO blk n v f vs st) := by
  unfold blockSendO at h ⊢
  split
  · exact bindO_eventually (fun hc => blockLoop_eventually' hb hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  · exact bindO_eventually (fun hc => blockLoop_eventually' hb hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  · exact bindO_eventually (fun hc => blockLoop_eventually' hb hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  · exact Eventually.of fun _ => rfl

theorem whileLoop_succ (cond body : RubyM Value) (c : Ctx) (i : Nat) (st : St) :
    whileLoop cond body c (i + 1) st =
      bindO (cond c st) (fun vc st1 =>
        if vc.truthy then bindO (body c st1) (fun _ st2 => whileLoop cond body c i st2)
        else (.ok .nil, st1)) := by
  simp only [whileLoop]
  rcases cond c st with ⟨_ | vc, st1⟩
  · rfl
  · simp only [bindO_ok]
    split
    · rcases body c st1 with ⟨_ | _, _⟩ <;> rfl
    · rfl

/-! ## 評価器の単調性 -/

section Mono
variable {mode : IntMode} {ms : Methods}

theorem eval_succ : ∀ F,
    (∀ e st, Conv (eval mode ms F e st) → eval mode ms (F + 1) e st = eval mode ms F e st) ∧
    (∀ as st, Conv (evalArgs mode ms F as st) → evalArgs mode ms (F + 1) as st = evalArgs mode ms F as st)
  | 0 => ⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩
  | F + 1 => by
    obtain ⟨ih, iha⟩ := eval_succ F
    refine ⟨fun e st h => ?_, fun as st h => ?_⟩
    · cases e with
      | int _ | bool _ | nil | var _ | str _ | self | ivar _ => rfl
      | interp parts =>
        rw [eval_interp] at h ⊢; rw [eval_interp]
        exact bindO_congr (iha parts st) (fun _ _ _ _ => rfl) h
      | send r f args =>
        rw [eval_send] at h ⊢; rw [eval_send]
        exact bindO_congr (ih r st) (fun _ s1 _ hk => bindO_congr (iha args s1)
          (fun _ _ _ hd => dispatchO_congr (fun _ _ _ hc => invokeO_congr (fun m s hm => ih m.body s hm) hc) hd) hk) h
      | ivarSet x e =>
        rw [eval_ivarSet] at h ⊢; rw [eval_ivarSet]
        exact bindO_congr (ih e st) (fun _ _ _ _ => rfl) h
      | new cls args =>
        rw [eval_new] at h ⊢; rw [eval_new]
        exact bindO_congr (iha args st) (fun _ s1 _ hk => invokeO_congr (fun m s hc => ih m.body s hc) hk) h
      | arr es =>
        rw [eval_arr] at h ⊢; rw [eval_arr]
        exact bindO_congr (iha es st) (fun _ _ _ _ => rfl) h
      | sendBlock r f args ps ls body =>
        rw [eval_sendBlock] at h ⊢; rw [eval_sendBlock]
        exact bindO_congr (ih r st) (fun _ s1 _ hk => bindO_congr (iha args s1)
          (fun _ _ _ hd => blockSendO_congr (fun ws s hb => blockO_congr (fun s' hs => ih body s' hs) hb)
            (Nat.le_succ F) hd) hk) h
      | assign x e =>
        rw [eval_assign] at h ⊢; rw [eval_assign]
        exact bindO_congr (ih e st) (fun _ _ _ _ => rfl) h
      | neg e =>
        rw [eval_neg] at h ⊢; rw [eval_neg]
        exact bindO_congr (ih e st) (fun _ _ _ _ => rfl) h
      | binop op a b =>
        rw [eval_binop] at h ⊢; rw [eval_binop]
        exact bindO_congr (ih a st) (fun _ s1 _ hk => bindO_congr (ih b s1) (fun _ _ _ _ => rfl) hk) h
      | ite c t e =>
        rw [eval_ite] at h ⊢; rw [eval_ite]
        exact bindO_congr (ih c st) (fun _ s1 _ hk => ih _ s1 hk) h
      | seq a b =>
        rw [eval_seq] at h ⊢; rw [eval_seq]
        exact bindO_congr (ih a st) (fun _ s1 _ hk => ih b s1 hk) h
      | call f args =>
        rw [eval_call] at h ⊢; rw [eval_call]
        exact bindO_congr (iha args st) (fun _ s1 _ hk => invokeO_congr (fun m s hc => ih m.body s hc) hk) h
      | puts args =>
        rw [eval_puts] at h ⊢; rw [eval_puts]
        exact bindO_congr (iha args st) (fun _ _ _ _ => rfl) h
      | whileLoop c b =>
        rw [eval_while] at h ⊢; rw [eval_while]
        refine bindO_congr (ih c st) (fun vc s1 _ hk => ?_) h
        split
        · rename_i hv
          simp only [hv, ite_true] at hk
          exact bindO_congr (ih b s1) (fun _ s2 _ hw => ih _ s2 hw) hk
        · rfl
    · cases as with
      | nil => rfl
      | cons a as =>
        rw [evalArgs_cons] at h ⊢; rw [evalArgs_cons]
        exact bindO_congr (ih a st) (fun _ s1 _ hk => bindO_congr (iha as s1) (fun _ _ _ _ => rfl) hk) h

/-- **評価器の単調性**: fuel 切れでない結果は、fuel を増やしても変わらない。 -/
theorem eval_mono {F F' : Nat} {e : Expr} {st : St} (h : Conv (eval mode ms F e st)) (hF : F ≤ F') :
    eval mode ms F' e st = eval mode ms F e st := by
  obtain ⟨d, rfl⟩ : ∃ d, F' = F + d := ⟨F' - F, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, (eval_succ (F + d)).1 e st (by rw [ih (by omega)]; exact h), ih (by omega)]

theorem evalArgs_mono {F F' : Nat} {as : List Expr} {st : St} (h : Conv (evalArgs mode ms F as st))
    (hF : F ≤ F') : evalArgs mode ms F' as st = evalArgs mode ms F as st := by
  obtain ⟨d, rfl⟩ : ∃ d, F' = F + d := ⟨F' - F, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, (eval_succ (F + d)).2 as st (by rw [ih (by omega)]; exact h), ih (by omega)]

theorem runTop_mono {F F' : Nat} (hF : F ≤ F') :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (runTop mode F ms p st) →
      runTop mode F' ms p st = runTop mode F ms p st
  | [], _, _, _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop] at h ⊢
    exact runTop_mono hF rest (m :: ms) st h
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_mono hF rest _ st h
    · rfl
  | .expr e :: rest, ms, st, h => by
    rw [runTop_expr] at h ⊢; rw [runTop_expr]
    exact bindO_congr (fun hc => eval_mono hc hF) (fun _ s1 _ hk => runTop_mono hF rest ms s1 hk) h

end Mono

/-! ## 翻訳した Lean のコードを、状態を渡して実行した形 -/

section DenoteRun
variable {call : Callee} {c : Ctx} {st : St}

theorem denote_int (n : Int) : denote call (.int n) c st = liftE st (evalLit c.mode n) := rfl
theorem denote_bool (b : Bool) : denote call (.bool b) c st = (.ok (.bool b), st) := rfl
theorem denote_nil : denote call .nil c st = (.ok .nil, st) := rfl
theorem denote_var (x : String) : denote call (.var x) c st = (.ok (st.env.lookup x), st) := rfl
theorem denote_assign (x : String) (e : Expr) :
    denote call (.assign x e) c st =
      bindO (denote call e c st) (fun v st' => (.ok v, { st' with env := st'.env.set x v })) := rfl
theorem denote_neg (e : Expr) :
    denote call (.neg e) c st = bindO (denote call e c st) (fun v st' => liftE st' (evalNeg c.mode v)) := rfl
theorem denote_binop (op : BinOp) (a b : Expr) :
    denote call (.binop op a b) c st =
      bindO (denote call a c st) (fun va st1 =>
        bindO (denote call b c st1) (fun vb st2 => liftE st2 (evalBinOp c.mode op va vb))) := rfl
theorem denote_ite (cnd t e : Expr) :
    denote call (.ite cnd t e) c st =
      bindO (denote call cnd c st) (fun vc st1 => denote call (if vc.truthy then t else e) c st1) := by
  show bindO _ _ = bindO _ _
  congr 1; funext vc st1
  by_cases hv : vc.truthy = true <;> simp [hv]
theorem denote_seq (a b : Expr) :
    denote call (.seq a b) c st = bindO (denote call a c st) (fun _ st1 => denote call b c st1) := rfl
theorem denote_call (f : String) (args : List Expr) :
    denote call (.call f args) c st = bindO (denoteArgs call args c st) (fun vs st1 => call f vs c st1) := rfl
theorem denote_puts (args : List Expr) :
    denote call (.puts args) c st = bindO (denoteArgs call args c st) (fun vs st1 => puts vs c st1) := rfl
theorem denote_while (cnd b : Expr) :
    denote call (.whileLoop cnd b) c st = whileLoop (denote call cnd) (denote call b) c c.fuel st := rfl
theorem denote_str (s : String) : denote call (.str s) c st = liftE st (evalStr s) := rfl
theorem denote_interp (parts : List Expr) :
    denote call (.interp parts) c st = bindO (denoteArgs call parts c st) (fun vs st1 => interp vs c st1) := rfl
theorem denote_send (r : Expr) (f : String) (args : List Expr) :
    denote call (.send r f args) c st =
      bindO (denote call r c st) (fun v st1 =>
        bindO (denoteArgs call args c st1) (fun vs st2 =>
          dispatchO c.mode (fun g ws s => call g ws c s) v f vs st2)) := rfl
theorem denote_self : denote call .self c st = liftE st (evalSelf st.env) := rfl
theorem denote_ivar (x : String) : denote call (.ivar x) c st = ivarO st x := rfl
theorem denote_arr (es : List Expr) :
    denote call (.arr es) c st = bindO (denoteArgs call es c st) (fun vs st1 => allocO "Array" (.arr vs) st1) := rfl
theorem denote_sendBlock (r : Expr) (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    denote call (.sendBlock r f args ps ls body) c st =
      bindO (denote call r c st) (fun v st1 =>
        bindO (denoteArgs call args c st1) (fun vs st2 =>
          blockSendO (blockO ps ls (fun s => denote call body c s)) c.fuel v f vs st2)) := rfl
theorem denote_ivarSet (x : String) (e : Expr) :
    denote call (.ivarSet x e) c st = bindO (denote call e c st) (fun v st' => ivarSetO st' x v) := rfl
theorem denote_new (cls : String) (args : List Expr) :
    denote call (.new cls args) c st =
      bindO (denoteArgs call args c st) (fun vs st1 => call (ctorName cls) (.obj cls [] :: vs) c st1) := rfl
theorem denoteArgs_nil : denoteArgs call [] c st = (.ok [], st) := rfl
theorem denoteArgs_cons (a : Expr) (as : List Expr) :
    denoteArgs call (a :: as) c st =
      bindO (denote call a c st) (fun v st1 =>
        bindO (denoteArgs call as c st1) (fun vs st2 => (.ok (v :: vs), st2))) := by
  show bindO _ _ = bindO _ _
  congr 1
theorem table_succ (ms : Methods) (k : Nat) (f : String) (vs : List Value) :
    table ms (k + 1) f vs c st = invokeO c.mode ms (fun m s => denote (table ms k) m.body c s) f vs st := rfl
theorem table_zero (ms : Methods) (f : String) (vs : List Value) :
    table ms 0 f vs c st = (.error .outOfFuel, st) := rfl

end DenoteRun

/-! ## 評価器 → Lean のコード -/

section EvalToDenote
variable {mode : IntMode} {ms : Methods}

theorem denote_of_eval_aux : ∀ F,
    (∀ e st k j, F ≤ k → F ≤ j → Conv (eval mode ms F e st) →
      denote (table ms k) e ⟨mode, j⟩ st = eval mode ms F e st) ∧
    (∀ as st k j, F ≤ k → F ≤ j → Conv (evalArgs mode ms F as st) →
      denoteArgs (table ms k) as ⟨mode, j⟩ st = evalArgs mode ms F as st) ∧
    (∀ cnd b st k j i, F ≤ k → F ≤ j → F ≤ i → Conv (eval mode ms F (.whileLoop cnd b) st) →
      whileLoop (denote (table ms k) cnd) (denote (table ms k) b) ⟨mode, j⟩ i st =
        eval mode ms F (.whileLoop cnd b) st)
  | 0 => ⟨fun _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ h => absurd rfl h,
      fun _ _ _ _ _ _ _ _ _ h => absurd rfl h⟩
  | F + 1 => by
    obtain ⟨ih, iha, ihw⟩ := denote_of_eval_aux F
    have hw : ∀ cnd b st k j i, F + 1 ≤ k → F + 1 ≤ j → F + 1 ≤ i →
        Conv (eval mode ms (F + 1) (.whileLoop cnd b) st) →
        whileLoop (denote (table ms k) cnd) (denote (table ms k) b) ⟨mode, j⟩ i st =
          eval mode ms (F + 1) (.whileLoop cnd b) st := by
      intro cnd b st k j i hk hj hi h
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [eval_while] at h ⊢
      rw [whileLoop_succ]
      refine bindO_congr (ih cnd st k j (by omega) (by omega)) (fun vc s1 _ hc => ?_) h
      split
      · rename_i hv
        simp only [hv, ite_true] at hc
        exact bindO_congr (ih b s1 k j (by omega) (by omega))
          (fun _ s2 _ hc2 => ihw cnd b s2 k j i (by omega) (by omega) (by omega) hc2) hc
      · rfl
    refine ⟨fun e st k j hk hj h => ?_, fun as st k j hk hj h => ?_, ?_⟩
    · cases e with
      | int _ | bool _ | nil | var _ | str _ | self | ivar _ => rfl
      | interp parts =>
        rw [eval_interp] at h ⊢; rw [denote_interp]
        exact bindO_congr (iha parts st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | send r f args =>
        rw [eval_send] at h ⊢; rw [denote_send]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact bindO_congr (ih r st (k + 1) j (by omega) (by omega))
          (fun _ s1 _ hc => bindO_congr (iha args s1 (k + 1) j (by omega) (by omega))
            (fun _ _ _ hd => dispatchO_congr (fun g ws s hi => by
              rw [table_succ]
              exact invokeO_congr (fun m s hm => ih m.body s k j (by omega) (by omega) hm) hi) hd) hc) h
      | ivarSet x e =>
        rw [eval_ivarSet] at h ⊢; rw [denote_ivarSet]
        exact bindO_congr (ih e st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | new cls args =>
        rw [eval_new] at h ⊢; rw [denote_new]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine bindO_congr (iha args st (k + 1) j (by omega) (by omega)) (fun vs s1 _ hc => ?_) h
        rw [table_succ]
        exact invokeO_congr (fun m s hm => ih m.body s k j (by omega) (by omega) hm) hc
      | arr es =>
        rw [eval_arr] at h ⊢; rw [denote_arr]
        exact bindO_congr (iha es st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | sendBlock r f args ps ls body =>
        rw [eval_sendBlock] at h ⊢; rw [denote_sendBlock]
        exact bindO_congr (ih r st k j (by omega) (by omega))
          (fun _ s1 _ hc => bindO_congr (iha args s1 k j (by omega) (by omega))
            (fun _ _ _ hd => blockSendO_congr
              (fun ws s hb => blockO_congr (fun s' hs => ih body s' k j (by omega) (by omega) hs) hb)
              (Nat.le_of_succ_le hj) hd) hc) h
      | assign x e =>
        rw [eval_assign] at h ⊢; rw [denote_assign]
        exact bindO_congr (ih e st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | neg e =>
        rw [eval_neg] at h ⊢; rw [denote_neg]
        exact bindO_congr (ih e st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | binop op a b =>
        rw [eval_binop] at h ⊢; rw [denote_binop]
        exact bindO_congr (ih a st k j (by omega) (by omega))
          (fun _ s1 _ hc => bindO_congr (ih b s1 k j (by omega) (by omega)) (fun _ _ _ _ => rfl) hc) h
      | ite cnd t e =>
        rw [eval_ite] at h ⊢; rw [denote_ite]
        exact bindO_congr (ih cnd st k j (by omega) (by omega))
          (fun _ s1 _ hc => ih _ s1 k j (by omega) (by omega) hc) h
      | seq a b =>
        rw [eval_seq] at h ⊢; rw [denote_seq]
        exact bindO_congr (ih a st k j (by omega) (by omega))
          (fun _ s1 _ hc => ih b s1 k j (by omega) (by omega) hc) h
      | call f args =>
        rw [eval_call] at h ⊢; rw [denote_call]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine bindO_congr (iha args st (k + 1) j (by omega) (by omega)) (fun vs s1 _ hc => ?_) h
        rw [table_succ]
        exact invokeO_congr (fun m s hm => ih m.body s k j (by omega) (by omega) hm) hc
      | puts args =>
        rw [eval_puts] at h ⊢; rw [denote_puts]
        exact bindO_congr (iha args st k j (by omega) (by omega)) (fun _ _ _ _ => rfl) h
      | whileLoop cnd b =>
        rw [denote_while]
        exact hw cnd b st k j j hk hj hj h
    · cases as with
      | nil => rfl
      | cons a as =>
        rw [evalArgs_cons] at h ⊢; rw [denoteArgs_cons]
        exact bindO_congr (ih a st k j (by omega) (by omega))
          (fun _ s1 _ hc => bindO_congr (iha as s1 k j (by omega) (by omega)) (fun _ _ _ _ => rfl) hc) h
    · exact hw

end EvalToDenote

/-- **評価器 → Lean のコード**: 評価器が fuel `F` で fuel 切れでない結果を出すなら、呼び出しの深さ `k` と
while の上限 `j` が `F` 以上の Lean のコードも同じ結果を出す。 -/
theorem denote_of_eval {mode : IntMode} {ms : Methods} {F k j : Nat} {e : Expr} {st : St}
    (hk : F ≤ k) (hj : F ≤ j) (h : Conv (eval mode ms F e st)) :
    denote (table ms k) e ⟨mode, j⟩ st = eval mode ms F e st :=
  (denote_of_eval_aux F).1 e st k j hk hj h

/-! ## Lean のコード → 評価器 -/

/-- while の繰り返しについて: 条件と本体が評価器と一致するなら、繰り返し全体も一致する。 -/
theorem eval_of_whileLoop {mode : IntMode} {ms : Methods} {c : Ctx} {cnd b : Expr}
    {dc db : RubyM Value}
    (hc : ∀ st, Conv (dc c st) → Eventually (fun F => eval mode ms F cnd st = dc c st))
    (hb : ∀ st, Conv (db c st) → Eventually (fun F => eval mode ms F b st = db c st)) :
    ∀ i st, Conv (whileLoop dc db c i st) →
      Eventually (fun F => eval mode ms F (.whileLoop cnd b) st = whileLoop dc db c i st)
  | 0, _, h => absurd rfl h
  | i + 1, st, h => by
    rw [whileLoop_succ] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_while]
    refine bindO_eventually (hc st) (fun vc s1 _ hk => ?_) h
    by_cases hv : vc.truthy = true
    · simp only [hv, ite_true] at hk ⊢
      exact bindO_eventually (hb s1) (fun _ s2 _ hw => eval_of_whileLoop hc hb i s2 hw) hk
    · simp only [hv] at hk ⊢
      exact Eventually.of fun _ => rfl

section DenoteToEval
variable {mode : IntMode} {ms : Methods} {j : Nat} {call : Callee}

mutual
/-- 呼び出し先 `call` が評価器のメソッド呼び出しと（十分大きな fuel で）一致するなら、
`call` を使って翻訳した Lean のコードも評価器と一致する。 -/
theorem eval_of_denote_open
    (hcall : ∀ f vs st, Conv (call f vs ⟨mode, j⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s) f vs st = call f vs ⟨mode, j⟩ st)) :
    ∀ (e : Expr) (st : St), Conv (denote call e ⟨mode, j⟩ st) →
      Eventually (fun F => eval mode ms F e st = denote call e ⟨mode, j⟩ st)
  | .int _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .bool _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .nil, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .var _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .str _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .self, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .ivar _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .ivarSet x e, st, h => by
    rw [denote_ivarSet] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ivarSet]
    exact bindO_eventually (eval_of_denote_open hcall e st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .new cls args, st, h => by
    rw [denote_new] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_new]
    exact bindO_eventually (eval_of_denote_openArgs hcall args st) (fun vs s1 _ hc => hcall _ _ s1 hc) h
  | .arr es, st, h => by
    rw [denote_arr] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_arr]
    exact bindO_eventually (eval_of_denote_openArgs hcall es st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .sendBlock r f args ps ls body, st, h => by
    rw [denote_sendBlock] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_sendBlock]
    exact bindO_eventually (eval_of_denote_open hcall r st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall args s1)
        (fun _ _ _ hd => blockSendO_eventually
          (fun ws s hb => blockO_eventually (fun s' hs => eval_of_denote_open hcall body s' hs) hb) hd) hc) h
  | .interp parts, st, h => by
    rw [denote_interp] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_interp]
    exact bindO_eventually (eval_of_denote_openArgs hcall parts st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .send r f args, st, h => by
    rw [denote_send] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_send]
    exact bindO_eventually (eval_of_denote_open hcall r st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall args s1)
        (fun _ _ _ hd => dispatchO_eventually (fun g ws s hi => hcall g ws s hi) hd) hc) h
  | .assign x e, st, h => by
    rw [denote_assign] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_assign]
    exact bindO_eventually (eval_of_denote_open hcall e st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .neg e, st, h => by
    rw [denote_neg] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_neg]
    exact bindO_eventually (eval_of_denote_open hcall e st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .binop op a b, st, h => by
    rw [denote_binop] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_binop]
    exact bindO_eventually (eval_of_denote_open hcall a st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_open hcall b s1)
        (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h
  | .ite cnd t e, st, h => by
    rw [denote_ite] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ite]
    refine bindO_eventually (eval_of_denote_open hcall cnd st) (fun vc s1 _ hc => ?_) h
    by_cases hv : vc.truthy = true
    · simp only [hv, ite_true] at hc ⊢; exact eval_of_denote_open hcall t s1 hc
    · simp only [hv] at hc ⊢; exact eval_of_denote_open hcall e s1 hc
  | .seq a b, st, h => by
    rw [denote_seq] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_seq]
    exact bindO_eventually (eval_of_denote_open hcall a st)
      (fun _ s1 _ hc => eval_of_denote_open hcall b s1 hc) h
  | .call f args, st, h => by
    rw [denote_call] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_call]
    exact bindO_eventually (eval_of_denote_openArgs hcall args st) (fun vs s1 _ hc => hcall f vs s1 hc) h
  | .puts args, st, h => by
    rw [denote_puts] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_puts]
    exact bindO_eventually (eval_of_denote_openArgs hcall args st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .whileLoop cnd b, st, h => by
    rw [denote_while] at h ⊢
    exact eval_of_whileLoop (eval_of_denote_open hcall cnd) (eval_of_denote_open hcall b) j st h

theorem eval_of_denote_openArgs
    (hcall : ∀ f vs st, Conv (call f vs ⟨mode, j⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s) f vs st = call f vs ⟨mode, j⟩ st)) :
    ∀ (as : List Expr) (st : St), Conv (denoteArgs call as ⟨mode, j⟩ st) →
      Eventually (fun F => evalArgs mode ms F as st = denoteArgs call as ⟨mode, j⟩ st)
  | [], _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | a :: as, st, h => by
    rw [denoteArgs_cons] at h ⊢
    refine Eventually.shift ?_
    simp only [evalArgs_cons]
    exact bindO_eventually (eval_of_denote_open hcall a st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall as s1)
        (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h
end

end DenoteToEval

/-- メソッド表から作った呼び出し先 `table ms k` は、評価器のメソッド呼び出しと一致する（深さ `k` の帰納法）。 -/
theorem table_eventually {mode : IntMode} {ms : Methods} {j : Nat} :
    ∀ k f vs st, Conv (table ms k f vs ⟨mode, j⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s) f vs st = table ms k f vs ⟨mode, j⟩ st)
  | 0, _, _, _, h => absurd rfl h
  | k + 1, f, vs, st, h => by
    rw [table_succ] at h ⊢
    exact invokeO_eventually (fun m s hm => eval_of_denote_open (table_eventually k) m.body s hm) h

/-- **Lean のコード → 評価器**: Lean のコードが fuel 切れでない結果を出すなら、十分大きな fuel の評価器も同じ結果を出す。 -/
theorem eval_of_denote {mode : IntMode} {ms : Methods} {k j : Nat} {e : Expr} {st : St}
    (h : Conv (denote (table ms k) e ⟨mode, j⟩ st)) :
    Eventually (fun F => eval mode ms F e st = denote (table ms k) e ⟨mode, j⟩ st) :=
  eval_of_denote_open (table_eventually k) e st h

/-- **一般の定理（式）**: fuel 切れでない結果 `r` について、「十分大きな fuel の評価器の結果が `r`」と
「十分大きな深さ・上限の Lean のコードの結果が `r`」は同値。 -/
theorem denote_correct (mode : IntMode) (ms : Methods) (e : Expr) (st : St) (r : Outcome Value)
    (hr : Conv r) :
    (∃ N, ∀ fuel, N ≤ fuel → eval mode ms fuel e st = r) ↔
      (∃ N, ∀ k, N ≤ k → denote (table ms k) e ⟨mode, k⟩ st = r) := by
  constructor
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    refine ⟨N, fun k hk => ?_⟩
    rw [← h]
    exact denote_of_eval hk hk (by rw [h]; exact hr)
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    obtain ⟨M, hM⟩ := eval_of_denote (h ▸ hr : Conv (denote (table ms N) e ⟨mode, N⟩ st))
    exact ⟨M, fun fuel hf => by rw [hM fuel hf, h]⟩

/-! ## プログラム全体 -/

section Top
variable {mode : IntMode}

theorem denoteTop_expr (k : Nat) (ms : Methods) (e : Expr) (rest : Program) (c : Ctx) (st : St) :
    denoteTop k ms (.expr e :: rest) c st =
      bindO (denote (table ms k) e c st) (fun _ st1 => denoteTop k ms rest c st1) := rfl

theorem denoteTop_defn (k : Nat) (ms : Methods) (m : MethodDef) (rest : Program) :
    denoteTop k ms (.defn m :: rest) = denoteTop k (m :: ms) rest := rfl

theorem denoteTop_nil (k : Nat) (ms : Methods) (c : Ctx) (st : St) :
    denoteTop k ms [] c st = (.ok (), st) := rfl

theorem denoteTop_of_runTop {F k : Nat} (hk : F ≤ k) :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (runTop mode F ms p st) →
      denoteTop k ms p ⟨mode, k⟩ st = runTop mode F ms p st
  | [], _, _, _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    exact denoteTop_of_runTop hk rest (m :: ms) st h
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact denoteTop_of_runTop hk rest _ st h
    · rfl
  | .expr e :: rest, ms, st, h => by
    rw [runTop_expr] at h ⊢; rw [denoteTop_expr]
    exact bindO_congr (fun hc => denote_of_eval hk hk hc)
      (fun _ s1 _ hc => denoteTop_of_runTop hk rest ms s1 hc) h

theorem runTop_of_denoteTop {k : Nat} :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (denoteTop k ms p ⟨mode, k⟩ st) →
      Eventually (fun F => runTop mode F ms p st = denoteTop k ms p ⟨mode, k⟩ st)
  | [], _, _, _ => Eventually.of fun _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    exact runTop_of_denoteTop rest (m :: ms) st h
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_of_denoteTop rest _ st h
    · exact Eventually.of fun _ => rfl
  | .expr e :: rest, ms, st, h => by
    rw [denoteTop_expr] at h ⊢
    simp only [runTop_expr]
    exact bindO_eventually (fun hc => eval_of_denote hc)
      (fun _ s1 _ hc => runTop_of_denoteTop rest ms s1 hc) h

/-- 結果を `RunResult` にする（`runProgramRaw` と `runDenote` の共通部分）。 -/
def toRunResult : Outcome Unit → RunResult
  | (.ok (), st) => { stdout := st.stdout, error := none }
  | (.error e, st) => { stdout := st.stdout, error := some e }

theorem runProgram_eq (fuel : Nat) (p : Program) :
    runProgram mode fuel p = (toRunResult (runTop mode fuel [] p { env := [], out := [] })).adjust mode p := by
  unfold runProgram runProgramRaw
  rcases runTop mode fuel [] p { env := [], out := [] } with ⟨_ | ⟨⟩, _⟩ <;> rfl

theorem runDenote_eq (k : Nat) (p : Program) :
    runDenote mode k p = (toRunResult (denoteTop k [] p ⟨mode, k⟩ { env := [], out := [] })).adjust mode p := by
  unfold runDenote
  rcases denoteTop k [] p ⟨mode, k⟩ { env := [], out := [] } with ⟨_ | ⟨⟩, _⟩ <;> rfl

theorem spinelPromotion_ne_outOfFuel {p : Program} {e : Error} (h : e ≠ .outOfFuel) :
    spinelPromotion mode p e ≠ .outOfFuel := by
  unfold spinelPromotion
  split
  · split <;> simp
  · exact h

theorem conv_of_adjust {p : Program} {x : Outcome Unit}
    (h : ((toRunResult x).adjust mode p).error ≠ some .outOfFuel) : Conv x := by
  rcases x with ⟨e | ⟨⟩, st⟩
  · intro he
    cases he
    simp [toRunResult, RunResult.adjust, spinelPromotion] at h
  · exact conv_ok _ _

/-- **一般の定理（プログラム全体）**: fuel 切れで止まったのでない実行結果 `r` について、
「十分大きな fuel の意味論（`runProgram`）の結果が `r`」と「十分大きな深さ・上限の Lean のコード（`runDenote`）の結果が `r`」は同値。 -/
theorem runDenote_correct (mode : IntMode) (p : Program) (r : RunResult) (hr : r.error ≠ some .outOfFuel) :
    (∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel p = r) ↔
      (∃ N, ∀ k, N ≤ k → runDenote mode k p = r) := by
  constructor
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    rw [runProgram_eq] at h
    have hc := conv_of_adjust (h ▸ hr)
    refine ⟨N, fun k hk => ?_⟩
    rw [runDenote_eq, denoteTop_of_runTop hk p [] _ hc, h]
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    rw [runDenote_eq] at h
    have hc := conv_of_adjust (h ▸ hr)
    obtain ⟨M, hM⟩ := runTop_of_denoteTop p [] _ hc
    exact ⟨M, fun fuel hf => by rw [runProgram_eq, hM fuel hf, h]⟩

end Top

end SpinelSem
