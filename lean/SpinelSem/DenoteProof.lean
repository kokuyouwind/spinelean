import SpinelSem.RubyM

namespace SpinelSem

/-!
# 一般の定理: 評価器の結果 = 翻訳した Lean のコードの結果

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

/-! ## handleO と catchBrkO の一般の補題 -/

theorem conv_of_handleO {x : Outcome Value} {k kb : Value → St → Outcome Value} (h : Conv (handleO x k kb)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    simp [handleO, Conv] at h
  · exact conv_ok _ _

/-- ブロックの本体の結果と、続き（正常・`next` と `break`）がそれぞれ（fuel 切れでなければ）等しいなら、全体も等しい。 -/
theorem handleO_congr {x x' : Outcome Value} {k k' kb kb' : Value → St → Outcome Value}
    (hx : Conv x → x' = x) (hk : ∀ v s, Conv (k v s) → k' v s = k v s)
    (hkb : ∀ v s, Conv (kb v s) → kb' v s = kb v s)
    (h : Conv (handleO x k kb)) : handleO x' k' kb' = handleO x k kb := by
  rw [hx (conv_of_handleO h)]
  rcases x with ⟨e | v, s⟩
  · cases e <;> simp only [handleO] at h ⊢
    · exact hk _ _ h
    · exact hkb _ _ h
  · exact hk _ _ h

theorem handleO_eventually {x : Outcome Value} {X : Nat → Outcome Value} {k kb : Value → St → Outcome Value}
    {K KB : Nat → Value → St → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x))
    (hk : ∀ v s, Conv (k v s) → Eventually (fun F => K F v s = k v s))
    (hkb : ∀ v s, Conv (kb v s) → Eventually (fun F => KB F v s = kb v s))
    (h : Conv (handleO x k kb)) : Eventually (fun F => handleO (X F) (K F) (KB F) = handleO x k kb) := by
  have hX := hx (conv_of_handleO h)
  rcases x with ⟨e | v, s⟩
  · cases e with
    | next v =>
      simp only [handleO] at h ⊢
      exact (hX.and (hk _ _ h)).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2
    | brk v =>
      simp only [handleO] at h ⊢
      exact (hX.and (hkb _ _ h)).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2
    | _ => exact hX.mono fun F h1 => by rw [h1]; rfl
  · simp only [handleO] at h ⊢
    exact (hX.and (hk _ _ h)).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2

/-! ## catchRetO と noRetO の一般の補題 -/

theorem conv_of_catchRetO {x : Outcome Value} (h : Conv (catchRetO x)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · cases e <;> simp_all [catchRetO, Conv]
  · exact conv_ok _ _

/-- `return` を別の失敗 `f v` にする `retToO`（fuel 切れはそのまま通すので、`f` への前提は要らない）。 -/
theorem conv_of_retToO {f : Value → Error} {x : Outcome Value} (h : Conv (retToO f x)) :
    Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    exact h rfl
  · exact conv_ok _ _

theorem conv_of_retSel {lam : Bool} {env : Env} {a : Nat} {x : Outcome Value}
    (h : Conv ((if lam then catchRetO else retToO (procRetErr env a)) x)) : Conv x := by
  cases lam
  · exact conv_of_retToO h
  · exact conv_of_catchRetO h

/-- 呼び出しの印への proc の `return` を受け止める `catchHomeO`。 -/
theorem conv_of_catchHomeO {k : Nat} {x : Outcome Value} (h : Conv (catchHomeO k x)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    exact h rfl
  · exact conv_ok _ _

/-- メソッドの本体（続き `k`）が（fuel 切れでなければ）等しいなら、呼び出しの印を置いた全体も等しい。 -/
theorem withHomeO_congr {b : Bool} {env : Env} {st : St} {k k' : St → Outcome Value}
    (hk : ∀ s, Conv (k s) → k' s = k s) (h : Conv (withHomeO b env st k)) :
    withHomeO b env st k' = withHomeO b env st k := by
  cases b
  · exact hk _ h
  · simp only [withHomeO] at h ⊢
    rw [hk _ (conv_of_catchHomeO h)]

theorem withHomeO_eventually {b : Bool} {env : Env} {st : St} {k : St → Outcome Value} {K : Nat → St → Outcome Value}
    (hk : ∀ s, Conv (k s) → Eventually (fun F => K F s = k s)) (h : Conv (withHomeO b env st k)) :
    Eventually (fun F => withHomeO b env st (K F) = withHomeO b env st k) := by
  cases b
  · exact hk _ h
  · simp only [withHomeO] at h ⊢
    exact (hk _ (conv_of_catchHomeO h)).mono fun F hF => by rw [hF]

/-- メソッドの呼び出しの結果を戻す `match`（正常ならローカル変数を戻す）が fuel 切れでなければ、中身もそう。 -/
theorem conv_of_restoreMatch {x : Outcome Value} {f : St → St} {g : Error → St → St}
    (h : Conv (match x with
      | (.ok v, st2) => ((.ok v, f st2) : Outcome Value)
      | (.error e, st2) => (.error e, g e st2))) : Conv x := by
  revert h
  rcases x with ⟨e | _, _⟩
  · cases e <;> simp [Conv]
  · intro _; exact conv_ok _ _

/-- 例外で抜けたときに状態を戻す `excO`。 -/
theorem conv_of_excO {f : St → St} {x : Outcome Value} (h : Conv (excO f x)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    exact h rfl
  · exact conv_ok _ _

theorem excO_congr {f : St → St} {x x' : Outcome Value} (hx : Conv x → x' = x) (h : Conv (excO f x)) :
    excO f x' = excO f x := by
  rw [hx (conv_of_excO h)]

theorem excO_eventually {f : St → St} {x : Outcome Value} {X : Nat → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x)) (h : Conv (excO f x)) :
    Eventually (fun F => excO f (X F) = excO f x) :=
  (hx (conv_of_excO h)).mono fun _ hF => by rw [hF]

/-- `&blk` を受け取るメソッドにブロックを書いた呼び出しの `homeO`。 -/
theorem conv_of_homeO {lit : Bool} {pv : Value} {st : St} {x : Outcome Value} (h : Conv (homeO lit pv st x)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    cases lit <;> cases pv <;> exact h rfl
  · exact conv_ok _ _

theorem homeO_congr {lit : Bool} {pv : Value} {st : St} {x x' : Outcome Value} (hx : Conv x → x' = x)
    (h : Conv (homeO lit pv st x)) : homeO lit pv st x' = homeO lit pv st x := by
  rw [hx (conv_of_homeO h)]

theorem homeO_eventually {lit : Bool} {pv : Value} {st : St} {x : Outcome Value} {X : Nat → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x)) (h : Conv (homeO lit pv st x)) :
    Eventually (fun F => homeO lit pv st (X F) = homeO lit pv st x) :=
  (hx (conv_of_homeO h)).mono fun _ hF => by rw [hF]

theorem conv_of_catchBrkO {x : Outcome α} {k : α → St → Outcome Value} (h : Conv (catchBrkO x k)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    simp [catchBrkO, Conv] at h
  · exact conv_ok _ _

theorem catchBrkO_congr {x x' : Outcome α} {k k' : α → St → Outcome Value}
    (hx : Conv x → x' = x) (hk : ∀ a s, Conv (k a s) → k' a s = k a s)
    (h : Conv (catchBrkO x k)) : catchBrkO x' k' = catchBrkO x k := by
  rw [hx (conv_of_catchBrkO h)]
  rcases x with ⟨e | a, s⟩
  · cases e <;> rfl
  · exact hk _ _ h

theorem catchBrkO_eventually {x : Outcome α} {X : Nat → Outcome α} {k : α → St → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x))
    (h : Conv (catchBrkO x k)) : Eventually (fun F => catchBrkO (X F) k = catchBrkO x k) :=
  (hx (conv_of_catchBrkO h)).mono fun F h1 => by rw [h1]

/-! ## if と case の続きの一般の補題 -/

theorem ite_congr' {p : Bool} {x x' y y' : Outcome Value}
    (hx : p = true → Conv x → x' = x) (hy : p = false → Conv y → y' = y) (h : Conv (if p then x else y)) :
    (if p then x' else y') = (if p then x else y) := by
  cases p
  · simp only [Bool.false_eq_true, ite_false] at h ⊢; exact hy rfl h
  · simp only [ite_true] at h ⊢; exact hx rfl h

theorem ite_eventually' {p : Bool} {x y : Outcome Value} {X Y : Nat → Outcome Value}
    (hx : p = true → Conv x → Eventually (fun F => X F = x)) (hy : p = false → Conv y → Eventually (fun F => Y F = y))
    (h : Conv (if p then x else y)) : Eventually (fun F => (if p then X F else Y F) = if p then x else y) := by
  cases p
  · simp only [Bool.false_eq_true, ite_false] at h ⊢; exact hy rfl h
  · simp only [ite_true] at h ⊢; exact hx rfl h

theorem caseO_congr {r : Except Error Nat} {k k' : Nat → St → Outcome Value} {st : St}
    (hk : ∀ i s, Conv (k i s) → k' i s = k i s) (h : Conv (caseO r k st)) : caseO r k' st = caseO r k st := by
  cases r with
  | error e => rfl
  | ok i => exact hk i st h

theorem caseO_eventually {r : Except Error Nat} {k : Nat → St → Outcome Value} {K : Nat → Nat → St → Outcome Value}
    {st : St} (hk : ∀ i s, Conv (k i s) → Eventually (fun F => K F i s = k i s)) (h : Conv (caseO r k st)) :
    Eventually (fun F => caseO r (K F) st = caseO r k st) := by
  cases r with
  | error e => exact Eventually.of fun _ => rfl
  | ok i => exact hk i st h

/-! ## rescueO と ensureO の一般の補題 -/

theorem conv_of_rescueO {mode : IntMode} {arms : List RescueArm} {x : Outcome Value} {k : Nat → St → Outcome Value}
    (h : Conv (rescueO mode arms x k)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    simp [rescueO, Error.procJump, Conv] at h
  · exact conv_ok _ _

theorem rescueO_congr {mode : IntMode} {arms : List RescueArm} {x x' : Outcome Value} {k k' : Nat → St → Outcome Value}
    (hx : Conv x → x' = x) (hk : ∀ i s, Conv (k i s) → k' i s = k i s)
    (h : Conv (rescueO mode arms x k)) : rescueO mode arms x' k' = rescueO mode arms x k := by
  rw [hx (conv_of_rescueO h)]
  rcases x with ⟨e | v, s⟩
  · cases e with
    | exc c m =>
      simp only [rescueO] at h ⊢
      cases hsel : rescueSelect s.heap c arms with
      | none => rfl
      | some p =>
        obtain ⟨i, t⟩ := p
        rw [hsel] at h
        simp only at h ⊢
        cases t with
        | none => exact hk i s h
        | some t => exact bindO_congr (fun _ => rfl) (fun _ s' _ hc => hk i s' hc) h
    | _ => rfl
  · rfl

theorem rescueO_eventually {mode : IntMode} {arms : List RescueArm} {x : Outcome Value} {X : Nat → Outcome Value}
    {k : Nat → St → Outcome Value} {K : Nat → Nat → St → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x)) (hk : ∀ i s, Conv (k i s) → Eventually (fun F => K F i s = k i s))
    (h : Conv (rescueO mode arms x k)) : Eventually (fun F => rescueO mode arms (X F) (K F) = rescueO mode arms x k) := by
  have hX := hx (conv_of_rescueO h)
  rcases x with ⟨e | v, s⟩
  · cases e with
    | exc c m r =>
      cases hsel : rescueSelect s.heap c arms with
      | none => exact hX.mono fun F hF => by rw [hF]; simp only [rescueO, hsel]
      | some p =>
        obtain ⟨i, t⟩ := p
        cases t with
        | none =>
          have h' : Conv (k i s) := by simpa only [rescueO, hsel] using h
          exact (hX.and (hk i s h')).mono fun F ⟨h1, h2⟩ => by
            rw [h1]
            simp only [rescueO, hsel]
            exact h2
        | some t =>
          have h' : Conv (bindO (mtargetO t (.exc c m r) s) (fun _ s' => k i s')) := by
            simpa only [rescueO, hsel] using h
          exact (hX.and (bindO_eventually (fun _ => Eventually.of fun _ => rfl) (fun _ s' _ hc => hk i s' hc) h')).mono
            fun F ⟨h1, h2⟩ => by
              rw [h1]
              simp only [rescueO, hsel]
              exact h2
    | _ => exact hX.mono fun F hF => by rw [hF]; rfl
  · exact hX.mono fun F hF => by rw [hF]; rfl

/-! ## retryO と rescueExO の一般の補題 -/

theorem conv_of_retryO {y : Outcome Value} {k : St → Outcome Value} (h : Conv (retryO y k)) : Conv y := by
  rcases y with ⟨e | v, s⟩
  · cases e <;> simp_all [retryO, Conv]
  · exact conv_ok _ _

theorem retryO_congr {y y' : Outcome Value} {k k' : St → Outcome Value}
    (hy : Conv y → y' = y) (hk : ∀ s, Conv (k s) → k' s = k s) (h : Conv (retryO y k)) : retryO y' k' = retryO y k := by
  rw [hy (conv_of_retryO h)]
  rcases y with ⟨e | v, s⟩
  · cases e with
    | retry => exact hk s h
    | _ => rfl
  · rfl

theorem retryO_eventually {y : Outcome Value} {Y : Nat → Outcome Value} {k : St → Outcome Value} {K : Nat → St → Outcome Value}
    (hy : Conv y → Eventually (fun F => Y F = y)) (hk : ∀ s, Conv (k s) → Eventually (fun F => K F s = k s))
    (h : Conv (retryO y k)) : Eventually (fun F => retryO (Y F) (K F) = retryO y k) := by
  have hY := hy (conv_of_retryO h)
  rcases y with ⟨e | v, s⟩
  · cases e with
    | retry => exact (hY.and (hk s h)).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2
    | _ => exact hY.mono fun F hF => by rw [hF]; rfl
  · exact hY.mono fun F hF => by rw [hF]; rfl

theorem conv_of_rescueExO {mode : IntMode} {arms : List RescueArm} {x : Outcome Value} {k : Nat → St → Outcome Value}
    {ke : Value → St → Outcome Value} {kr : St → Outcome Value}
    (h : Conv (rescueExO mode arms x k ke kr)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · exact conv_of_rescueO (mode := mode) (k := fun i s' => retryO (k i s') kr) h
  · exact conv_ok _ _

theorem rescueExO_congr {mode : IntMode} {arms : List RescueArm} {x x' : Outcome Value} {k k' : Nat → St → Outcome Value}
    {ke ke' : Value → St → Outcome Value} {kr kr' : St → Outcome Value}
    (hx : Conv x → x' = x) (hk : ∀ i s, Conv (k i s) → k' i s = k i s)
    (hke : ∀ v s, Conv (ke v s) → ke' v s = ke v s) (hkr : ∀ s, Conv (kr s) → kr' s = kr s)
    (h : Conv (rescueExO mode arms x k ke kr)) : rescueExO mode arms x' k' ke' kr' = rescueExO mode arms x k ke kr := by
  rw [hx (conv_of_rescueExO h)]
  rcases x with ⟨e | v, s⟩
  · simp only [rescueExO] at h ⊢
    exact rescueO_congr (fun _ => rfl) (fun i s' hc => retryO_congr (hk i s') hkr hc) h
  · exact hke v s h

theorem rescueExO_eventually {mode : IntMode} {arms : List RescueArm} {x : Outcome Value} {X : Nat → Outcome Value}
    {k : Nat → St → Outcome Value} {K : Nat → Nat → St → Outcome Value}
    {ke : Value → St → Outcome Value} {KE : Nat → Value → St → Outcome Value}
    {kr : St → Outcome Value} {KR : Nat → St → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x)) (hk : ∀ i s, Conv (k i s) → Eventually (fun F => K F i s = k i s))
    (hke : ∀ v s, Conv (ke v s) → Eventually (fun F => KE F v s = ke v s))
    (hkr : ∀ s, Conv (kr s) → Eventually (fun F => KR F s = kr s))
    (h : Conv (rescueExO mode arms x k ke kr)) :
    Eventually (fun F => rescueExO mode arms (X F) (K F) (KE F) (KR F) = rescueExO mode arms x k ke kr) := by
  have hX := hx (conv_of_rescueExO h)
  rcases x with ⟨e | v, s⟩
  · simp only [rescueExO] at h
    have hR := rescueO_eventually (X := fun _ => (.error e, s)) (fun _ => Eventually.of fun _ => rfl)
      (fun i s' hc => retryO_eventually (hk i s') hkr hc) h
    exact (hX.and hR).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2
  · exact (hX.and (hke v s h)).mono fun F ⟨h1, h2⟩ => by rw [h1]; exact h2

theorem conv_of_ensureO {x : Outcome Value} {k : St → Outcome Value} (h : Conv (ensureO x k)) : Conv x := by
  rcases x with ⟨e | v, s⟩
  · intro he
    cases he
    exact h rfl
  · exact conv_ok _ _

theorem ensureO_congr {x x' : Outcome Value} {k k' : St → Outcome Value}
    (hx : Conv x → x' = x) (hk : ∀ s, Conv (k s) → k' s = k s)
    (h : Conv (ensureO x k)) : ensureO x' k' = ensureO x k := by
  rw [hx (conv_of_ensureO h)]
  rcases x with ⟨e | v, s⟩
  · simp only [ensureO] at h ⊢
    cases he : e.stops
    · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
      exact bindO_congr (hk s) (fun _ _ _ _ => rfl) h
    · rfl
  · exact bindO_congr (hk s) (fun _ _ _ _ => rfl) h

theorem ensureO_eventually {x : Outcome Value} {X : Nat → Outcome Value} {k : St → Outcome Value}
    {K : Nat → St → Outcome Value}
    (hx : Conv x → Eventually (fun F => X F = x)) (hk : ∀ s, Conv (k s) → Eventually (fun F => K F s = k s))
    (h : Conv (ensureO x k)) : Eventually (fun F => ensureO (X F) (K F) = ensureO x k) := by
  have hX := hx (conv_of_ensureO h)
  rcases x with ⟨e | v, s⟩
  · cases he : e.stops
    · have h' : Conv (bindO (k s) (fun _ s' => ((.error e, s') : Outcome Value))) := by
        simpa only [ensureO, he, Bool.false_eq_true, ite_false] using h
      exact (hX.and (bindO_eventually (k := fun _ s' => ((.error e, s') : Outcome Value)) (K := fun _ _ s' => (.error e, s'))
        (hk s) (fun _ _ _ _ => Eventually.of fun _ => rfl) h')).mono
        fun F ⟨h1, h2⟩ => by rw [h1]; simp only [ensureO, he, Bool.false_eq_true, ite_false]; exact h2
    · exact hX.mono fun F hF => by rw [hF]; simp only [ensureO, he, ite_true]
  · exact (hX.and (bindO_eventually (k := fun _ s' => ((.ok v, s') : Outcome Value)) (K := fun _ _ s' => (.ok v, s'))
      (hk s) (fun _ _ _ _ => Eventually.of fun _ => rfl) h)).mono
      fun F ⟨h1, h2⟩ => by rw [h1]; exact h2

/-! ## 評価器を bindO の形に書き直す -/

section Shape
variable {mode : IntMode} {ms : Methods} {F : Nat} {st : St} {bk : Option Blk}

theorem eval_assign (x : String) (e : Expr) :
    eval mode ms (F + 1) (.assign x e) st bk =
      bindO (eval mode ms F e st bk) (fun v st' => (.ok v, { st' with env := st'.env.set x v })) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_neg (e : Expr) :
    eval mode ms (F + 1) (.neg e) st bk = bindO (eval mode ms F e st bk) (fun v st' => negO mode v st') := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_binop (op : BinOp) (a b : Expr) :
    eval mode ms (F + 1) (.binop op a b) st bk =
      bindO (eval mode ms F a st bk) (fun va st1 =>
        bindO (eval mode ms F b st1 bk) (fun vb st2 => binopO mode op va vb st2)) := by
  simp only [eval]
  rcases eval mode ms F a st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases eval mode ms F b st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_opCall (op : BinOp) (a b : Expr) :
    eval mode ms (F + 1) (.opCall op a b) st bk =
      bindO (eval mode ms F a st bk) (fun va st1 =>
        bindO (eval mode ms F b st1 bk) (fun vb st2 =>
          binopD mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms F m.body s' bk) g ws s) op va vb st2)) := by
  simp only [eval]
  rcases eval mode ms F a st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases eval mode ms F b st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_range (a b : Expr) (x : Bool) :
    eval mode ms (F + 1) (.range a b x) st bk =
      bindO (eval mode ms F a st bk) (fun va st1 =>
        bindO (eval mode ms F b st1 bk) (fun vb st2 => liftE st2 (evalRange x va vb))) := by
  simp only [eval]
  rcases eval mode ms F a st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases eval mode ms F b st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_ite (c t e : Expr) :
    eval mode ms (F + 1) (.ite c t e) st bk =
      bindO (eval mode ms F c st bk) (fun vc st1 => eval mode ms F (if vc.truthy then t else e) st1 bk) := by
  simp only [eval]; rcases eval mode ms F c st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_seq (a b : Expr) :
    eval mode ms (F + 1) (.seq a b) st bk = bindO (eval mode ms F a st bk) (fun _ st1 => eval mode ms F b st1 bk) := by
  simp only [eval]; rcases eval mode ms F a st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_call (f : String) (args : List Expr) :
    eval mode ms (F + 1) (.call f args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 => invokeO mode ms (fun m s => eval mode ms F m.body s bk) f vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_puts (args : List Expr) :
    eval mode ms (F + 1) (.puts args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 => puts vs { mode, fuel := 0 } st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_pOut (args : List Expr) :
    eval mode ms (F + 1) (.pOut args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 =>
        pD (fun g ws s => invokeO mode ms (fun m s' => eval mode ms F m.body s' bk) g ws s) vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_printOut (args : List Expr) :
    eval mode ms (F + 1) (.printOut args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 => printM vs { mode, fuel := 0 } st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_while (c b : Expr) :
    eval mode ms (F + 1) (.whileLoop c b) st bk =
      bindO (eval mode ms F c st bk) (fun vc st1 =>
        if vc.truthy then
          handleO (eval mode ms F b st1 bk) (fun _ st2 => eval mode ms F (.whileLoop c b) st2 bk) (fun v st2 => (.ok v, st2))
        else (.ok .nil, st1)) := by
  simp only [eval]
  rcases eval mode ms F c st bk with ⟨_ | vc, st1⟩
  · rfl
  · simp only [bindO_ok]
    split
    · rcases eval mode ms F b st1 bk with ⟨e | _, _⟩
      · cases e <;> rfl
      · rfl
    · rfl

theorem eval_doWhile (b c : Expr) :
    eval mode ms (F + 1) (.doWhile b c) st bk =
      handleO (eval mode ms F b st bk) (fun _ st1 => eval mode ms F (.whileLoop c b) st1 bk) (fun v st1 => (.ok v, st1)) := by
  simp only [eval]
  rcases eval mode ms F b st bk with ⟨e | _, _⟩
  · cases e <;> rfl
  · rfl

theorem eval_interp (parts : List Expr) :
    eval mode ms (F + 1) (.interp parts) st bk =
      bindO (evalArgs mode ms F parts st bk) (fun vs st1 => interp vs { mode, fuel := 0 } st1) := by
  simp only [eval]; rcases evalArgs mode ms F parts st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_send (r : Expr) (f : String) (args : List Expr) :
    eval mode ms (F + 1) (.send r f args) st bk =
      bindO (eval mode ms F r st bk) (fun v st1 =>
        bindO (evalArgs mode ms F args st1 bk) (fun vs st2 =>
          dispatchO mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms F m.body s' bk) g ws s) v f vs st2)) := by
  simp only [eval]
  rcases eval mode ms F r st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F args st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_ivarSet (x : String) (e : Expr) :
    eval mode ms (F + 1) (.ivarSet x e) st bk = bindO (eval mode ms F e st bk) (fun v st' => ivarSetO st' x v) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_constSet (x : String) (e : Expr) :
    eval mode ms (F + 1) (.constSet x e) st bk = bindO (eval mode ms F e st bk) (fun v st' => constSetO st' x v) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_masgn (ts : List MTarget) (args : List Expr) :
    eval mode ms (F + 1) (.masgn ts args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 => masgnO ts vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_new (cls : String) (args : List Expr) :
    eval mode ms (F + 1) (.new cls args) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 =>
        invokeO mode ms (fun m s => eval mode ms F m.body s bk) (ctorName cls) (.obj cls [] :: vs) st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_arr (es : List Expr) :
    eval mode ms (F + 1) (.arr es) st bk = bindO (evalArgs mode ms F es st bk) (fun vs st1 => allocO "Array" (.arr vs) st1) := by
  simp only [eval]; rcases evalArgs mode ms F es st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_hash (es : List Expr) :
    eval mode ms (F + 1) (.hash es) st bk = bindO (evalArgs mode ms F es st bk) (fun vs st1 => hashLitO vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F es st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_sendBlock (r : Expr) (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    eval mode ms (F + 1) (.sendBlock r f args ps ls body) st bk =
      bindO (eval mode ms F r st bk) (fun v st1 =>
        bindO (evalArgs mode ms F args st1 bk) (fun vs st2 =>
          blockDispatchO mode
            (fun g ws s => invokeO mode ms
              (fun m s' => eval mode ms F m.body s' (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' bk)))) g ws s)
            (blockO ps ls (fun s => eval mode ms F body s bk)) F v (pairBlockName ps v f) vs st2)) := by
  simp only [eval]
  rcases eval mode ms F r st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F args st1 bk with ⟨_ | _, _⟩
    · rfl
    · exact withPairName_eq ps _ f _

theorem eval_yield (args : List Expr) :
    eval mode ms (F + 1) (.yield args) st bk = bindO (evalArgs mode ms F args st bk) (fun vs st1 => yieldO bk vs st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_next (e : Expr) :
    eval mode ms (F + 1) (.next e) st bk = bindO (eval mode ms F e st bk) (fun v st' => (.error (.next v), st')) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_brk (e : Expr) :
    eval mode ms (F + 1) (.brk e) st bk = bindO (eval mode ms F e st bk) (fun v st' => (.error (.brk v), st')) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_ret (e : Expr) :
    eval mode ms (F + 1) (.ret e) st bk = bindO (eval mode ms F e st bk) (fun v st' => (.error (.ret v), st')) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_callBlock (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    eval mode ms (F + 1) (.callBlock f args ps ls body) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 =>
        callBlockO (invokeO mode ms
          (fun m s' => eval mode ms F m.body s' (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' bk))))
          (blockName f) vs) st1) := by
  simp only [eval]; rcases evalArgs mode ms F args st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_cassign (x : String) (e : Expr) :
    eval mode ms (F + 1) (.cassign x e) st bk = bindO (eval mode ms F e st bk) (fun v st' => cassignO st' x v) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_callProc (f : String) (args : List Expr) (pe : Expr) :
    eval mode ms (F + 1) (.callProc f args pe) st bk =
      bindO (evalArgs mode ms F args st bk) (fun vs st1 =>
        bindO (eval mode ms F pe st1 bk) (fun pv st2 =>
          homeO pe.isBlockLit pv st2 (invokeO mode ms (fun m s => eval mode ms F m.body s bk) (procArgName f) (pv :: vs) st2))) := by
  simp only [eval]
  rcases evalArgs mode ms F args st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases eval mode ms F pe st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_sendProc (r : Expr) (f : String) (args : List Expr) (pe : Expr) :
    eval mode ms (F + 1) (.sendProc r f args pe) st bk =
      bindO (eval mode ms F r st bk) (fun v st1 =>
        bindO (evalArgs mode ms F args st1 bk) (fun vs st2 =>
          bindO (eval mode ms F pe st2 bk) (fun pv st3 =>
            homeO pe.isBlockLit pv st3
              (procDispatchO (fun g ws s => invokeO mode ms (fun m s' => eval mode ms F m.body s' bk) g ws s) v f vs pv st3)))) := by
  simp only [eval]
  rcases eval mode ms F r st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]
    rcases evalArgs mode ms F args st1 bk with ⟨_ | _, st2⟩
    · rfl
    · simp only [bindO_ok]; rcases eval mode ms F pe st2 bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_andOp (a b : Expr) :
    eval mode ms (F + 1) (.andOp a b) st bk =
      bindO (eval mode ms F a st bk) (fun va st1 => if va.truthy then eval mode ms F b st1 bk else (.ok va, st1)) := by
  simp only [eval]; rcases eval mode ms F a st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_orOp (a b : Expr) :
    eval mode ms (F + 1) (.orOp a b) st bk =
      bindO (eval mode ms F a st bk) (fun va st1 => if va.truthy then (.ok va, st1) else eval mode ms F b st1 bk) := by
  simp only [eval]; rcases eval mode ms F a st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_notOp (e : Expr) :
    eval mode ms (F + 1) (.notOp e) st bk =
      bindO (eval mode ms F e st bk) (fun v st1 => (.ok (.bool !v.truthy), st1)) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_caseWhen (sub : Expr) (arms : List (List CasePat)) (bodies : List Expr) :
    eval mode ms (F + 1) (.caseWhen sub arms bodies) st bk =
      bindO (eval mode ms F sub st bk) (fun v st1 =>
        caseO (caseSelect mode v arms) (fun i s => eval mode ms F (pickBody bodies i) s bk) st1) := by
  simp only [eval]; rcases eval mode ms F sub st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_isA (e : Expr) (cls : String) :
    eval mode ms (F + 1) (.isA e cls) st bk = bindO (eval mode ms F e st bk) (fun v st1 => (.ok (.bool (isAVH st1.heap v cls)), st1)) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_raiseC (cls : String) (e : Expr) :
    eval mode ms (F + 1) (.raiseC cls e) st bk = bindO (eval mode ms F e st bk) (fun v st1 => liftE st1 (raiseCE cls v)) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_raiseV (e : Expr) :
    eval mode ms (F + 1) (.raiseV e) st bk = bindO (eval mode ms F e st bk) (fun v st1 => liftE st1 (raiseVE v)) := by
  simp only [eval]; rcases eval mode ms F e st bk with ⟨_ | _, _⟩ <;> rfl

theorem eval_rescue (body : Expr) (arms : List RescueArm) (hs : List Expr) :
    eval mode ms (F + 1) (.rescue body arms hs) st bk =
      rescueO mode arms (eval mode ms F body st bk) (fun i s => eval mode ms F (pickBody hs i) s bk) := by
  simp only [eval]

theorem eval_ensure (body e : Expr) :
    eval mode ms (F + 1) (.ensure body e) st bk = ensureO (eval mode ms F body st bk) (fun s => eval mode ms F e s bk) := by
  simp only [eval]

theorem eval_rescueEx (body : Expr) (arms : List RescueArm) (hs : List Expr) (els : Expr) (he : Bool) :
    eval mode ms (F + 1) (.rescueEx body arms hs els he) st bk =
      rescueExO mode arms (eval mode ms F body st bk) (fun i s => eval mode ms F (pickBody hs i) s bk)
        (fun v s => if he then eval mode ms F els s bk else (.ok v, s))
        (fun s => eval mode ms F (.rescueEx body arms hs els he) s bk) := by
  simp only [eval]

theorem eval_retry : eval mode ms (F + 1) .retry st bk = (.error .retry, st) := by
  simp only [eval]

theorem evalArgs_cons (a : Expr) (as : List Expr) :
    evalArgs mode ms (F + 1) (a :: as) st bk =
      bindO (eval mode ms F a st bk) (fun v st1 =>
        bindO (evalArgs mode ms F as st1 bk) (fun vs st2 => (.ok (v :: vs), st2))) := by
  simp only [evalArgs]
  rcases eval mode ms F a st bk with ⟨_ | _, st1⟩
  · rfl
  · simp only [bindO_ok]; rcases evalArgs mode ms F as st1 bk with ⟨_ | _, _⟩ <;> rfl

theorem runTop_expr (e : Expr) (rest : Program) :
    runTop mode F ms (.expr e :: rest) st = bindO (eval mode ms F e st) (fun _ st1 => runTop mode F ms rest st1) := by
  simp only [runTop]; rcases eval mode ms F e st with ⟨_ | _, _⟩ <;> rfl

end Shape

/-! ## invokeO と whileLoop の補題 -/

theorem invokeBlockN_congr {run run' : MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeBlockN run m vs st)) :
    invokeBlockN run' m vs st = invokeBlockN run m vs st := by
  unfold invokeBlockN at h ⊢
  by_cases hl : m.params.length = vs.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    rw [withHomeO_congr (fun s hs => by rw [hr m s (conv_of_catchRetO hs)]) hc]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk vs.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      rw [withHomeO_congr (fun s hs => by rw [hr _ s (conv_of_catchRetO hs)]) hc]
    · simp only [ho, Bool.false_eq_true, ite_false]

theorem invokeBlockN_eventually {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s)) (h : Conv (invokeBlockN run m vs st)) :
    Eventually (fun F => invokeBlockN (R F) m vs st = invokeBlockN run m vs st) := by
  unfold invokeBlockN at h ⊢
  by_cases hl : m.params.length = vs.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    exact (withHomeO_eventually (K := fun F s => catchRetO (R F m s))
      (fun s hs => (hr m s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
      fun F hF => by rw [hF]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk vs.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      exact (withHomeO_eventually (K := fun F s => catchRetO (R F (m.withDefaults vs.length) s))
        (fun s hs => (hr _ s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
        fun F hF => by rw [hF]
    · exact Eventually.of fun _ => by simp only [ho, Bool.false_eq_true, ite_false]

/-- `invokeBlockO` は、可変長引数を配列にまとめてから `invokeBlockN` を呼ぶ。 -/
theorem invokeBlockO_eq (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (g : String) (vs : List Value)
    (st : St) : invokeBlockO mode ms run g vs st =
      match ms.find? g with
      | none => (.error (missingMethod mode g), st)
      | some m =>
        match m.rest with
        | none => invokeBlockN run m vs st
        | some r =>
          if m.params.length ≤ vs.length then
            invokeBlockN run (m.restDef r) (vs.take m.params.length ++ [.ref "Array" st.heap.length])
              { st with heap := st.heap ++ [.arr (vs.drop m.params.length)] }
          else invokeBlockN run (m.restDef r) vs st := by
  unfold invokeBlockO
  cases ms.find? g with
  | none => rfl
  | some m => cases hrs : m.rest <;> simp only [hrs] <;> rfl

theorem invokeBlockO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {g : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeBlockO mode ms run g vs st)) :
    invokeBlockO mode ms run' g vs st = invokeBlockO mode ms run g vs st := by
  simp only [invokeBlockO_eq] at h ⊢
  split at h
  · rfl
  · split at h
    · exact invokeBlockN_congr hr h
    · split at h <;> rename_i hl <;> simp only [hl, ite_true, ite_false] <;> exact invokeBlockN_congr hr h

theorem invokeBlockO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {g : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeBlockO mode ms run g vs st)) :
    Eventually (fun F => invokeBlockO mode ms (R F) g vs st = invokeBlockO mode ms run g vs st) := by
  simp only [invokeBlockO_eq] at h ⊢
  split at h
  · exact Eventually.of fun _ => rfl
  · split at h
    · exact invokeBlockN_eventually hr h
    · split at h <;> rename_i hl <;> simp only [hl, ite_true, ite_false] <;> exact invokeBlockN_eventually hr h

  /-! ### Proc の呼び出し -/

theorem procSendO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {a : Nat} {f : String} {vs : List Value}
    {st : St} (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (procSendO mode inv a f vs st)) :
    procSendO mode inv' a f vs st = procSendO mode inv a f vs st := by
  unfold procSendO at h ⊢
  by_cases hc : procCallAlias f = true
  · rw [if_pos hc] at h; rw [if_pos hc, if_pos hc]; exact hi _ _ _ h
  · rw [if_neg hc] at h; rw [if_neg hc, if_neg hc]
    split at h <;> first
      | exact hi _ _ _ h
      | rfl
      | (rename_i b; revert h
         cases arrGet st.heap b with
         | none => intro _; rfl
         | some ws => intro h; exact hi _ _ _ h)

theorem procSendO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {a : Nat} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (procSendO mode inv a f vs st)) :
    Eventually (fun F => procSendO mode (I F) a f vs st = procSendO mode inv a f vs st) := by
  unfold procSendO at h ⊢
  by_cases hc : procCallAlias f = true
  · rw [if_pos hc] at h; exact (hi _ _ _ h).mono fun F hF => by rw [if_pos hc, if_pos hc, hF]
  · rw [if_neg hc] at h; simp only [if_neg hc]
    split at h <;> first
      | exact hi _ _ _ h
      | exact Eventually.of fun _ => rfl
      | (rename_i b; revert h
         cases arrGet st.heap b with
         | none => intro _; exact Eventually.of fun _ => rfl
         | some ws => intro h; exact hi _ _ _ h)

theorem procBodyO_congr {run run' : MethodDef → St → Outcome Value} {body : Expr} {env : Env} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (procBodyO run body env st)) :
    procBodyO run' body env st = procBodyO run body env st := by
  unfold procBodyO at h ⊢
  rw [hr _ _ (conv_of_restoreMatch h)]

theorem procBodyO_eventually {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {body : Expr} {env : Env} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s)) (h : Conv (procBodyO run body env st)) :
    Eventually (fun F => procBodyO (R F) body env st = procBodyO run body env st) := by
  unfold procBodyO at h ⊢
  exact (hr _ _ (conv_of_restoreMatch h)).mono fun F hF => by rw [hF]

theorem procApplyO_congr {mode : IntMode} {run run' : MethodDef → St → Outcome Value} {a : Nat} {lam : Bool}
    {ps : List String} {body : Expr} {env : Env} {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (procApplyO mode run a lam ps body env ws st)) :
    procApplyO mode run' a lam ps body env ws st = procApplyO mode run a lam ps body env ws st := by
  unfold procApplyO at h ⊢
  split
  · rfl
  · rename_i hl
    simp only [hl] at h
    split
    · rfl
    · rename_i hs
      simp only [hs] at h
      exact excO_congr (fun h => handleO_congr
        (fun hc => withHomeO_congr (fun s hs' => by rw [hr _ _ (conv_of_retSel hs')]) hc)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) h) h

theorem procApplyO_eventually {mode : IntMode} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {a : Nat} {lam : Bool} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (procApplyO mode run a lam ps body env ws st)) :
    Eventually (fun F => procApplyO mode (R F) a lam ps body env ws st = procApplyO mode run a lam ps body env ws st) := by
  unfold procApplyO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hl
    simp only [hl] at h
    split
    · exact Eventually.of fun _ => rfl
    · rename_i hs
      simp only [hs] at h
      exact excO_eventually (fun h => handleO_eventually
        (X := fun F' => withHomeO (lam && body.hasProcRet) _ st
          (fun s => (if lam then catchRetO else retToO (procRetErr env a)) (R F' _ s)))
        (fun hc => withHomeO_eventually (K := fun F' s => (if lam then catchRetO else retToO (procRetErr env a)) (R F' _ s))
          (fun s hs' => (hr _ _ (conv_of_retSel hs')).mono fun F' hF => by simp only [hF]) hc)
        (fun _ _ _ => Eventually.of fun _ => rfl) (fun _ _ _ => Eventually.of fun _ => rfl) h) h

theorem invokeDefN_congr {run run' : MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeDefN run m vs st)) :
    invokeDefN run' m vs st = invokeDefN run m vs st := by
  unfold invokeDefN at h ⊢
  by_cases hl : m.params.length = vs.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet (m.params.zip vs) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    rw [withHomeO_congr (fun s hs => by rw [hr m s (conv_of_catchRetO hs)]) hc]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk vs.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      rw [withHomeO_congr (fun s hs => by rw [hr _ s (conv_of_catchRetO hs)]) hc]
    · simp only [ho, Bool.false_eq_true, ite_false]

theorem invokeDefN_eventually {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeDefN run m vs st)) :
    Eventually (fun F => invokeDefN (R F) m vs st = invokeDefN run m vs st) := by
  unfold invokeDefN at h ⊢
  by_cases hl : m.params.length = vs.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet (m.params.zip vs) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    exact (withHomeO_eventually (K := fun F s => catchRetO (R F m s))
      (fun s hs => (hr m s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
      fun F hF => by rw [hF]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk vs.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      exact (withHomeO_eventually (K := fun F s => catchRetO (R F (m.withDefaults vs.length) s))
        (fun s hs => (hr _ s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
        fun F hF => by rw [hF]
    · exact Eventually.of fun _ => by simp only [ho, Bool.false_eq_true, ite_false]

/-- `invokeDefO` を、可変長引数のないメソッドの呼び出し `invokeDefN` で書いた形。 -/
theorem invokeDefO_eq (run : MethodDef → St → Outcome Value) (m : MethodDef) (vs : List Value) (st : St) :
    invokeDefO run m vs st = match m.rest with
      | none => invokeDefN run m vs st
      | some r =>
        if m.params.length ≤ vs.length then
          invokeDefN run (m.restDef r) (vs.take m.params.length ++ [.ref "Array" st.heap.length])
            { st with heap := st.heap ++ [.arr (vs.drop m.params.length)] }
        else invokeDefN run (m.restDef r) vs st := by
  unfold invokeDefO invokeDefN
  cases m.rest <;> rfl

theorem invokeDefO_congr {run run' : MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeDefO run m vs st)) :
    invokeDefO run' m vs st = invokeDefO run m vs st := by
  simp only [invokeDefO_eq] at h ⊢
  cases hrs : m.rest with
  | none => simp only [hrs] at h ⊢; exact invokeDefN_congr hr h
  | some r =>
    simp only [hrs] at h ⊢
    by_cases hle : m.params.length ≤ vs.length
    · simp only [hle, ↓reduceIte] at h ⊢
      exact invokeDefN_congr hr h
    · simp only [hle, ↓reduceIte] at h ⊢
      exact invokeDefN_congr hr h

theorem invokeDefO_eventually {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {m : MethodDef} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeDefO run m vs st)) :
    Eventually (fun F => invokeDefO (R F) m vs st = invokeDefO run m vs st) := by
  simp only [invokeDefO_eq] at h ⊢
  cases hrs : m.rest with
  | none => simp only [hrs] at h ⊢; exact invokeDefN_eventually hr h
  | some r =>
    simp only [hrs] at h ⊢
    by_cases hle : m.params.length ≤ vs.length
    · simp only [hle, ↓reduceIte] at h ⊢
      exact invokeDefN_eventually hr h
    · simp only [hle, ↓reduceIte] at h ⊢
      exact invokeDefN_eventually hr h

theorem procCallO_congr {mode : IntMode} {run run' : MethodDef → St → Outcome Value} {a : Nat} {lam : Bool}
    {ps : List String} {body : Expr} {env : Env} {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (procCallO mode run a lam ps body env ws st)) :
    procCallO mode run' a lam ps body env ws st = procCallO mode run a lam ps body env ws st := by
  unfold procCallO at h ⊢
  split at h
  · exact procApplyO_congr hr h
  · split at h
    · rename_i hp; simp only [hp, ite_true]
      split at h
      · rename_i he; simp only [he, ite_true]
      · rename_i he; simp only [he, Bool.false_eq_true, ite_false]; exact procBodyO_congr hr h
    · rename_i hp; simp only [hp, ite_false]; exact procApplyO_congr hr h

theorem procCallO_eventually {mode : IntMode} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {a : Nat} {lam : Bool} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (procCallO mode run a lam ps body env ws st)) :
    Eventually (fun F => procCallO mode (R F) a lam ps body env ws st = procCallO mode run a lam ps body env ws st) := by
  unfold procCallO at h ⊢
  split at h
  · exact procApplyO_eventually hr h
  · split at h
    · rename_i hp; simp only [hp, ite_true]
      split at h
      · rename_i he; exact Eventually.of fun _ => by simp only [he, ite_true]
      · rename_i he; simp only [he, Bool.false_eq_true, ite_false]; exact procBodyO_eventually hr h
    · rename_i hp; simp only [hp, ite_false]; exact procApplyO_eventually hr h

theorem invokeYieldProcO_congr {ms : Methods} {run run' : MethodDef → St → Outcome Value} {g : String} {m : MethodDef} {pv : Value}
    {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeYieldProcO ms run g m pv ws st)) :
    invokeYieldProcO ms run' g m pv ws st = invokeYieldProcO ms run g m pv ws st := by
  unfold invokeYieldProcO at h ⊢
  repeat' split at h
  all_goals first
    | rfl
    | (rename_i hp; simp only [hp, ite_true]; exact invokeDefO_congr hr h)
    | (simp only [*, ite_false, ite_true, Bool.false_eq_true, not_false_eq_true]; done)
    | (simp only [*, ite_false, ite_true, Bool.false_eq_true, not_false_eq_true]; exact invokeDefO_congr hr h)

theorem invokeYieldProcO_eventually {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {g : String} {m : MethodDef} {pv : Value} {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeYieldProcO ms run g m pv ws st)) :
    Eventually (fun F => invokeYieldProcO ms (R F) g m pv ws st = invokeYieldProcO ms run g m pv ws st) := by
  unfold invokeYieldProcO at h ⊢
  repeat' split at h
  all_goals first
    | exact Eventually.of fun _ => rfl
    | (rename_i hp; simp only [hp, ite_true]; exact invokeDefO_eventually hr h)
    | (simp only [*, ite_false, ite_true, Bool.false_eq_true, not_false_eq_true]; exact invokeDefO_eventually hr h)
    | (exact Eventually.of fun _ => by simp only [*, ite_false, ite_true, Bool.false_eq_true, not_false_eq_true])

theorem invokeProcO_congr {mode : IntMode} {run run' : MethodDef → St → Outcome Value} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeProcO mode run vs st)) :
    invokeProcO mode run' vs st = invokeProcO mode run vs st := by
  unfold invokeProcO at h ⊢
  split at h
  · split at h
    · exact procCallO_congr hr h
    · exact procBodyO_congr hr h
    · split at h
      · rename_i hl; simp only [hl, ite_true]
      · rename_i hl; simp only [hl, ite_false]; exact procBodyO_congr hr h
    · rfl
  · split at h
    · exact procCallO_congr hr h
    all_goals rfl
  · rfl

theorem invokeProcO_eventually {mode : IntMode} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s)) (h : Conv (invokeProcO mode run vs st)) :
    Eventually (fun F => invokeProcO mode (R F) vs st = invokeProcO mode run vs st) := by
  unfold invokeProcO at h ⊢
  split at h
  · split at h
    · exact procCallO_eventually hr h
    · exact procBodyO_eventually hr h
    · split at h
      · rename_i hl; exact Eventually.of fun _ => by simp only [hl, ite_true]
      · rename_i hl; simp only [hl, ite_false]; exact procBodyO_eventually hr h
    · exact Eventually.of fun _ => rfl
  · split at h
    · exact procCallO_eventually hr h
    all_goals exact Eventually.of fun _ => rfl
  · exact Eventually.of fun _ => rfl

theorem invokeProcArgN_congr {run run' : MethodDef → St → Outcome Value} {m : MethodDef} {b : String} {pv : Value}
    {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeProcArgN run m b pv ws st)) :
    invokeProcArgN run' m b pv ws st = invokeProcArgN run m b pv ws st := by
  unfold invokeProcArgN at h ⊢
  by_cases hl : m.params.length = ws.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet ((b, pv) :: m.params.zip ws) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    rw [withHomeO_congr (fun s hs => by rw [hr m s (conv_of_catchRetO hs)]) hc]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk ws.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      rw [withHomeO_congr (fun s hs => by rw [hr _ s (conv_of_catchRetO hs)]) hc]
    · simp only [ho, Bool.false_eq_true, ite_false]

theorem invokeProcArgN_eventually {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {m : MethodDef} {b : String} {pv : Value} {ws : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s)) (h : Conv (invokeProcArgN run m b pv ws st)) :
    Eventually (fun F => invokeProcArgN (R F) m b pv ws st = invokeProcArgN run m b pv ws st) := by
  unfold invokeProcArgN at h ⊢
  by_cases hl : m.params.length = ws.length
  · simp only [hl, ite_true] at h ⊢
    have hc : Conv (withHomeO m.body.hasProcRet ((b, pv) :: m.params.zip ws) st (fun s => catchRetO (run m s))) :=
      conv_of_restoreMatch h
    exact (withHomeO_eventually (K := fun F s => catchRetO (R F m s))
      (fun s hs => (hr m s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
      fun F hF => by rw [hF]
  · simp only [hl, ite_false] at h ⊢
    by_cases ho : m.optOk ws.length = true
    · simp only [ho, ite_true] at h ⊢
      have hc := conv_of_restoreMatch h
      exact (withHomeO_eventually (K := fun F s => catchRetO (R F (m.withDefaults ws.length) s))
        (fun s hs => (hr _ s (conv_of_catchRetO hs)).mono fun F hF => by simp only [hF]) hc).mono
        fun F hF => by rw [hF]
    · exact Eventually.of fun _ => by simp only [ho, Bool.false_eq_true, ite_false]

/-- `invokeProcArgRefO` は、可変長引数を配列にまとめてから `invokeProcArgN` を呼ぶ。 -/
theorem invokeProcArgRefO_eq (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (g : String) (pv : Value)
    (ws : List Value) (st : St) : invokeProcArgRefO mode ms run g (pv :: ws) st =
      match ms.find? g with
      | none => (.error (missingMethod mode g), st)
      | some m =>
        match m.blockParam with
        | none => invokeYieldProcO ms run g m pv ws st
        | some b =>
          if procArgOk pv then
            match m.rest with
            | none => invokeProcArgN run m b pv ws st
            | some r =>
              if m.params.length ≤ ws.length then
                invokeProcArgN run (m.restDef r) b pv (ws.take m.params.length ++ [.ref "Array" st.heap.length])
                  { st with heap := st.heap ++ [.arr (ws.drop m.params.length)] }
              else invokeProcArgN run (m.restDef r) b pv ws st
          else (.error (notProcErr pv), st) := by
  unfold invokeProcArgRefO
  cases ms.find? g with
  | none => rfl
  | some m => cases hrs : m.rest <;> cases hb : m.blockParam <;> simp only [hrs, hb] <;> rfl

theorem invokeProcArgRefO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {g : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeProcArgRefO mode ms run g vs st)) :
    invokeProcArgRefO mode ms run' g vs st = invokeProcArgRefO mode ms run g vs st := by
  rcases vs with _ | ⟨pv, ws⟩
  · unfold invokeProcArgRefO; cases ms.find? g <;> rfl
  simp only [invokeProcArgRefO_eq] at h ⊢
  split at h
  · rfl
  split at h
  · exact invokeYieldProcO_congr hr h
  split at h
  · rename_i hp
    simp only [hp, ite_true]
    split at h
    · exact invokeProcArgN_congr hr h
    · split at h <;> rename_i hl <;> simp only [hl, ite_true, ite_false] <;> exact invokeProcArgN_congr hr h
  · rename_i hp
    simp only [hp, Bool.false_eq_true, ite_false]

theorem invokeProcArgRefO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {g : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeProcArgRefO mode ms run g vs st)) :
    Eventually (fun F => invokeProcArgRefO mode ms (R F) g vs st = invokeProcArgRefO mode ms run g vs st) := by
  rcases vs with _ | ⟨pv, ws⟩
  · unfold invokeProcArgRefO; exact Eventually.of fun _ => by cases ms.find? g <;> rfl
  simp only [invokeProcArgRefO_eq] at h ⊢
  split at h
  · exact Eventually.of fun _ => rfl
  split at h
  · exact invokeYieldProcO_eventually hr h
  split at h
  · rename_i hp
    simp only [hp, ite_true]
    split at h
    · exact invokeProcArgN_eventually hr h
    · split at h <;> rename_i hl <;> simp only [hl, ite_true, ite_false] <;> exact invokeProcArgN_eventually hr h
  · rename_i hp
    exact Eventually.of fun _ => by simp only [hp, Bool.false_eq_true, ite_false]

theorem invokeProcArgO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {g : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeProcArgO mode ms run g vs st)) :
    invokeProcArgO mode ms run' g vs st = invokeProcArgO mode ms run g vs st := by
  unfold invokeProcArgO at h ⊢
  split at h
  · split at h
    · exact invokeProcArgRefO_congr hr h
    · rfl
  · exact invokeProcArgRefO_congr hr h

theorem invokeProcArgO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {g : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeProcArgO mode ms run g vs st)) :
    Eventually (fun F => invokeProcArgO mode ms (R F) g vs st = invokeProcArgO mode ms run g vs st) := by
  unfold invokeProcArgO at h ⊢
  split at h
  · split at h
    · exact invokeProcArgRefO_eventually hr h
    · exact Eventually.of fun _ => rfl
  · exact invokeProcArgRefO_eventually hr h

/-- 組み込みのクラスの Enumerable の本体の呼び出し。 -/
theorem invokeBuiltinO_congr {mode : IntMode} {run run' : MethodDef → St → Outcome Value} {m : MethodDef} {b : Bool}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeBuiltinO mode run m b vs st)) :
    invokeBuiltinO mode run' m b vs st = invokeBuiltinO mode run m b vs st := by
  unfold invokeBuiltinO at h ⊢
  cases b
  · exact invokeDefO_congr hr h
  · exact invokeBlockO_congr hr h

theorem invokeBuiltinO_eventually {mode : IntMode} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {m : MethodDef} {b : Bool} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeBuiltinO mode run m b vs st)) :
    Eventually (fun F => invokeBuiltinO mode (R F) m b vs st = invokeBuiltinO mode run m b vs st) := by
  unfold invokeBuiltinO at h ⊢
  cases b
  · exact invokeDefO_eventually hr h
  · exact invokeBlockO_eventually hr h

/-! ### 暗黙に呼ばれるメソッドを尋ねる呼び出し（`implicitO`。docs/decisions/2026-12-29-implicit-names.md）

`Fol o O` は、`O F` が、十分大きい `F` で `o` と同じになること。どの関数も、本体の実行 `run` を `bindO` でつないだ形なので、
この関係だけで「本体の実行が同じなら結果も同じ」がたどれる。 -/

/-- `o` が fuel 切れでなければ、十分大きい `F` で `O F` は `o` と同じ。 -/
def Fol (o : Outcome α) (O : Nat → Outcome α) : Prop := Conv o → Eventually (fun F => O F = o)

theorem Fol.const (o : Outcome α) : Fol o (fun _ => o) := fun _ => Eventually.of fun _ => rfl

theorem Fol.bind {x : Outcome α} {X : Nat → Outcome α} {k : α → St → Outcome β} {K : Nat → α → St → Outcome β}
    (hx : Fol x X) (hk : ∀ a s, Fol (k a s) (fun F => K F a s)) : Fol (bindO x k) (fun F => bindO (X F) (K F)) :=
  bindO_eventually hx fun a s _ => hk a s

theorem Fol.ite {c : Prop} [Decidable c] {a b : Outcome α} {A B : Nat → Outcome α} (ha : c → Fol a A) (hb : ¬ c → Fol b B) :
    Fol (if c then a else b) (fun F => if c then A F else B F) := by
  by_cases h : c
  · simpa only [h, ite_true] using ha h
  · simpa only [h, ite_false] using hb h

section Implicit

variable {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value} {R : Nat → MethodDef → St → Outcome Value}

/-- 本体の実行 `R F` が、`run` に追いつく。 -/
def RunFol (run : MethodDef → St → Outcome Value) (R : Nat → MethodDef → St → Outcome Value) : Prop :=
  ∀ m s, Fol (run m s) (fun F => R F m s)

theorem RunFol.invoke (hr : RunFol run R) (d : MethodDef) (vs : List Value) (st : St) :
    Fol (invokeDefO run d vs st) (fun F => invokeDefO (R F) d vs st) := invokeDefO_eventually hr

/-- `method_missing` が起こした NoMethodError を捨てる所。 -/
theorem Fol.quiet {x : Outcome (Option Value)} {X : Nat → Outcome (Option Value)} (quiet : Bool) (h : Fol x X) :
    Fol (match x with
      | (.error (.exc "NoMethodError" t r), s) => if quiet then (.ok none, s) else (.error (.exc "NoMethodError" t r), s)
      | o => o)
      (fun F => match X F with
      | (.error (.exc "NoMethodError" t r), s) => if quiet then (.ok none, s) else (.error (.exc "NoMethodError" t r), s)
      | o => o) := by
  intro hc
  have hx : Conv x := by
    intro he
    rcases x with ⟨x, s⟩
    simp only at he
    subst he
    exact hc rfl
  exact (h hx).mono fun F hF => by simp only [hF]

/-- 場合分けと `bindO` をたどる。 -/
syntax "fol" "[" term,* "]" : tactic
macro_rules
  | `(tactic| fol [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tacticSeq| with_reducible apply $t)
    `(tactic| repeat' (first
      | with_reducible exact Fol.const _
      $[| $alts]*
      | (intro _; show Fol _ _)
      | (dsimp only)
      | (with_reducible apply Fol.ite <;> intro _)
      | (with_reducible apply Fol.bind <;> try intro _ _)
      | split))

theorem implicitSendO_fol (hr : RunFol run R) (g : String) (r : Value) (ws : List Value) (st : St) :
    Fol (implicitSendO run g r ws st) (fun F => implicitSendO (R F) g r ws st) := hr.invoke _ _ _

theorem implicitAgainO_fol (hr : RunFol run R) (g : String) (r : Value) (ws : List Value) (st : St) :
    Fol (implicitAgainO run g r ws st) (fun F => implicitAgainO (R F) g r ws st) := hr.invoke _ _ _

theorem implicitNativeO_fol (hr : RunFol run R) (k : String) (vs : List Value) (st : St) :
    Fol (implicitNativeO run k vs st) (fun F => implicitNativeO (R F) k vs st) := hr.invoke _ _ _

theorem implicitRespondO_fol (hr : RunFol run R) (m : String) (priv : Bool) (v : Value) (st : St) :
    Fol (implicitRespondO ms run m priv v st) (fun F => implicitRespondO ms (R F) m priv v st) := by
  unfold implicitRespondO
  fol [hr.invoke]

theorem implicitTryO_fol (hr : RunFol run R) (m : String) (v : Value) (args : List Value) (st : St) :
    Fol (implicitTryO ms run m v args st) (fun F => implicitTryO ms (R F) m v args st) := by
  unfold implicitTryO
  dsimp only
  split
  · exact Fol.const _
  split
  · refine Fol.bind (implicitRespondO_fol hr _ _ _ _) fun _ _ => ?_
    repeat' first
      | exact Fol.const _
      | exact Fol.bind (hr.invoke _ _ _) fun _ _ => Fol.const _
      | exact Fol.quiet _ (Fol.bind (hr.invoke _ _ _) fun _ _ => Fol.const _)
      | refine Fol.bind (hr.invoke _ _ _) fun _ _ => ?_
      | split
  · repeat' first
      | exact Fol.const _
      | exact Fol.bind (hr.invoke _ _ _) fun _ _ => Fol.const _
      | exact Fol.quiet _ (Fol.bind (hr.invoke _ _ _) fun _ _ => Fol.const _)
      | refine Fol.bind (hr.invoke _ _ _) fun _ _ => ?_
      | split

theorem implicitConvO_fol (hr : RunFol run R) (k : Char) (soft : Bool) (v : Value) (st : St) :
    Fol (implicitConvO ms run k soft v st) (fun F => implicitConvO ms (R F) k soft v st) := by
  unfold implicitConvO
  fol [implicitTryO_fol hr]

theorem implicitArgsO_fol (hr : RunFol run R) (ks : List Char) (vs : List Value) (st : St) :
    Fol (implicitArgsO ms run ks vs st) (fun F => implicitArgsO ms (R F) ks vs st) := by
  induction ks generalizing vs st with
  | nil => unfold implicitArgsO; exact Fol.const _
  | cons k ks ih =>
    cases vs <;> unfold implicitArgsO <;> fol [ih, implicitConvO_fol hr]

theorem implicitCoerceO_fol (hr : RunFol run R) (g : String) (r w : Value) (st : St) :
    Fol (implicitCoerceO ms run g r w st) (fun F => implicitCoerceO ms (R F) g r w st) := by
  unfold implicitCoerceO
  fol [implicitTryO_fol hr, implicitAgainO_fol hr]

theorem implicitKeptO_fol {k : St → Outcome α} {K : Nat → St → Outcome α} (r : Value) (before : St)
    (h : ∀ s, Fol (k s) (fun F => K F s)) (st : St) :
    Fol (implicitKeptO r before k st) (fun F => implicitKeptO r before (K F) st) := by
  unfold implicitKeptO
  fol [h]

theorem implicitToSO_fol (hr : RunFol run R) (v : Value) (st : St) :
    Fol (implicitToSO run v st) (fun F => implicitToSO (R F) v st) := by
  unfold implicitToSO
  fol [hr.invoke]

theorem implicitFlatO_fol (hr : RunFol run R) (n : Nat) (lv : Option Nat) (stk : List Nat) (xs : List Value) (st : St) :
    Fol (implicitFlatO ms run n lv stk xs st) (fun F => implicitFlatO ms (R F) n lv stk xs st) := by
  induction n generalizing lv stk xs st with
  | zero => unfold implicitFlatO; exact Fol.const _
  | succ n ih => cases xs <;> unfold implicitFlatO <;> fol [ih, implicitConvO_fol hr]

theorem implicitJoinO_fol (hr : RunFol run R) (n up : Nat) (stk : List Nat) (xs : List Value) (st : St) :
    Fol (implicitJoinO ms run n up stk xs st) (fun F => implicitJoinO ms (R F) n up stk xs st) := by
  induction n generalizing up stk xs st with
  | zero => unfold implicitJoinO; exact Fol.const _
  | succ n ih => cases xs <;> unfold implicitJoinO <;> fol [ih, implicitConvO_fol hr, implicitToSO_fol hr]

theorem implicitPutsO_fol (hr : RunFol run R) (n : Nat) (stk : List Nat) (xs : List Value) (st : St) :
    Fol (implicitPutsO ms run n stk xs st) (fun F => implicitPutsO ms (R F) n stk xs st) := by
  induction n generalizing stk xs st with
  | zero => unfold implicitPutsO; exact Fol.const _
  | succ n ih => cases xs <;> unfold implicitPutsO <;> fol [ih, hr.invoke, implicitConvO_fol hr, implicitToSO_fol hr]

/-- 左からたたむ形。 -/
theorem Fol.foldl {k : Outcome Value → β → Outcome Value} {K : Nat → Outcome Value → β → Outcome Value}
    (h : ∀ b x X, Fol x X → Fol (k x b) (fun F => K F (X F) b)) (bs : List β) {x : Outcome Value} {X : Nat → Outcome Value}
    (hx : Fol x X) : Fol (bs.foldl k x) (fun F => bs.foldl (K F) (X F)) := by
  induction bs generalizing x X with
  | nil => exact hx
  | cons b bs ih => exact ih (h b _ _ hx)

theorem implicitEqO_fol (hr : RunFol run R) (n : Nat) (v w : Value) (st : St) :
    Fol (implicitEqO ms run n v w st) (fun F => implicitEqO ms (R F) n v w st) := by
  induction n generalizing v w st with
  | zero => unfold implicitEqO; exact Fol.const _
  | succ n ih =>
    unfold implicitEqO
    fol [implicitNativeO_fol hr, implicitAgainO_fol hr]
    apply Fol.foldl
    · intro b x X hx
      fol [hx, ih, implicitKeptO_fol, Fol.const]
    · exact Fol.const _

theorem implicitFindO_fol (hr : RunFol run R) (r x : Value) (one : Bool) (es : List (Value × Nat)) (st : St) :
    Fol (implicitFindO ms run r x one es st) (fun F => implicitFindO ms (R F) r x one es st) := by
  induction es generalizing st with
  | nil => unfold implicitFindO; exact Fol.const _
  | cons e es ih => unfold implicitFindO; fol [ih, implicitEqO_fol hr, implicitKeptO_fol]

theorem implicitSearchO_fol (hr : RunFol run R) (f : String) (r x : Value) (st : St) :
    Fol (implicitSearchO ms run f r x st) (fun F => implicitSearchO ms (R F) f r x st) := by
  unfold implicitSearchO
  fol [implicitNativeO_fol hr, implicitFindO_fol hr]

theorem implicitFoldO_fol (hr : RunFol run R) (op : String) (acc : Value) (xs : List Value) (st : St) :
    Fol (implicitFoldO run op acc xs st) (fun F => implicitFoldO (R F) op acc xs st) := by
  induction xs generalizing acc st with
  | nil => unfold implicitFoldO; exact Fol.const _
  | cons x xs ih => unfold implicitFoldO; fol [ih, implicitAgainO_fol hr]

theorem implicitAffixO_fol (hr : RunFol run R) (g : String) (r : Value) (ws : List Value) (st : St) :
    Fol (implicitAffixO ms run g r ws st) (fun F => implicitAffixO ms (R F) g r ws st) := by
  induction ws generalizing st with
  | nil => unfold implicitAffixO; exact Fol.const _
  | cons w ws ih => unfold implicitAffixO; fol [ih, implicitConvO_fol hr, implicitSendO_fol hr, implicitKeptO_fol]

theorem implicitPairsO_fol (hr : RunFol run R) (xs : List Value) (st : St) :
    Fol (implicitPairsO ms run xs st) (fun F => implicitPairsO ms (R F) xs st) := by
  induction xs generalizing st with
  | nil => unfold implicitPairsO; exact Fol.const _
  | cons x xs ih => unfold implicitPairsO; fol [ih, implicitConvO_fol hr]

theorem implicitCoreO_fol (hr : RunFol run R) (g : String) (r : Value) (ws : List Value) (st : St) :
    Fol (implicitCoreO ms run g r ws st) (fun F => implicitCoreO ms (R F) g r ws st) := by
  unfold implicitCoreO
  fol [implicitSendO_fol hr, implicitAgainO_fol hr, implicitArgsO_fol hr, implicitConvO_fol hr, implicitRespondO_fol hr,
    implicitCoerceO_fol hr, implicitSearchO_fol hr, implicitFoldO_fol hr, implicitAffixO_fol hr, implicitFlatO_fol hr,
    implicitJoinO_fol hr, implicitPairsO_fol hr, implicitKeptO_fol]

theorem implicitOwnO_fol (hr : RunFol run R) (g : String) (r : Value) (ws : List Value) (st : St) :
    Fol (implicitOwnO ms run g r ws st) (fun F => implicitOwnO ms (R F) g r ws st) := by
  unfold implicitOwnO
  fol [hr.invoke, implicitSendO_fol hr]

theorem implicitO_fol (hr : RunFol run R) (vs : List Value) (st : St) :
    Fol (implicitO mode ms run vs st) (fun F => implicitO mode ms (R F) vs st) := by
  unfold implicitO
  fol [hr.invoke, implicitSendO_fol hr, implicitAgainO_fol hr, implicitConvO_fol hr, implicitTryO_fol hr, implicitEqO_fol hr,
    implicitSearchO_fol hr, implicitOwnO_fol hr, implicitCoreO_fol hr, implicitPutsO_fol hr, implicitToSO_fol hr]
  refine Fol.foldl (fun b x X hx => ?_) _ (Fol.const _)
  fol [hx, hr.invoke, implicitToSO_fol hr]

theorem implicitO_congr {run' : MethodDef → St → Outcome Value} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (implicitO mode ms run vs st)) :
    implicitO mode ms run' vs st = implicitO mode ms run vs st := by
  obtain ⟨N, hN⟩ := implicitO_fol (R := fun _ => run') (fun m s hc => Eventually.of fun _ => hr m s hc) vs st h
  exact hN N (Nat.le_refl N)

end Implicit

theorem classCallO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {f : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (classCallO mode ms run f vs st)) :
    classCallO mode ms run' f vs st = classCallO mode ms run f vs st := by
  unfold classCallO at h ⊢
  cases hp : classCallPlan mode ms f vs st with
  | done o => rfl
  | withBlock t g ws => rw [hp] at h; exact invokeBlockO_congr hr h
  | withProc t g ws => rw [hp] at h; exact invokeProcArgO_congr hr h
  | method d ws => rw [hp] at h; exact invokeDefO_congr hr h
  | implicit ws => rw [hp] at h; exact implicitO_congr hr h

theorem classCallO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {f : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (classCallO mode ms run f vs st)) :
    Eventually (fun F => classCallO mode ms (R F) f vs st = classCallO mode ms run f vs st) := by
  unfold classCallO at h ⊢
  cases hp : classCallPlan mode ms f vs st with
  | done o => exact Eventually.of fun _ => rfl
  | withBlock t g ws => rw [hp] at h; exact invokeBlockO_eventually hr h
  | withProc t g ws => rw [hp] at h; exact invokeProcArgO_eventually hr h
  | method d ws => rw [hp] at h; exact invokeDefO_eventually hr h
  | implicit ws => rw [hp] at h; exact implicitO_fol (fun m s => hr m s) ws st h

theorem invokeO_congr {mode : IntMode} {ms : Methods} {run run' : MethodDef → St → Outcome Value} {f : String}
    {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → run' m s = run m s) (h : Conv (invokeO mode ms run f vs st)) :
    invokeO mode ms run' f vs st = invokeO mode ms run f vs st := by
  unfold invokeO at h ⊢
  cases hf : ms.find? f with
  | none =>
    rw [hf] at h
    simp only at h ⊢
    cases hb : blockTarget? ms f with
    | none =>
      rw [hb] at h
      simp only at h ⊢
      cases hp : procArgTarget? ms f with
      | none =>
        rw [hp] at h
        simp only at h ⊢
        by_cases hc : f = procCallName
        · simp only [hc, ite_true] at h ⊢
          exact invokeProcO_congr hr h
        · simp only [hc, ite_false] at h ⊢
          cases ht : builtinEnumTarget? f with
          | none =>
            simp only [ht] at h ⊢
            cases hw : worldHook? ms f vs st with
            | some r =>
              rcases r with o | ⟨d, ws, s⟩
              · rfl
              · simp only [hw] at h ⊢
                exact invokeDefO_congr hr h
            | none =>
              simp only [hw] at h ⊢
              cases hi : objIntrospect ms f vs st with
              | none => simp only [hi] at h ⊢; exact classCallO_congr hr h
              | some r =>
                rcases r with o | ⟨d, ws⟩
                · rfl
                · simp only [hi] at h ⊢
                  exact invokeDefO_congr hr h
          | some p =>
            obtain ⟨m, b⟩ := p
            simp only [ht] at h ⊢
            exact invokeBuiltinO_congr hr h
      | some g =>
        rw [hp] at h
        exact invokeProcArgO_congr hr h
    | some g =>
      rw [hb] at h
      exact invokeBlockO_congr hr h
  | some m =>
    rw [hf] at h
    exact invokeDefO_congr hr h

theorem invokeO_eventually {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value}
    {R : Nat → MethodDef → St → Outcome Value} {f : String} {vs : List Value} {st : St}
    (hr : ∀ m s, Conv (run m s) → Eventually (fun F => R F m s = run m s))
    (h : Conv (invokeO mode ms run f vs st)) :
    Eventually (fun F => invokeO mode ms (R F) f vs st = invokeO mode ms run f vs st) := by
  unfold invokeO at h ⊢
  cases hf : ms.find? f with
  | none =>
    rw [hf] at h
    simp only at h ⊢
    cases hb : blockTarget? ms f with
    | none =>
      rw [hb] at h
      simp only at h ⊢
      cases hp : procArgTarget? ms f with
      | none =>
        rw [hp] at h
        simp only at h ⊢
        by_cases hc : f = procCallName
        · simp only [hc, ite_true] at h ⊢
          exact invokeProcO_eventually hr h
        · simp only [hc, ite_false] at h ⊢
          cases ht : builtinEnumTarget? f with
          | none =>
            simp only [ht] at h ⊢
            cases hw : worldHook? ms f vs st with
            | some r =>
              rcases r with o | ⟨d, ws, s⟩
              · exact Eventually.of fun _ => rfl
              · simp only [hw] at h ⊢
                exact invokeDefO_eventually hr h
            | none =>
              simp only [hw] at h ⊢
              cases hi : objIntrospect ms f vs st with
              | none => simp only [hi] at h ⊢; exact classCallO_eventually hr h
              | some r =>
                rcases r with o | ⟨d, ws⟩
                · exact Eventually.of fun _ => rfl
                · simp only [hi] at h ⊢
                  exact invokeDefO_eventually hr h
          | some p =>
            obtain ⟨m, b⟩ := p
            simp only [ht] at h ⊢
            exact invokeBuiltinO_eventually hr h
      | some g =>
        rw [hp] at h
        exact invokeProcArgO_eventually hr h
    | some g =>
      rw [hb] at h
      exact invokeBlockO_eventually hr h
  | some m =>
    rw [hf] at h
    exact invokeDefO_eventually hr h

/-- 組み込みのクラスの値への呼び出しは、呼び出し先が（fuel 切れでなければ）等しいなら等しい。 -/
theorem primSendO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {v : Value}
    {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (primSendO mode inv v f vs st)) :
    primSendO mode inv' v f vs st = primSendO mode inv v f vs st := by
  cases v <;> simp only [primSendO] at h ⊢
  all_goals first
    | rfl
    | (split
       · rfl
       · rename_i hb
         simp only [hb, Bool.false_eq_true, ite_false] at h
         split
         · rfl
         · rename_i hf
           simp only [hf, ite_false] at h
           split
           · rfl
           · rename_i hfr
             simp only [hfr, ite_false] at h
             exact hi _ _ _ h)
    | (split
       · rfl
       · rename_i hf
         simp only [hf, ite_false] at h
         split
         · first | rfl | exact hi _ _ _ (by simpa only [*, ite_true] using h)
         · rename_i hfr
           simp only [hfr, Bool.false_eq_true, ite_false] at h
           first
             | rfl
             | (split
                · rename_i hn; simp only [hn, ite_true] at h; exact hi _ _ _ h
                · rfl))

theorem primSendO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {v : Value} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (primSendO mode inv v f vs st)) :
    Eventually (fun F => primSendO mode (I F) v f vs st = primSendO mode inv v f vs st) := by
  cases v <;> simp only [primSendO] at h ⊢
  all_goals first
    | exact Eventually.of fun _ => rfl
    | exact Eventually.of fun _ => trivial
    | (split
       · exact Eventually.of fun _ => rfl
       · rename_i hb
         simp only [hb, Bool.false_eq_true, ite_false] at h
         split
         · exact Eventually.of fun _ => rfl
         · rename_i hf
           simp only [hf, ite_false] at h
           split
           · exact Eventually.of fun _ => rfl
           · rename_i hfr
             simp only [hfr, ite_false] at h
             exact hi _ _ _ h)
    | (split
       · exact Eventually.of fun _ => rfl
       · rename_i hf
         simp only [hf, ite_false] at h
         split
         · first | exact hi _ _ _ (by simpa only [*, ite_true] using h) | exact Eventually.of fun _ => rfl
         · rename_i hfr
           simp only [hfr, Bool.false_eq_true, ite_false] at h
           first
             | exact Eventually.of fun _ => rfl
             | (split
                · rename_i hn; simp only [hn, ite_true] at h; exact hi _ _ _ h
                · exact Eventually.of fun _ => rfl))

theorem strSendO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {s : String}
    {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (strSendO mode inv s f vs st)) :
    strSendO mode inv' s f vs st = strSendO mode inv s f vs st := by
  unfold strSendO at h ⊢
  split
  · rfl
  · rename_i hc
    simp only [hc, ite_false] at h
    split
    · rename_i hg
      simp only [hg, and_self, ite_true] at h
      exact hi _ _ _ h
    · rename_i hg
      simp only [hg, ite_false] at h
      split
      · rfl
      · rename_i hx
        simp only [hx, ite_false] at h
        exact primSendO_congr hi h

theorem strSendO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {s : String} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (strSendO mode inv s f vs st)) :
    Eventually (fun F => strSendO mode (I F) s f vs st = strSendO mode inv s f vs st) := by
  unfold strSendO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hc
    simp only [hc, ite_false] at h
    split
    · rename_i hg
      simp only [hg, and_self, ite_true] at h
      exact hi _ _ _ h
    · rename_i hg
      simp only [hg, ite_false] at h
      split
      · exact Eventually.of fun _ => rfl
      · rename_i hx
        simp only [hx, ite_false] at h
        exact primSendO_eventually hi h

theorem strRefSendO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {a : Nat}
    {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (strRefSendO mode inv a f vs st)) :
    strRefSendO mode inv' a f vs st = strRefSendO mode inv a f vs st := by
  unfold strRefSendO at h ⊢
  by_cases h1 : ((f = "+@" ∨ f = "to_s" ∨ f = "to_str") ∧ vs.isEmpty = true)
  · simp only [h1, and_self, ite_true]
  · simp only [h1, ite_false] at h ⊢
    by_cases h0 : (f = "%fresh" ∧ vs = [.str "to_s"])
    · simp only [h0, and_self, ite_true]
    simp only [h0, ite_false] at h ⊢
    by_cases hg : ((f = "gsub" ∨ f = "gsub!") ∧ vs.length = 1)
    · simp only [if_pos hg] at h ⊢
      by_cases hz : (f = "gsub!" ∧ isFrozenAt st.heap a = true)
      · simp only [if_pos hz]
      · simp only [if_neg hz] at h ⊢; exact hi _ _ _ h
    simp only [if_neg hg] at h ⊢
    by_cases h3 : (f = "split" ∨ f = "chars" ∨ f = "<=>" ∨ isBuiltinMethod "String" f = true ∨ f = "%fresh")
    · simp only [h3, ite_true] at h ⊢
      cases hs : strGet st.heap a with
      | none =>
        simp only [hs] at h ⊢
        cases hz : strGetF st.heap a with
        | none => rfl
        | some t =>
          simp only [hz] at h ⊢
          by_cases h2 : strOwnNames.contains f = true
          · simp only [h2, ite_true]
          · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
            exact strSendO_congr hi h
      | some t =>
        simp only [hs] at h ⊢
        by_cases h2 : strOwnNames.contains f = true
        · simp only [h2, ite_true]
        · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
          exact strSendO_congr hi h
    · simp only [h3, ite_false] at h ⊢
      by_cases h4 : (isReservedOpen "String" f = true ∧ strRefEnumrNames.contains f = false)
      · simp only [if_pos h4]
      · simp only [if_neg h4] at h ⊢
        exact hi _ _ _ h

theorem strRefSendO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {a : Nat} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (strRefSendO mode inv a f vs st)) :
    Eventually (fun F => strRefSendO mode (I F) a f vs st = strRefSendO mode inv a f vs st) := by
  unfold strRefSendO at h ⊢
  by_cases h1 : ((f = "+@" ∨ f = "to_s" ∨ f = "to_str") ∧ vs.isEmpty = true)
  · exact Eventually.of fun _ => by simp only [h1, and_self, ite_true]
  · simp only [h1, ite_false] at h ⊢
    by_cases h0 : (f = "%fresh" ∧ vs = [.str "to_s"])
    · exact Eventually.of fun _ => by simp only [h0, and_self, ite_true]
    simp only [h0, ite_false] at h ⊢
    by_cases hg : ((f = "gsub" ∨ f = "gsub!") ∧ vs.length = 1)
    · simp only [if_pos hg] at h ⊢
      by_cases hz : (f = "gsub!" ∧ isFrozenAt st.heap a = true)
      · simp only [if_pos hz]; exact Eventually.of fun _ => trivial
      · simp only [if_neg hz] at h ⊢; exact hi _ _ _ h
    simp only [if_neg hg] at h ⊢
    by_cases h3 : (f = "split" ∨ f = "chars" ∨ f = "<=>" ∨ isBuiltinMethod "String" f = true ∨ f = "%fresh")
    · simp only [h3, ite_true] at h ⊢
      cases hs : strGet st.heap a with
      | none =>
        simp only [hs] at h ⊢
        cases hz : strGetF st.heap a with
        | none => exact Eventually.of fun _ => rfl
        | some t =>
          simp only [hz] at h ⊢
          by_cases h2 : strOwnNames.contains f = true
          · exact Eventually.of fun _ => by simp only [h2, ite_true]
          · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
            exact strSendO_eventually hi h
      | some t =>
        simp only [hs] at h ⊢
        by_cases h2 : strOwnNames.contains f = true
        · exact Eventually.of fun _ => by simp only [h2, ite_true]
        · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
          exact strSendO_eventually hi h
    · simp only [h3, ite_false] at h ⊢
      by_cases h4 : (isReservedOpen "String" f = true ∧ strRefEnumrNames.contains f = false)
      · exact Eventually.of fun _ => by simp only [if_pos h4]
      · simp only [if_neg h4] at h ⊢
        exact hi _ _ _ h

/-! ### メソッドを呼ぶ計算が見る呼び出し

`Tame c Φ`: `Φ inv` が fuel 切れでなければ、fuel を増やすと呼び出しの結果がどれも `inv` に落ち着く列 `I` について、`Φ (I F)` も `Φ inv` に
落ち着く。「fuel を増やす」向き（`Tame.eventually`）は定義そのもので、「等しい呼び出し先に替える」向き（`Tame.congr`）は動かない列 `I` の場合。
`inv` を使わずにブロック `blk` だけを呼ぶ計算は、`inv ""` をブロックと見る（`Tame.blkCongr`・`Tame.blkEventually`）。組み立ては `Tame.const`・`Tame.call`・`Tame.comp`。 -/

abbrev Invoke := String → List Value → St → Outcome Value

/-- fuel 切れでない計算の結果（状態なし）。 -/
def ConvE (r : Except Error α) : Prop := r ≠ .error .outOfFuel

def Tame (c : β → Prop) (Φ : Invoke → β) : Prop :=
  ∀ (inv : Invoke) (I : Nat → Invoke), (∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s)) →
    c (Φ inv) → Eventually (fun F => Φ (I F) = Φ inv)

theorem Tame.const {c : β → Prop} (b : β) : Tame c (fun _ => b) := fun _ _ _ _ => Eventually.of fun _ => rfl

theorem Tame.call (g : String) (ws : List Value) (s : St) : Tame Conv (fun inv => inv g ws s) :=
  fun _ _ hi h => hi g ws s h

theorem Tame.comp {cA : α → Prop} {cB : β → Prop} {Φ : Invoke → α} {K : Invoke → α → β} (hΦ : Tame cA Φ)
    (hK : ∀ a, Tame cB (fun inv => K inv a)) (hf : ∀ inv a, cB (K inv a) → cA a) : Tame cB (fun inv => K inv (Φ inv)) :=
  fun inv I hi h => ((hΦ inv I hi (hf _ _ h)).and (hK (Φ inv) inv I hi h)).mono fun F ⟨h1, h2⟩ => by simpa only [h1] using h2

/-- 呼び出しを含む計算 `Φ` の結果に、呼び出しのない `k` を続ける。 -/
theorem Tame.post {cA : α → Prop} {cB : β → Prop} {Φ : Invoke → α} (k : α → β) (hΦ : Tame cA Φ) (hf : ∀ a, cB (k a) → cA a) :
    Tame cB (fun inv => k (Φ inv)) :=
  Tame.comp (K := fun _ => k) hΦ (fun a => Tame.const (k a)) fun _ => hf

theorem Tame.eventually {c : β → Prop} {Φ : Invoke → β} (ht : Tame c Φ) {inv : Invoke} {I : Nat → Invoke}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s)) (h : c (Φ inv)) :
    Eventually (fun F => Φ (I F) = Φ inv) := ht inv I hi h

theorem Tame.congr {c : β → Prop} {Φ : Invoke → β} (ht : Tame c Φ) {inv inv' : Invoke}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : c (Φ inv)) : Φ inv' = Φ inv := by
  obtain ⟨N, hN⟩ := ht inv (fun _ => inv') (fun g ws s hc => Eventually.of fun _ => hi g ws s hc) h
  exact hN N (Nat.le_refl N)

theorem Tame.blkCongr {c : β → Prop} {Φ : (List Value → St → Outcome Value) → β} (ht : Tame c (fun inv => Φ (inv "")))
    {blk blk' : List Value → St → Outcome Value} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (h : c (Φ blk)) : Φ blk' = Φ blk :=
  ht.congr (inv := fun _ => blk) (inv' := fun _ => blk') (fun _ => hb) h

theorem Tame.blkEventually {c : β → Prop} {Φ : (List Value → St → Outcome Value) → β} (ht : Tame c (fun inv => Φ (inv "")))
    {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) (h : c (Φ blk)) :
    Eventually (fun F => Φ (BLK F) = Φ blk) :=
  ht.eventually (inv := fun _ => blk) (I := fun F _ => BLK F) (fun _ => hb) h

theorem pureCallO_tame (f : String) (vs : List Value) (st : St) : Tame ConvE (fun inv => pureCallO inv f vs st) := by
  refine Tame.post (fun r => pureCallO (fun _ _ _ => r) f vs st) (Tame.call f vs st) fun a h => ?_
  intro ha
  obtain ⟨x, s⟩ := a
  simp only at ha
  subst ha
  exact h rfl

theorem ownSelfEqO_tame (c : String) (v : Value) (st : St) : Tame Conv (fun inv => ownSelfEqO inv c v st) := by
  refine Tame.post (fun r => match r with
    | .ok (.bool true) => ((.ok (.bool true), st) : Outcome Value)
    | .error .outOfFuel => (.error .outOfFuel, st)
    | _ => (.error (.outOfModel "== of an object with itself that is not simply true"), st)) (pureCallO_tame (methodKey c "==") [v, v] st)
    fun a h => ?_
  rintro rfl
  exact h rfl

theorem boolO_tame {Φ : Invoke → Outcome Value} (h : Tame Conv Φ) : Tame Conv (fun inv => boolO (Φ inv)) := by
  refine Tame.post boolO h fun a ha => ?_
  obtain ⟨x, s⟩ := a
  cases x with
  | ok v => simp [Conv]
  | error e => exact ha

theorem binopD_tame (mode : IntMode) (op : BinOp) (v w : Value) (st : St) : Tame Conv (fun inv => binopD mode inv op v w st) := by
  unfold binopD
  repeat' split
  all_goals first | exact Tame.call _ _ _ | exact boolO_tame (Tame.call _ _ _) | exact ownSelfEqO_tame _ _ _ | exact Tame.const _

theorem binopD_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {op : BinOp} {v w : Value}
    {st : St} (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (binopD mode inv op v w st)) :
    binopD mode inv' op v w st = binopD mode inv op v w st := (binopD_tame mode op v w st).congr hi h

theorem binopD_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {op : BinOp} {v w : Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (binopD mode inv op v w st)) :
    Eventually (fun F => binopD mode (I F) op v w st = binopD mode inv op v w st) := (binopD_tame mode op v w st).eventually hi h

theorem ConvE.bind {x : Except Error α} {k : α → Except Error β} (h : ConvE (x.bind k)) : ConvE x := by
  rintro rfl; exact h rfl

theorem ConvE.map {x : Except Error α} {k : α → β} (h : ConvE (x.map k)) : ConvE x := by
  rintro rfl; exact h rfl

theorem Tame.mapM {β : Type} {f : Invoke → β → Except Error α} (hf : ∀ v, Tame ConvE (fun inv => f inv v)) :
    ∀ xs : List β, Tame ConvE (fun inv => xs.mapM (f inv))
  | [] => Tame.const _
  | x :: xs => by
    simp only [List.mapM_cons]
    refine Tame.comp (K := fun inv a => a.bind fun a => (xs.mapM (f inv)).bind fun b => .ok (a :: b)) (hf x) (fun a => ?_)
      fun _ a h => ConvE.bind h
    cases a with
    | error e => exact Tame.const _
    | ok a => exact Tame.post (fun y : Except Error _ => y.bind fun b => .ok (a :: b)) (Tame.mapM hf xs) fun b h => ConvE.bind h

theorem hashFormPair_tame {f : Invoke → Value → Except Error (List Value)} (hf : ∀ v, Tame ConvE (fun inv => f inv v)) (p : Value × Value) :
    Tame ConvE (fun inv => do pure ((← f inv p.1), (← f inv p.2))) :=
  Tame.comp (K := fun inv a => a.bind fun a => (f inv p.2).bind fun b => .ok (a, b)) (hf p.1)
    (fun a => match a with
      | .error _ => Tame.const _
      | .ok a => Tame.post (fun y : Except Error _ => y.bind fun b => .ok (a, b)) (hf p.2) fun _ h => ConvE.bind h)
    fun _ _ h => ConvE.bind h

theorem hashFormO_tame (st : St) : ∀ (fuel : Nat) (v : Value), Tame ConvE (fun inv => hashFormO inv st fuel v)
  | 0, _ => Tame.const _
  | fuel + 1, v => by
    simp only [hashFormO]
    repeat' split
    all_goals first
      | exact Tame.post (Except.map _) (Tame.mapM (hashFormO_tame st fuel) _) fun _ h => ConvE.map h
      | exact Tame.post (Except.map _) (Tame.mapM (fun x => hashFormO_tame st fuel (structField st.heap _ x)) _) fun _ h => ConvE.map h
      | exact Tame.post (Except.map _) (Tame.mapM (fun x => Tame.post (Except.map _) (hashFormO_tame st fuel x) fun _ h => ConvE.map h) _)
          fun _ h => ConvE.map h
      | exact Tame.post (Except.map _) (Tame.mapM (fun p => hashFormPair_tame (hashFormO_tame st fuel) p) _) fun _ h => ConvE.map h
      | exact Tame.post (cB := ConvE) (fun a => match a with | .ok r => hashResult st.heap.length r | .error e => .error e)
          (pureCallO_tame _ _ st) fun a h => by rintro rfl; exact h rfl
      | exact Tame.const _

theorem ownEql_tame (st : St) (k e : Value) : Tame ConvE (fun inv => ownEql inv st k e) := by
  unfold ownEql
  repeat' split
  all_goals first
    | exact Tame.post (Except.map Value.truthy) (pureCallO_tame _ _ st) fun _ h => ConvE.map h
    | exact Tame.const _

theorem ownKeyFind_tame (st : St) (k : Value) (fk : List Value) :
    ∀ es : List (Value × Value), Tame ConvE (fun inv => ownKeyFind inv st k fk es)
  | [] => Tame.const _
  | p :: es => by
    have ih := ownKeyFind_tame st k fk es
    have step : ∀ y : Except Error (Option (Value × Value)), Tame ConvE (fun inv => match ownEql inv st k p.1 with
        | .ok true => y
        | .ok false => ownKeyFind inv st k fk es
        | .error e => .error e) := fun y =>
      Tame.comp (K := fun inv a => match a with | .ok true => y | .ok false => ownKeyFind inv st k fk es | .error e => .error e)
        (ownEql_tame st k p.1)
        (fun a => by
          split
          · exact Tame.const _
          · exact ih
          · exact Tame.const _)
        fun _ a h => by rintro rfl; exact h rfl
    simp only [ownKeyFind]
    repeat' split
    all_goals first | exact step _ | exact ih | exact Tame.const _

theorem Tame.bindO {Φ : Invoke → Outcome α} {K : Invoke → α → St → Outcome β} (h1 : Tame Conv Φ)
    (h2 : ∀ a s, Tame Conv (fun inv => K inv a s)) : Tame Conv (fun inv => bindO (Φ inv) (K inv)) :=
  Tame.comp (K := fun inv x => SpinelSem.bindO x (K inv)) h1
    (fun x => by
      obtain ⟨x, s⟩ := x
      cases x with
      | ok a => exact h2 a s
      | error e => exact Tame.const _)
    fun _ x h => by
      obtain ⟨x, s⟩ := x
      rintro hx
      simp only at hx
      subst hx
      exact h rfl

/-- `ownKeyFind` の答えで続ける形。 -/
theorem ownKeyFind_then_tame (st : St) (k : Value) (fk : List Value) (es : List (Value × Value)) {K : Invoke → Option (Value × Value) → Outcome Value}
    (s : St) (hK : ∀ m, Tame Conv (fun inv => K inv m)) : Tame Conv (fun inv => match ownKeyFind inv st k fk es with
      | .error e => (.error e, s)
      | .ok m => K inv m) :=
  Tame.comp (K := fun inv y => match y with
      | .error e => ((.error e, s) : Outcome Value)
      | .ok m => K inv m)
    (ownKeyFind_tame st k fk es)
    (fun y => by
      split
      · exact Tame.const _
      · exact hK _)
    fun _ y h => by rintro rfl; exact h rfl

theorem ownKeySideO_tame (a : Nat) (f : String) (k : Value) (r : List Value) (why : Error) (st : St) :
    Tame Conv (fun inv => ownKeySideO inv a f k r why st) := by
  unfold ownKeySideO
  split
  · dsimp only
    split
    · exact Tame.const _
    · refine Tame.bindO (Tame.call _ _ _) fun v s => ?_
      split
      · exact Tame.const _
      · exact Tame.const _
      · split
        · exact Tame.const _
        · split
          · split
            · exact Tame.const _
            · rename_i c b es0 _ _ _ _ _ _ fk es d n _ _ _ _ _ q _ _ _
              refine Tame.comp (cB := Conv) (K := fun (inv : Invoke) (y : Except Error (Option (Value × Value))) => match y with
                  | .error e => ((.error e, s) : Outcome Value)
                  | .ok (some _) => (.error why, s)
                  | .ok none =>
                    if q.1 = Value.ref c b then ownKeyOpO a es d n (Value.ref c b) fk (some q) f r s else
                    SpinelSem.bindO (inv (methodKey c "eql?") [Value.ref c b, q.1] s) fun (t : Value) (st2 : St) =>
                      if (hashGet st2.heap a).map (fun (p : List (Value × Value) × Value × Nat) => p.1) ≠ some es then (.error (.outOfModel "eql? that changes the Hash being searched"), st2)
                      else ownKeyOpO a es d n (Value.ref c b) fk (if t.truthy then some q else none) f r st2)
                (ownKeyFind_tame s _ _ _) (fun y => ?_) fun _ y h => by rintro rfl; exact h rfl
              split
              · exact Tame.const _
              · exact Tame.const _
              · split
                · exact Tame.const _
                · exact Tame.bindO (Tame.call _ _ _) fun t s => Tame.const _
          · exact ownKeyFind_then_tame s _ _ _ s fun m => Tame.const _
  · exact Tame.const _

theorem ownKeyRetryO_tame (a : Nat) (f : String) (k : Value) (r : List Value) (e : Error) (st : St) :
    Tame Conv (fun inv => ownKeyRetryO inv a f k r e st) := by
  unfold ownKeyRetryO
  split
  · exact ownKeySideO_tame _ _ _ _ _ _
  · exact Tame.const _

theorem hashOwnKeyO_tame (a : Nat) (f : String) (vs : List Value) (st : St) : Tame Conv (fun inv => hashOwnKeyO inv a f vs st) := by
  unfold hashOwnKeyO
  split
  · rename_i k r
    have run : ∀ (es : List (Value × Value)) (d : Value) (n : Nat), Tame Conv (fun inv => match hashFormO inv st (st.heap.length + 1) k with
        | .error e => ownKeyRetryO inv a f k r e st
        | .ok fk =>
          match ownKeyFind inv st k fk es with
          | .error e => ownKeyRetryO inv a f k r e st
          | .ok m => ownKeyOpO a es d n k fk m f r st) := fun es d n =>
      Tame.comp (K := fun inv x => match x with
          | .error e => ownKeyRetryO inv a f k r e st
          | .ok fk => match ownKeyFind inv st k fk es with
            | .error e => ownKeyRetryO inv a f k r e st
            | .ok m => ownKeyOpO a es d n k fk m f r st)
        (hashFormO_tame st _ k)
        (fun x => by
          split
          · exact ownKeyRetryO_tame _ _ _ _ _ _
          · rename_i fk
            exact Tame.comp (K := fun inv y => match y with
                | .error e => ownKeyRetryO inv a f k r e st
                | .ok m => ownKeyOpO a es d n k fk m f r st)
              (ownKeyFind_tame st k fk es)
              (fun y => by
                split
                · exact ownKeyRetryO_tame _ _ _ _ _ _
                · exact Tame.const _)
              fun _ y h => by rintro rfl; exact h rfl)
        fun _ x h => by rintro rfl; exact h rfl
    repeat' split
    all_goals first | exact run _ _ _ | exact Tame.const _
  · exact Tame.const _

theorem hashFillO_tame (a : Nat) : ∀ (vs : List Value) (st : St), Tame Conv (fun inv => hashFillO inv a vs st)
  | [], _ | [_], _ => Tame.const _
  | k :: v :: r, st => by
    simp only [hashFillO]
    refine Tame.bindO ?_ fun _ s => hashFillO_tame a r s
    split
    · exact hashOwnKeyO_tame _ _ _ _
    · exact Tame.const _

theorem hashConvO_tame (mode : IntMode) (k : String) (vs : List Value) (st : St) : Tame Conv (fun inv => hashConvO mode inv k vs st) := by
  have form : ∀ v : Value, Tame Conv (fun inv => liftE st ((hashFormO inv st (st.heap.length + 1) v).map hashValue)) := fun v =>
    Tame.post (fun x => liftE st (x.map hashValue)) (hashFormO_tame st _ v) fun x h => by rintro rfl; exact h rfl
  unfold hashConvO
  repeat' split
  all_goals first
    | exact form _
    | exact Tame.call _ _ _
    | exact Tame.bindO (Tame.const _) fun _ s => hashFillO_tame _ _ s
    | exact binopD_tame _ _ _ _ _
    | exact Tame.const _

theorem mapShowO_eventually {keep : Heap → Bool} {g : Value → St → Outcome String} {G : Nat → Value → St → Outcome String}
    (hg : ∀ x s, Conv (g x s) → Eventually (fun F => G F x s = g x s)) :
    ∀ xs st, Conv (mapShowO keep g xs st) → Eventually (fun F => mapShowO keep (G F) xs st = mapShowO keep g xs st)
  | [], _, _ => Eventually.of fun _ => rfl
  | x :: xs, st, h => by
    simp only [mapShowO] at h ⊢
    refine bindO_eventually (hg x st) (fun _ s1 _ hc => ?_) h
    by_cases hk : keep s1.heap
    · simp only [hk, ite_true] at hc ⊢
      exact bindO_eventually (mapShowO_eventually hg xs s1) (fun _ _ _ _ => Eventually.of fun _ => rfl) hc
    · simp only [hk, Bool.false_eq_true, ite_false]; exact Eventually.of fun _ => by first | rfl | trivial

theorem mapPairsShowO_eventually {keep : Heap → Bool} {gk gv : Value → St → Outcome String}
    {GK GV : Nat → Value → St → Outcome String}
    (hk : ∀ x s, Conv (gk x s) → Eventually (fun F => GK F x s = gk x s))
    (hv : ∀ x s, Conv (gv x s) → Eventually (fun F => GV F x s = gv x s)) :
    ∀ es st, Conv (mapPairsShowO keep gk gv es st) →
      Eventually (fun F => mapPairsShowO keep (GK F) (GV F) es st = mapPairsShowO keep gk gv es st)
  | [], _, _ => Eventually.of fun _ => rfl
  | (k, v) :: es, st, h => by
    simp only [mapPairsShowO] at h ⊢
    refine bindO_eventually (hk k st) (fun _ s1 _ hc => ?_) h
    by_cases h1 : keep s1.heap
    · simp only [h1, ite_true] at hc ⊢
      refine bindO_eventually (hv v s1) (fun _ s2 _ hc2 => ?_) hc
      by_cases h2 : keep s2.heap
      · simp only [h2, ite_true] at hc2 ⊢
        exact bindO_eventually (mapPairsShowO_eventually hk hv es s2) (fun _ _ _ _ => Eventually.of fun _ => rfl) hc2
      · simp only [h2, Bool.false_eq_true, ite_false]; exact Eventually.of fun _ => by first | rfl | trivial
    · simp only [h1, Bool.false_eq_true, ite_false]; exact Eventually.of fun _ => by first | rfl | trivial

theorem showO_eventually {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s)) :
    ∀ n stk v st, Conv (showO inv n stk v st) → Eventually (fun F => showO (I F) n stk v st = showO inv n stk v st)
  | 0, _, _, _, _ => Eventually.of fun _ => rfl
  | n + 1, stk, v, st, h => by
    have ih := showO_eventually hi n
    have hm : ∀ keep stk' xs s, Conv (mapShowO keep (showO inv n stk') xs s) →
        Eventually (fun F => mapShowO keep (showO (I F) n stk') xs s = mapShowO keep (showO inv n stk') xs s) :=
      fun _ stk' => mapShowO_eventually (fun x s => ih stk' x s)
    -- ユーザーのクラスのオブジェクト
    have huser : ∀ (c : String) (a? : Option Nat) (fs0 : List (String × Value)) (stk' : List Nat),
        Conv (bindO (inv (methodKey c "%inspect") [v] st) (fun r st1 =>
          match inspectMark? st1.heap r with
          | some (addr, only) =>
            match a? with
            | none =>
              let ivs := ivarsOnly only (ivarsShown fs0)
              bindO (mapShowO (fun _ => true) (showO inv n stk') (ivs.map (·.2)) st1)
                (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
            | some a =>
              if a ∈ stk' then (.ok ("#<" ++ shownName c ++ ":" ++ addr ++ " ...>"), st1) else
              match fieldsGetF st1.heap a with
              | none => (.error danglingError, st1)
              | some fs =>
                let ivs := ivarsOnly only (ivarsShown fs)
                bindO (mapShowO (fun h => decide (fieldsGetF h a = some fs)) (showO inv n (a :: stk')) (ivs.map (·.2)) st1)
                  (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
          | none =>
            match inspectResult? st1.heap r with
            | some t => (.ok t, st1)
            | none => showOom st1)) →
        Eventually (fun F => bindO ((I F) (methodKey c "%inspect") [v] st) (fun r st1 =>
          match inspectMark? st1.heap r with
          | some (addr, only) =>
            match a? with
            | none =>
              let ivs := ivarsOnly only (ivarsShown fs0)
              bindO (mapShowO (fun _ => true) (showO (I F) n stk') (ivs.map (·.2)) st1)
                (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
            | some a =>
              if a ∈ stk' then (.ok ("#<" ++ shownName c ++ ":" ++ addr ++ " ...>"), st1) else
              match fieldsGetF st1.heap a with
              | none => (.error danglingError, st1)
              | some fs =>
                let ivs := ivarsOnly only (ivarsShown fs)
                bindO (mapShowO (fun h => decide (fieldsGetF h a = some fs)) (showO (I F) n (a :: stk')) (ivs.map (·.2)) st1)
                  (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
          | none =>
            match inspectResult? st1.heap r with
            | some t => (.ok t, st1)
            | none => showOom st1) =
          bindO (inv (methodKey c "%inspect") [v] st) (fun r st1 =>
          match inspectMark? st1.heap r with
          | some (addr, only) =>
            match a? with
            | none =>
              let ivs := ivarsOnly only (ivarsShown fs0)
              bindO (mapShowO (fun _ => true) (showO inv n stk') (ivs.map (·.2)) st1)
                (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
            | some a =>
              if a ∈ stk' then (.ok ("#<" ++ shownName c ++ ":" ++ addr ++ " ...>"), st1) else
              match fieldsGetF st1.heap a with
              | none => (.error danglingError, st1)
              | some fs =>
                let ivs := ivarsOnly only (ivarsShown fs)
                bindO (mapShowO (fun h => decide (fieldsGetF h a = some fs)) (showO inv n (a :: stk')) (ivs.map (·.2)) st1)
                  (fun ts st2 => (.ok (objInspectAt addr c ivs ts), st2))
          | none =>
            match inspectResult? st1.heap r with
            | some t => (.ok t, st1)
            | none => showOom st1)) := by
      intro c a? fs0 stk' hc
      refine bindO_eventually (hi _ _ _) (fun r s1 _ hc1 => ?_) hc
      cases hr : inspectMark? s1.heap r with
      | none => exact Eventually.of fun _ => by first | rfl | trivial
      | some m =>
        obtain ⟨addr, only⟩ := m
        simp only [hr] at hc1 ⊢
        cases a? with
        | none => exact bindO_eventually (hm _ _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) hc1
        | some a =>
          simp only at hc1 ⊢
          by_cases hs : a ∈ stk'
          · simp only [hs, ite_true]; exact Eventually.of fun _ => by first | rfl | trivial
          · simp only [hs, ite_false] at hc1 ⊢
            cases hf : fieldsGetF s1.heap a with
            | none => exact Eventually.of fun _ => by first | rfl | trivial
            | some fs =>
              simp only [hf] at hc1 ⊢
              exact bindO_eventually (hm _ _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) hc1
    unfold showO at h ⊢
    split
    · -- 配列
      rename_i a
      by_cases hs : a ∈ stk
      · simp only [hs, ite_true]; exact Eventually.of fun _ => by first | rfl | trivial
      · simp only [hs, ite_false] at h ⊢
        cases hx : arrGetF st.heap a with
        | none => exact Eventually.of fun _ => by first | rfl | trivial
        | some xs =>
          simp only [hx] at h ⊢
          exact bindO_eventually (hm _ _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
    · -- Hash
      rename_i a
      by_cases hs : a ∈ stk
      · simp only [hs, ite_true]; exact Eventually.of fun _ => by first | rfl | trivial
      · simp only [hs, ite_false] at h ⊢
        cases hx : hashGetF st.heap a with
        | none => exact Eventually.of fun _ => by first | rfl | trivial
        | some e =>
          obtain ⟨es, d, k⟩ := e
          simp only [hx] at h ⊢
          refine bindO_eventually (mapPairsShowO_eventually (fun k s hk => ?_) (fun x s => ih _ x s) _ _) 
            (fun _ _ _ _ => Eventually.of fun _ => rfl) h
          by_cases hu : k.userObj s.heap
          · simp only [hu, ite_true] at hk ⊢
            exact bindO_eventually (ih _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) hk
          · simp only [hu, Bool.false_eq_true, ite_false]; exact Eventually.of fun _ => by first | rfl | trivial
    · -- Struct・ユーザーのクラスのオブジェクト（ヒープ）
      rename_i c a _ _
      cases hsm : structMembersH st.heap c with
      | some xs =>
        simp only [hsm] at h ⊢
        by_cases hs : a ∈ stk
        · simp only [hs, ite_true]; exact Eventually.of fun _ => by first | rfl | trivial
        · simp only [hs, ite_false] at h ⊢
          cases hf : fieldsGetF st.heap a with
          | none => exact Eventually.of fun _ => by first | rfl | trivial
          | some fs =>
            simp only [hf] at h ⊢
            exact bindO_eventually (hm _ _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
      | none =>
        simp only [hsm] at h ⊢
        by_cases hu : userObjClass st.heap c
        · simp only [hu, ite_true] at h ⊢; exact huser c (some a) [] stk h
        · simp only [hu, Bool.false_eq_true, ite_false] at h ⊢
          cases ho : (if c = "Enumerator" && !(a ∈ stk) && (aseqShow? st.heap a).isNone then enumrShow? st.heap a else none) with
          | some rfa =>
            obtain ⟨r, f, args⟩ := rfa
            simp only [ho] at h ⊢
            exact bindO_eventually (hm _ _ _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
          | none =>
            simp only [ho]; exact Eventually.of fun _ => by first | rfl | trivial
    · -- 値オブジェクト
      rename_i c fs
      by_cases hu : userObjClass st.heap c
      · simp only [hu, ite_true] at h ⊢; exact huser c none fs stk h
      · simp only [hu, Bool.false_eq_true, ite_false]; exact Eventually.of fun _ => by first | rfl | trivial
    · exact Eventually.of fun _ => by first | rfl | trivial

theorem pLinesO_eventually {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s)) :
    ∀ vs st, Conv (pLinesO inv vs st) → Eventually (fun F => pLinesO (I F) vs st = pLinesO inv vs st)
  | [], _, _ => Eventually.of fun _ => rfl
  | v :: vs, st, h => by
    simp only [pLinesO] at h ⊢
    exact bindO_eventually (showO_eventually hi _ _ _ _) (fun _ s1 _ hc => pLinesO_eventually hi vs _ hc) h

theorem pD_eventually {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (pD inv vs st)) : Eventually (fun F => pD (I F) vs st = pD inv vs st) := by
  unfold pD at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hn
    simp only [hn] at h
    exact bindO_eventually (pLinesO_eventually hi vs st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h

theorem pD_congr {inv inv' : String → List Value → St → Outcome Value} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (pD inv vs st)) :
    pD inv' vs st = pD inv vs st := by
  obtain ⟨N, hN⟩ := pD_eventually (I := fun _ => inv') (fun g ws s hc => Eventually.of fun _ => hi g ws s hc) h
  exact hN N (Nat.le_refl N)

/-- `%obj_cmp` の結果の検査（`pureCmpO`）は fuel 切れを残す。 -/
theorem pureCmpO_conv {r : Outcome Value} {st : St} (h : Conv (pureCmpO r st)) : Conv r := by
  obtain ⟨r1, s⟩ := r
  intro hr
  simp only at hr
  subst hr
  exact h rfl

theorem objCmpO_tame (vs : List Value) (st : St) : Tame Conv (fun inv => objCmpO inv vs st) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [objCmpO]
  all_goals first
    | exact Tame.post (fun r => pureCmpO r st) (Tame.call _ _ _) fun _ => pureCmpO_conv
    | exact Tame.const _

/-! ### 要素の `<=>` を順に呼ぶ並べ替え・`min`・`max`（`aryOrderO`。docs/decisions/2026-12-26-object-order.md）

手順はどれも、比べる手続き `cmp` が `Tame` なら `Tame`。 -/

/-- 2つの値を比べる手続きが `Tame` であること。 -/
def TameCmp (cmp : Invoke → Value → Value → St → Outcome α) : Prop := ∀ x y st, Tame Conv (fun inv => cmp inv x y st)

theorem primSendO_tame (mode : IntMode) (v : Value) (f : String) (vs : List Value) (st : St) :
    Tame Conv (fun inv => primSendO mode inv v f vs st) := fun _ _ hi h => primSendO_eventually hi h

theorem strRefSendO_tame (mode : IntMode) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Tame Conv (fun inv => strRefSendO mode inv a f vs st) := fun _ _ hi h => strRefSendO_eventually hi h

theorem missingOf_ne_fuel (f : String) : missingOf f ≠ .outOfFuel := by
  have h : ∀ (b : Bool) (m1 m2 : String), (if b then Error.exc "NoMethodError" m1 else .outOfModel m2) ≠ .outOfFuel := by
    intro b m1 m2; cases b <;> simp
  exact h _ _ _

theorem missingMethod_ne_fuel (mode : IntMode) (f : String) : missingMethod mode f ≠ .outOfFuel := by
  unfold missingMethod
  dsimp only
  repeat' split
  all_goals first | exact missingOf_ne_fuel f | nofun

theorem mergeLeftO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (x : Value) (xs : List Value)
    {rest : Invoke → List Value → St → Outcome (List Value)} (hr : ∀ ys s, Tame Conv (fun inv => rest inv ys s)) :
    ∀ (ys : List Value) (st : St), Tame Conv (fun inv => mergeLeftO (cmp inv) x xs (rest inv) ys st)
  | [], _ => Tame.const _
  | y :: ys, st => by
    simp only [mergeLeftO]
    refine Tame.bindO (hc x y st) fun c s => ?_
    split
    · exact Tame.bindO (mergeLeftO_tame hc x xs hr ys s) fun _ _ => Tame.const _
    · exact Tame.bindO (hr _ _) fun _ _ => Tame.const _

theorem mergeRunO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) :
    ∀ (xs ys : List Value) (st : St), Tame Conv (fun inv => mergeRunO (cmp inv) xs ys st)
  | [], _, _ => Tame.const _
  | x :: xs, ys, st => mergeLeftO_tame hc x xs (rest := fun inv => mergeRunO (cmp inv) xs) (mergeRunO_tame hc xs) ys st

theorem mergePassO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) :
    ∀ (rs : List (List Value)) (st : St), Tame Conv (fun inv => mergePassO (cmp inv) rs st)
  | [], _ => by simp only [mergePassO]; exact Tame.const _
  | [_], _ => by simp only [mergePassO]; exact Tame.const _
  | a :: b :: r, st => by
    simp only [mergePassO]
    exact Tame.bindO (mergeRunO_tame hc a b st) fun _ s => Tame.bindO (mergePassO_tame hc r s) fun _ _ => Tame.const _

theorem mergeAllO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) :
    ∀ (n : Nat) (rs : List (List Value)) (st : St), Tame Conv (fun inv => mergeAllO (cmp inv) n rs st)
  | 0, _, _ => Tame.const _
  | n + 1, rs, st => by
    simp only [mergeAllO]
    exact Tame.bindO (mergePassO_tame hc rs st) fun rs' s => mergeAllO_tame hc n rs' s

theorem sortAnyO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (xs : List Value) (st : St) :
    Tame Conv (fun inv => sortAnyO (cmp inv) xs st) := mergeAllO_tame hc _ _ _

theorem cmpKeyO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (ks : List Value) :
    TameCmp (fun inv => cmpKeyO (cmp inv) ks) := fun x y st => by
  simp only [cmpKeyO]
  split
  · exact hc _ _ _
  · exact Tame.const _

theorem sortKeysO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (ks xs : List Value) (st : St) :
    Tame Conv (fun inv => sortKeysO (cmp inv) ks xs st) :=
  Tame.bindO (sortAnyO_tame (cmpKeyO_tame hc ks) _ _) fun _ _ => Tame.const _

theorem pickAnyO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (lt : Bool) :
    ∀ (v : Value) (xs : List Value) (st : St), Tame Conv (fun inv => pickAnyO (cmp inv) lt v xs st)
  | _, [], _ => Tame.const _
  | v, y :: r, st => by
    simp only [pickAnyO]
    exact Tame.bindO (hc v y st) fun _ _ => pickAnyO_tame hc lt _ r _

theorem sortBangO_tame (mode : IntMode) (a : Nat) (xs : List Value) {Φ : Invoke → Outcome (List Value)} (h : Tame Conv Φ) :
    Tame Conv (fun inv => sortBangO mode a xs (Φ inv)) :=
  Tame.post (sortBangO mode a xs) h fun r h => by
    obtain ⟨r, s⟩ := r
    intro hr
    simp only at hr
    subst hr
    exact h rfl

theorem pureSignO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) :
    TameCmp (fun inv => pureSignO (cmp inv)) := fun x y st =>
  Tame.post (fun r => pureSignO (fun _ _ _ => r) x y st) (hc x y st) fun r h => by
    obtain ⟨r, s⟩ := r
    intro hr
    simp only at hr
    subst hr
    exact h rfl

theorem revSignO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (rev : Bool) :
    TameCmp (fun inv => revSignO rev (cmp inv)) := fun x y st => Tame.bindO (hc x y st) fun _ _ => Tame.const _

theorem nminPartO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (right : Nat) :
    ∀ (n : Nat) (xs : List Value) (i store piv : Nat) (st : St), Tame Conv (fun inv => nminPartO (cmp inv) right n xs i store piv st)
  | 0, _, _, _, _, _ => Tame.const _
  | n + 1, xs, i, store, piv, st => by
    simp only [nminPartO]
    split
    · exact Tame.const _
    · refine Tame.bindO (hc _ _ _) fun c s => ?_
      repeat' split
      all_goals exact nminPartO_tame hc right n _ _ _ _ _

theorem nminFilterO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (m : Nat) :
    ∀ (n left right : Nat) (xs : List Value) (st : St), Tame Conv (fun inv => nminFilterO (cmp inv) m n left right xs st)
  | 0, _, _, _, _ => Tame.const _
  | n + 1, left, right, xs, st => by
    simp only [nminFilterO]
    refine Tame.bindO (nminPartO_tame hc _ _ _ _ _ _ _) fun p s => ?_
    repeat' split
    all_goals first | exact Tame.const _ | exact nminFilterO_tame hc m n _ _ _ _

theorem nminCollectO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (n : Nat) :
    ∀ (xs buf : List Value) (limit : Option Value) (st : St), Tame Conv (fun inv => nminCollectO (cmp inv) n xs buf limit st)
  | [], buf, _, st => by
    simp only [nminCollectO]
    split
    · exact Tame.bindO (nminFilterO_tame hc _ _ _ _ _ _) fun _ _ => Tame.const _
    · exact Tame.const _
  | x :: xs, buf, limit, st => by
    have keep : ∀ s, Tame Conv (fun inv => if (buf ++ [x]).length = 4 * n then
        bindO (nminFilterO (cmp inv) n ((buf ++ [x]).length + 1) 0 ((buf ++ [x]).length - 1) (buf ++ [x]) s)
          (fun p st1 => nminCollectO (cmp inv) n xs p.1 (some p.2) st1)
        else nminCollectO (cmp inv) n xs (buf ++ [x]) limit s) := fun s => by
      split
      · exact Tame.bindO (nminFilterO_tame hc _ _ _ _ _ _) fun _ _ => nminCollectO_tame hc n xs _ _ _
      · exact nminCollectO_tame hc n xs _ _ _
    unfold nminCollectO
    cases limit with
    | none => exact keep st
    | some l =>
      refine Tame.bindO (hc x l st) fun c s => ?_
      split
      · exact keep s
      · exact nminCollectO_tame hc n xs _ _ _

theorem strictPairsO_go_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (x : Value) :
    ∀ (ys : List Value) (st : St), Tame Conv (fun inv => strictPairsO.go (cmp inv) x ys st)
  | [], _ => Tame.const _
  | y :: ys, st => by
    simp only [strictPairsO.go]
    refine Tame.bindO (hc x y st) fun c s => Tame.bindO (hc y x s) fun d s2 => ?_
    split
    · exact strictPairsO_go_tame hc x ys s2
    · exact Tame.const _

theorem strictPairsO_tame {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) :
    ∀ (xs : List Value) (st : St), Tame Conv (fun inv => strictPairsO (cmp inv) xs st)
  | [], _ => Tame.const _
  | x :: xs, st => by
    simp only [strictPairsO]
    refine Tame.bindO (strictPairsO_go_tame hc x xs st) fun b s => ?_
    split
    · exact strictPairsO_tame hc xs s
    · exact Tame.const _

theorem nminRunO_tame (mode : IntMode) {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (rev : Bool) (n : Nat)
    (xs : List Value) (st : St) : Tame Conv (fun inv => nminRunO mode (cmp inv) rev n xs st) := by
  unfold nminRunO
  split
  · exact Tame.const _
  · refine Tame.bindO (nminCollectO_tame (revSignO_tame (pureSignO_tame hc) rev) n xs [] none st) fun buf s => ?_
    refine Tame.bindO (sortAnyO_tame (pureSignO_tame hc) buf s) fun ys s2 => ?_
    refine Tame.bindO ?_ fun _ _ => Tame.const _
    split
    · exact Tame.const _
    · exact strictPairsO_tame (pureSignO_tame hc) ys s2

theorem nminByO_tame (mode : IntMode) {cmp : Invoke → Value → Value → St → Outcome Int} (hc : TameCmp cmp) (rev : Bool) (n : Nat)
    (ks xs : List Value) (st : St) : Tame Conv (fun inv => nminByO mode (cmp inv) rev n ks xs st) :=
  Tame.bindO (nminRunO_tame mode (cmpKeyO_tame hc ks) rev n _ st) fun _ _ => Tame.const _

theorem cmpSignO_tame (mode : IntMode) (x y r : Value) (st : St) : Tame Conv (fun inv => cmpSignO mode inv x y r st) := by
  unfold cmpSignO
  split
  all_goals first
    | exact Tame.const _
    | skip
  refine Tame.bindO (binopD_tame _ _ _ _ _) fun b s => ?_
  split
  · exact Tame.const _
  · exact Tame.bindO (binopD_tame _ _ _ _ _) fun _ _ => Tame.const _

theorem arrCmpO_tame (keep : Heap → Bool) {cmp : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp cmp) :
    ∀ (xs ys : List Value) (st : St), Tame Conv (fun inv => arrCmpO keep (cmp inv) xs ys st)
  | x :: xs, y :: ys, st => by
    simp only [arrCmpO]
    refine Tame.bindO (hc x y st) fun r s => ?_
    split
    · split
      · exact arrCmpO_tame keep hc xs ys s
      · exact Tame.const _
    · exact Tame.const _
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => Tame.const _

/-- `to_str` か、なければ逆向きの `<=>` を呼ぶ文字列の `<=>`。 -/
theorem strCmpO_tame (mode : IntMode) (s : String) (vs : List Value) (st : St) : Tame Conv (fun inv => strCmpO mode inv s vs st) := by
  unfold strCmpO
  split
  · rename_i w
    split
    · exact primSendO_tame _ _ _ _ _
    · rename_i c _
      refine Tame.comp (cA := fun r => r ≠ (none : Option (Outcome Value)) → ∀ o, r = some o → Conv o)
        (Φ := fun inv => convCallO mode inv c "to_str" w st)
        (K := fun inv r => match r with
          | some (.ok r, st1) =>
            (match convStr? st1.heap r with
            | some t => liftE st1 (spaceshipL mode (.str s) [.str t])
            | none => (.error (.outOfModel "String#<=> with an object whose to_str does not return a String"), st1))
          | some e => e
          | none =>
            match inv (methodKey c "<=>") [w, .str s] st with
            | (.ok (.int n), st1) => (.ok (.int (if n < 0 then 1 else if n = 0 then 0 else -1)), st1)
            | (.ok .nil, st1) => (.ok .nil, st1)
            | (.ok _, st1) => (.error (.outOfModel "String#<=> with an object whose <=> returns a value other than an Integer or nil"), st1)
            | (.error e, st1) => if missingMethod mode (methodKey c "<=>") = e then (.ok .nil, st1) else (.error e, st1))
        ?_ ?_ ?_
      · refine Tame.post (fun r => convCallO mode (fun _ _ _ => r) c "to_str" w st) (Tame.call (methodKey c "to_str") [w] st) ?_
        rintro ⟨r, s⟩ h hr
        simp only at hr
        subst hr
        exact h (by simp [convCallO]) _ rfl rfl
      · intro r
        split
        · exact Tame.const _
        · exact Tame.const _
        · refine Tame.post (fun r => match r with
            | (.ok (.int n), st1) => ((.ok (.int (if n < 0 then 1 else if n = 0 then 0 else -1)), st1) : Outcome Value)
            | (.ok .nil, st1) => (.ok .nil, st1)
            | (.ok _, st1) => (.error (.outOfModel "String#<=> with an object whose <=> returns a value other than an Integer or nil"), st1)
            | (.error e, st1) => if missingMethod mode (methodKey c "<=>") = e then (.ok .nil, st1) else (.error e, st1))
            (Tame.call (methodKey c "<=>") [w, .str s] st) ?_
          rintro ⟨r, s⟩ h hr
          simp only at hr
          subst hr
          simp only [missingMethod_ne_fuel, ite_false] at h
          exact h rfl
      · rintro inv r h - ⟨o, s⟩ rfl
        cases o with
        | ok v => simp [Conv]
        | error e => exact h
  · exact primSendO_tame _ _ _ _ _

theorem cmpSendO_tame (mode : IntMode) : ∀ n, TameCmp (fun inv => cmpSendO mode inv n)
  | 0, _, _, _ => Tame.const _
  | n + 1, x, y, st => by
    simp only [cmpSendO]
    repeat' split
    all_goals first
      | exact Tame.const _
      | exact arrCmpO_tame _ (cmpSendO_tame mode n) _ _ _
      | exact strRefSendO_tame _ _ _ _ _
      | exact Tame.call _ _ _
      | exact strCmpO_tame _ _ _ _
      | exact primSendO_tame _ _ _ _ _

theorem cmpAnyO_tame (mode : IntMode) : TameCmp (fun inv => cmpAnyO mode inv) := fun x y st =>
  Tame.bindO (cmpSendO_tame mode _ x y st) fun _ _ => cmpSignO_tame _ _ _ _ _

/-- 計算し直すもとの結果 `Φ` は、fuel 切れをそのまま残す。 -/
theorem aryOrderO_tame (mode : IntMode) (a : Nat) (f : String) (vs : List Value) {Φ : Invoke → Outcome Value} (h : Tame Conv Φ) (st : St) :
    Tame Conv (fun inv => aryOrderO mode inv a f vs (Φ inv) st) := by
  have hc := cmpAnyO_tame mode
  refine Tame.comp (K := fun inv r => aryOrderO mode inv a f vs r st) h (fun r => ?_) fun inv r h => ?_
  · unfold aryOrderO
    split
    · repeat' split
      all_goals first
        | exact Tame.const _
        | exact Tame.bindO (sortAnyO_tame hc _ _) fun _ _ => Tame.const _
        | exact sortBangO_tame _ _ _ (sortAnyO_tame hc _ _)
        | exact Tame.bindO (sortKeysO_tame hc _ _ _) fun _ _ => Tame.const _
        | exact Tame.bindO (nminRunO_tame _ hc _ _ _ _) fun _ _ => Tame.const _
        | exact pickAnyO_tame hc _ _ _ _
    · exact Tame.const _
  · obtain ⟨r, s⟩ := r
    intro hr
    simp only at hr
    subst hr
    exact h rfl

theorem objOrderO_tame (mode : IntMode) (a : Nat) (op : String) (ks n : Value) (st : St) :
    Tame Conv (fun inv => objOrderO mode inv a op ks n st) := by
  have hc := cmpAnyO_tame mode
  unfold objOrderO
  dsimp only
  repeat' split
  all_goals first
    | exact aryOrderO_tame _ _ _ _ (Tame.call _ _ _) _
    | exact aryOrderO_tame mode a "sort!" [] (Φ := fun inv => bindO (inv (methodKey "Array" "%obj_sort_t") [.ref "Array" a] st)
        fun v st1 => arraySendO mode a "replace" [v] st1) (Tame.bindO (Tame.call _ _ _) fun _ _ => Tame.const _) st
    | exact Tame.bindO (nminRunO_tame _ hc _ _ _ _) fun _ _ => Tame.const _
    | exact Tame.bindO (nminByO_tame _ hc _ _ _ _ _) fun _ _ => Tame.const _
    | exact Tame.const _

theorem aryObjSendO_tame (mode : IntMode) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Tame Conv (fun inv => aryObjSendO mode inv a f vs st) := by
  unfold aryObjSendO
  repeat' split
  all_goals first
    | exact objOrderO_tame _ _ _ _ _ _
    | exact objCmpO_tame _ _
    | exact Tame.call _ _ _
    | exact aryOrderO_tame _ _ _ _ (Tame.const _) _

/-! ### Kernel の変換関数がユーザーのオブジェクトのメソッドを呼ぶところ（`convChain`。docs/decisions/2026-12-14-kernel-conversions-more.md） -/

/-- 手順の関数が、fuel 切れの結果をそのまま終わりにすること。 -/
def ConvStepsFuel (steps : List (String × (Option (Outcome Value) → St → ConvStep))) : Prop :=
  ∀ p ∈ steps, ∀ s s0, p.2 (some (.error .outOfFuel, s)) s0 = .inl (.error .outOfFuel, s)

theorem ConvStepsFuel.tail {p : String × (Option (Outcome Value) → St → ConvStep)} {steps}
    (h : ConvStepsFuel (p :: steps)) : ConvStepsFuel steps := fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- 結果が fuel 切れでなければ、最初のメソッドの呼び出しも fuel 切れでない。 -/
theorem conv_of_convChain {mode : IntMode} {inv : String → List Value → St → Outcome Value} {c : String} {v : Value}
    {f : String} {k : Option (Outcome Value) → St → ConvStep} {steps} {last : St → Outcome Value} {st : St}
    (hk : ConvStepsFuel ((f, k) :: steps)) (h : Conv (convChain mode inv c v ((f, k) :: steps) last st)) :
    Conv (inv (methodKey c f) [v] st) := by
  unfold Conv at h ⊢
  intro he
  apply h
  rcases hinv : inv (methodKey c f) [v] st with ⟨r, s⟩
  simp only [hinv] at he
  subst he
  have hcall : convCallO mode inv c f v st = some (.error .outOfFuel, s) := by
    unfold convCallO; rw [hinv]
  have hk0 : k (some (.error .outOfFuel, s)) st = .inl (.error .outOfFuel, s) := hk (f, k) List.mem_cons_self s st
  simp only [convChain, hcall, hk0]

theorem convChain_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {c : String} {v : Value}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) :
    ∀ (steps : List (String × (Option (Outcome Value) → St → ConvStep))) (last : St → Outcome Value) (st : St),
      ConvStepsFuel steps → Conv (convChain mode inv c v steps last st) →
      convChain mode inv' c v steps last st = convChain mode inv c v steps last st
  | [], _, _, _, _ => rfl
  | (f, k) :: steps, last, st, hk, h => by
    have hcall : convCallO mode inv' c f v st = convCallO mode inv c f v st := by
      unfold convCallO; rw [hi _ _ _ (conv_of_convChain hk h)]
    simp only [convChain, hcall] at h ⊢
    split
    · rfl
    · rename_i s hs
      rw [hs] at h
      exact convChain_congr hi steps last s hk.tail h

theorem convChain_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {c : String} {v : Value}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s)) :
    ∀ (steps : List (String × (Option (Outcome Value) → St → ConvStep))) (last : St → Outcome Value) (st : St),
      ConvStepsFuel steps → Conv (convChain mode inv c v steps last st) →
      Eventually (fun F => convChain mode (I F) c v steps last st = convChain mode inv c v steps last st)
  | [], _, _, _, _ => Eventually.of fun _ => rfl
  | (f, k) :: steps, last, st, hk, h => by
    have hcall : Eventually (fun F => convCallO mode (I F) c f v st = convCallO mode inv c f v st) :=
      (hi _ _ _ (conv_of_convChain hk h)).mono fun F hF => by unfold convCallO; rw [hF]
    cases hks : k (convCallO mode inv c f v st) st with
    | inl o => exact hcall.mono fun F hF => by simp only [convChain, hF, hks]
    | inr s =>
      have h' : Conv (convChain mode inv c v steps last s) := by simpa only [convChain, hks] using h
      exact (hcall.and (convChain_eventually hi steps last s hk.tail h')).mono fun F ⟨h1, h2⟩ => by
        simp only [convChain, h1, hks, h2]

/-- `userConvO` の手順は、どれも fuel 切れをそのまま終わりにする。 -/
theorem userConvO_eq_chain (mode : IntMode) (inv : String → List Value → St → Outcome Value) (kind : String) (exc : Bool)
    (c : String) (v : Value) (rest : List Value) (st : St) :
    (∃ steps last, ConvStepsFuel steps ∧ ∀ inv' : String → List Value → St → Outcome Value,
        userConvO mode inv' kind exc c v rest st = convChain mode inv' c v steps last st) ∨
      ∀ inv' : String → List Value → St → Outcome Value,
        userConvO mode inv' kind exc c v rest st = userConvO mode inv kind exc c v rest st := by
  unfold userConvO
  split
  · refine .inl ⟨_, _, ?_, fun _ => rfl⟩
    intro p hp s s0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> cases exc <;> rfl
  · split
    · refine .inl ⟨_, _, ?_, fun _ => rfl⟩
      intro p hp s s0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> cases exc <;> rfl
    · refine .inl ⟨_, _, ?_, fun _ => rfl⟩
      intro p hp s s0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> cases exc <;> rfl
  all_goals first
    | exact .inr fun _ => rfl
    | refine .inl ⟨_, _, ?_, fun _ => rfl⟩
      intro p hp s s0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases exc <;> rfl

theorem userConvO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {kind : String}
    {exc : Bool} {c : String} {v : Value} {rest : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (userConvO mode inv kind exc c v rest st)) :
    userConvO mode inv' kind exc c v rest st = userConvO mode inv kind exc c v rest st := by
  rcases userConvO_eq_chain mode inv kind exc c v rest st with ⟨steps, last, hk, he⟩ | he
  · rw [he] at h; rw [he, he]; exact convChain_congr hi steps last st hk h
  · exact he inv'

theorem userConvO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {kind : String} {exc : Bool} {c : String} {v : Value}
    {rest : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (userConvO mode inv kind exc c v rest st)) :
    Eventually (fun F => userConvO mode (I F) kind exc c v rest st = userConvO mode inv kind exc c v rest st) := by
  rcases userConvO_eq_chain mode inv kind exc c v rest st with ⟨steps, last, hk, he⟩ | he
  · rw [he] at h
    exact (convChain_eventually hi steps last st hk h).mono fun F hF => by rw [he, he, hF]
  · exact Eventually.of fun F => he (I F)

/-! ### 入れ子の中のオブジェクトの `==`（docs/decisions/2026-12-27-object-identity.md） -/

theorem nestAllO_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (h : Heap) (a b : Nat) :
    ∀ (ps : List (Value × Value)) (st : St), Tame Conv (fun inv => nestAllO (eq inv) h a b ps st)
  | [], _ => Tame.const _
  | (x, y) :: r, st => by
    simp only [nestAllO]
    refine Tame.bindO (hc x y st) fun t s => ?_
    repeat' split
    all_goals first | exact nestAllO_tame hc h a b r s | exact Tame.const _

theorem nestHashO_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (a b : Nat) (es fs : List (Value × Value))
    (st : St) : Tame Conv (fun inv => nestHashO (eq inv) a b es fs st) := by
  unfold nestHashO
  split
  · exact Tame.bindO (nestAllO_tame hc _ _ _ _ _) fun _ _ => Tame.const _
  · exact Tame.const _

theorem nestEqO_tame (mode : IntMode) : ∀ n, TameCmp (fun inv => nestEqO mode inv n)
  | 0, _, _, _ => Tame.const _
  | n + 1, v, w, st => by
    have hc : TameCmp (fun inv x y s =>
        if (match x with | .ref _ _ => decide (x = y) | _ => false) = true then (Except.ok (.bool true), s) else nestEqO mode inv n x y s) := by
      intro x y s
      dsimp only
      repeat' split
      all_goals first | exact Tame.const _ | exact nestEqO_tame mode n _ _ s
    simp only [nestEqO]
    repeat' split
    all_goals first
      | exact Tame.const _
      | exact binopD_tame _ _ _ _ _
      | exact Tame.call _ _ _
      | exact nestAllO_tame hc _ _ _ _ _
      | exact nestHashO_tame hc _ _ _ _ _

theorem nestSameEqO_tame (mode : IntMode) : TameCmp (fun inv => nestSameEqO mode inv) := by
  intro v w st
  unfold nestSameEqO
  dsimp only
  repeat' split
  all_goals first | exact Tame.const _ | exact nestEqO_tame mode _ _ _ st

theorem arrLiveRun_tame {cmp : Invoke → Value → St → Outcome Value} (hc : ∀ e st, Tame Conv (fun inv => cmp inv e st)) (a : Nat)
    (want rev : Bool) : ∀ (n stop i : Nat) (st : St), Tame Conv (fun inv => arrLiveRun (cmp inv) a want rev n stop i st)
  | 0, _, _, _ => Tame.const _
  | n + 1, stop, i, st => by
    simp only [arrLiveRun]
    split
    · exact Tame.const _
    · refine Tame.bindO (hc _ st) fun t s => ?_
      repeat' split
      all_goals first
        | exact Tame.const _
        | exact Tame.bindO (arrLiveRun_tame hc a want rev n _ _ s) fun _ _ => Tame.const _
        | exact arrLiveRun_tame hc a want rev n _ _ s

theorem arrLiveAssoc_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (a : Nat) (x : Value) (part : Nat) :
    ∀ (n i : Nat) (st : St), Tame Conv (fun inv => arrLiveAssoc (eq inv) a x part n i st)
  | 0, _, _ => Tame.const _
  | n + 1, i, st => by
    simp only [arrLiveAssoc]
    split
    · exact Tame.const _
    · split
      · exact arrLiveAssoc_tame hc a x part n _ st
      · refine Tame.bindO (hc _ x st) fun t s => ?_
        split
        · exact Tame.const _
        · exact arrLiveAssoc_tame hc a x part n _ s

theorem arrLiveDelete_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (a : Nat) (x miss : Value) :
    ∀ (n i k : Nat) (v : Value) (st : St), Tame Conv (fun inv => arrLiveDelete (eq inv) a x miss n i k v st)
  | 0, _, _, _, _ => Tame.const _
  | n + 1, i, k, v, st => by
    simp only [arrLiveDelete]
    split
    · exact Tame.const _
    · split
      · exact Tame.const _
      · refine Tame.bindO (hc _ x st) fun t s => ?_
        split
        · exact arrLiveDelete_tame hc a x miss n _ _ _ s
        · exact Tame.bindO (Tame.const _) fun _ s2 => arrLiveDelete_tame hc a x miss n _ _ _ s2

theorem nestFindRun_tame (mode : IntMode) (h : Heap) (a : Nat) (x : Value) (flip want : Bool)
    {live : Invoke → Nat → Nat → St → Outcome (List (Value × Nat))} (hl : ∀ s i st, Tame Conv (fun inv => live inv s i st)) :
    ∀ (ps : List (Value × Value × Nat)) (stop : Nat) (st : St),
      Tame Conv (fun inv => nestFindRun mode inv h a x flip want (live inv) stop ps st)
  | [], _, _ => Tame.const _
  | (e, y, i) :: r, stop, st => by
    simp only [nestFindRun]
    refine Tame.bindO ?_ fun t s => ?_
    · split
      · exact nestSameEqO_tame mode x e st
      · exact nestSameEqO_tame mode e x st
    · split
      · split
        · exact Tame.const _
        · refine Tame.bindO ?_ fun _ _ => Tame.const _
          split
          · exact nestFindRun_tame mode h a x flip want hl r _ s
          · exact hl _ _ _
      · split
        · exact nestFindRun_tame mode h a x flip want hl r _ s
        · exact hl _ _ _

theorem nestAssocRun_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (h : Heap) (a : Nat) (x : Value) (n : Nat) :
    ∀ (rows : List Value) (st : St), Tame Conv (fun inv => nestAssocRun (eq inv) h a x n rows st)
  | [], _ => Tame.const _
  | row :: r, st => by
    simp only [nestAssocRun]
    split
    · exact nestAssocRun_tame hc h a x n r st
    · refine Tame.bindO (hc _ x st) fun t s => ?_
      split
      · exact Tame.const _
      · split
        · exact nestAssocRun_tame hc h a x n r s
        · exact arrLiveAssoc_tame hc a x n _ _ s

theorem arrDeleteRun_tame {eq : Invoke → Value → Value → St → Outcome Value} (hc : TameCmp eq) (a : Nat) (x miss : Value) (xs : List Value) :
    ∀ (r ks : List Value) (last : Option Value) (st : St), Tame Conv (fun inv => arrDeleteRun (eq inv) a x miss xs r ks last st)
  | [], _, none, _ => Tame.const _
  | [], _, some _, _ => Tame.const _
  | e :: r, ks, last, st => by
    simp only [arrDeleteRun]
    refine Tame.bindO (hc e x st) fun t s => ?_
    split
    · split
      · exact arrLiveDelete_tame hc a x miss _ _ _ _ s
      · exact Tame.bindO (Tame.const _) fun _ s2 => arrLiveDelete_tame hc a x miss _ _ _ _ s2
    · repeat' split
      all_goals first
        | exact Tame.const _
        | exact arrDeleteRun_tame hc a x miss xs r _ _ _

/-- `nestFindO` の、配列が途中で変わった後の続き。 -/
theorem nestLive_tame (mode : IntMode) (x : Value) (a : Nat) (flip want rev : Bool) (n s i : Nat) (st : St) :
    Tame Conv (fun inv => arrLiveRun (fun e s => if flip then nestSameEqO mode inv x e s else nestSameEqO mode inv e x s) a want rev n s i st) :=
  arrLiveRun_tame (cmp := fun inv e s => if flip then nestSameEqO mode inv x e s else nestSameEqO mode inv e x s)
    (fun e st => by cases flip <;> exact nestSameEqO_tame mode _ _ st) a want rev n s i st

theorem nestFindO_tame (mode : IntMode) (f : String) (r x : Value) (st : St) : Tame Conv (fun inv => nestFindO mode inv f r x st) := by
  unfold nestFindO
  repeat' split
  all_goals first
    | exact Tame.const _
    | exact Tame.bindO (nestFindRun_tame mode _ _ _ _ _ (nestLive_tame mode _ _ _ _ _ _) _ _ _) fun _ _ => Tame.const _
    | exact Tame.bindO (nestFindRun_tame mode _ _ _ _ _
        (live := fun _ _ _ s => (.error (.outOfModel "== that changes the Hash being searched"), s)) (fun _ _ _ => Tame.const _) _ _ _) fun _ _ => Tame.const _
    | exact nestAssocRun_tame (nestSameEqO_tame mode) _ _ _ _ _ _
    | exact arrDeleteRun_tame (nestSameEqO_tame mode) _ _ _ _ _ _ _ _

theorem nestEqlO_tame : ∀ (n : Nat) (stk : List (Nat × Nat)), TameCmp (fun inv => nestEqlO inv n stk)
  | 0, _, _, _, _ => Tame.const _
  | n + 1, stk, v, w, st => by
    have hc : ∀ p : Nat × Nat, TameCmp (fun inv x y s =>
        if (match x with | .ref _ _ => decide (x = y) | _ => false) = true then (Except.ok (.bool true), s) else nestEqlO inv n (p :: stk) x y s) := by
      intro p x y s
      dsimp only
      repeat' split
      all_goals first | exact Tame.const _ | exact nestEqlO_tame n _ _ _ s
    simp only [nestEqlO]
    repeat' split
    all_goals first
      | exact Tame.const _
      | exact Tame.call _ _ _
      | exact nestAllO_tame (hc _) _ _ _ _ _
      | exact nestHashO_tame (hc _) _ _ _ _ _

theorem rehashO_tame (a : Nat) (es : List (Value × Value)) (d : Value) (st : St) : Tame Conv (fun inv => rehashO inv a es d st) := by
  unfold rehashO
  dsimp only
  repeat' split
  all_goals first | exact Tame.const _ | exact hashFillO_tame _ _ _

theorem nestConvO_tame (mode : IntMode) (k : String) (vs : List Value) (st : St) : Tame Conv (fun inv => nestConvO mode inv k vs st) := by
  unfold nestConvO
  repeat' split
  all_goals first
    | exact Tame.const _
    | exact nestEqO_tame mode _ _ _ _
    | exact nestFindO_tame mode _ _ _ _
    | exact nestEqlO_tame _ _ _ _ _
    | exact rehashO_tame _ _ _ _

theorem inspectConvO_tame (v : Value) (st : St) : Tame Conv (fun inv => inspectConvO inv v st) :=
  Tame.bindO (fun _ _ hi h => showO_eventually (fun g ws s hc =>
    Tame.bindO (K := fun _ r s1 => liftE s1 (markAddrE s1.heap r ws))
      (Tame.call g ws s) (fun _ _ => Tame.const _) _ _ hi hc) _ _ _ _ h) fun _ _ => Tame.const _

theorem rootInspectO_tame (v : Value) (st : St) : Tame Conv (fun inv => rootInspectO inv v st) := by
  unfold rootInspectO
  dsimp only
  repeat' split
  all_goals first
    | exact Tame.const _
    | exact Tame.bindO (fun _ _ hi h => mapShowO_eventually (fun _ _ hc => showO_eventually hi _ _ _ _ hc) _ _ h) fun _ _ => Tame.const _

theorem inspectOutO_tame (n : Nat) (v : Value) (st : St) :
    Tame Conv (fun inv => bindO (showO inv n [] v st) (fun t st1 => ((.ok (.str t), st1) : Outcome Value))) :=
  Tame.bindO (fun _ _ hi h => showO_eventually hi _ _ _ _ h) fun _ _ => Tame.const _

theorem toSConvO_tame (v : Value) (st : St) : Tame Conv (fun inv => toSConvO inv v st) := by
  unfold toSConvO
  split
  · exact Tame.bindO (Tame.call _ _ _) fun _ _ => Tame.const _
  · split
    · exact inspectConvO_tame _ _
    · exact inspectConvO_tame _ _
    · exact Tame.const _

theorem convO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (convO mode inv vs st)) :
    convO mode inv' vs st = convO mode inv vs st := by
  unfold convO at h ⊢
  split
  · rename_i k v rest
    split
    · rename_i kind exc c hk hc
      simp only [hk, hc] at h
      exact userConvO_congr hi h
    · split
      · rename_i r hr
        simp only [hr] at h
        exact hi _ _ _ h
      · rename_i hr
        simp only [hr] at h
        split
        · rename_i hn
          simp only [hn] at h
          exact hi _ _ _ h
        · rename_i hn
          simp only [hn] at h
          by_cases hk : k = "%inspect"
          · simp only [hk, ite_true] at h ⊢
            exact (inspectConvO_tame _ _).congr hi h
          · simp only [hk, ite_false] at h ⊢
            by_cases hkr : k = "%root_inspect"
            · simp only [hkr, ite_true] at h ⊢
              exact (rootInspectO_tame _ _).congr hi h
            simp only [hkr, ite_false] at h ⊢
            by_cases hk3 : k = "%inspect_out"
            · simp only [hk3, ite_true] at h ⊢
              exact (inspectOutO_tame _ _ _).congr hi h
            simp only [hk3, ite_false] at h ⊢
            by_cases hk4 : k = "%inspect_only"
            · simp only [hk4, ite_true] at h ⊢
            simp only [hk4, ite_false] at h ⊢
            by_cases hk5 : k = "%to_s"
            · simp only [hk5, ite_true] at h ⊢
              exact (toSConvO_tame _ _).congr hi h
            simp only [hk5, ite_false] at h ⊢
            split
            · rename_i hk'
              simp only [hk', ite_true] at h
              exact (hashConvO_tame mode _ _ _).congr hi h
            · rename_i hk'
              simp only [hk', ite_false, Bool.false_eq_true] at h
              split
              · rename_i hk2
                simp only [hk2, ite_true] at h
                exact (nestConvO_tame mode _ _ _).congr hi h
              · rfl
  · rfl
  · rfl

theorem convO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (convO mode inv vs st)) :
    Eventually (fun F => convO mode (I F) vs st = convO mode inv vs st) := by
  unfold convO at h ⊢
  split
  · rename_i k v rest
    split
    · rename_i kind exc c hk hc
      simp only [hk, hc] at h
      exact userConvO_eventually hi h
    · split
      · rename_i r hr
        simp only [hr] at h
        exact hi _ _ _ h
      · rename_i hr
        simp only [hr] at h
        split
        · rename_i hn
          simp only [hn] at h
          exact hi _ _ _ h
        · rename_i hn
          simp only [hn] at h
          by_cases hk : k = "%inspect"
          · simp only [hk, ite_true] at h ⊢
            exact (inspectConvO_tame _ _).eventually hi h
          · simp only [hk, ite_false] at h ⊢
            by_cases hkr : k = "%root_inspect"
            · simp only [hkr, ite_true] at h ⊢
              exact (rootInspectO_tame _ _).eventually hi h
            simp only [hkr, ite_false] at h ⊢
            by_cases hk3 : k = "%inspect_out"
            · simp only [hk3, ite_true] at h ⊢
              exact (inspectOutO_tame _ _ _).eventually hi h
            simp only [hk3, ite_false] at h ⊢
            by_cases hk4 : k = "%inspect_only"
            · simp only [hk4, ite_true] at h ⊢
              exact Eventually.of fun _ => trivial
            simp only [hk4, ite_false] at h ⊢
            by_cases hk5 : k = "%to_s"
            · simp only [hk5, ite_true] at h ⊢
              exact (toSConvO_tame _ _).eventually hi h
            simp only [hk5, ite_false] at h ⊢
            split
            · rename_i hk'
              simp only [hk', ite_true] at h
              exact (hashConvO_tame mode _ _ _).eventually hi h
            · rename_i hk'
              simp only [hk', ite_false, Bool.false_eq_true] at h
              split
              · rename_i hk2
                simp only [hk2, ite_true] at h
                exact (nestConvO_tame mode _ _ _).eventually hi h
              · exact Eventually.of fun _ => rfl
  · exact Eventually.of fun _ => rfl
  · exact Eventually.of fun _ => rfl

theorem rbEqualO_tame (mode : IntMode) (e x : Value) (st : St) : Tame Conv (fun inv => rbEqualO mode inv e x st) := by
  unfold rbEqualO
  repeat' split
  all_goals first | exact binopD_tame _ _ _ _ _ | exact Tame.const _

theorem arrSearchRun_tame (mode : IntMode) (a : Nat) (xs : List Value) (x : Value) (first rev : Bool) :
    ∀ (ps : List ((Value × Value) × Nat)) (st : St), Tame Conv (fun inv => arrSearchRun mode inv a xs x first rev ps st)
  | [], _ => Tame.const _
  | ((e, y), i) :: r, st => by
    have hm : ∀ (N : Nat) s, Tame Conv (fun inv => if arrGetF s.heap a = some xs then arrSearchRun mode inv a xs x first rev r s
        else arrLiveRun (fun e s => rbEqualO mode inv e x s) a true rev liveFuel N i s) := fun N s => by
      split
      · exact arrSearchRun_tame mode a xs x first rev r s
      · exact arrLiveRun_tame (cmp := fun inv e s => rbEqualO mode inv e x s) (fun e st => rbEqualO_tame mode e x st) _ _ _ _ _ _ _
    simp only [arrSearchRun]
    refine Tame.bindO (rbEqualO_tame mode e x st) fun b s => ?_
    split
    · split
      · exact Tame.const _
      · exact Tame.bindO (hm _ s) fun _ _ => Tame.const _
    · exact hm _ s

theorem arrSearchO_tame (mode : IntMode) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Tame Conv (fun inv => arrSearchO mode inv a f vs st) := by
  unfold arrSearchO
  split
  · dsimp only
    split
    · exact nestAssocRun_tame (eq := fun inv => rbEqualO mode inv) (rbEqualO_tame mode) _ _ _ _ _ _
    · split
      · exact arrDeleteRun_tame (eq := fun inv => rbEqualO mode inv) (rbEqualO_tame mode) _ _ _ _ _ _ _ _
      · exact Tame.bindO (arrSearchRun_tame _ _ _ _ _ _ _ _) fun _ _ => Tame.const _
  · repeat' split
    all_goals first | exact Tame.const _ | exact cmpSendO_tame _ _ _ _ _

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
    by_cases hA : c = "Array"
    · subst hA
      simp only [ite_true] at h ⊢
      by_cases hf : enumFallback "Array" f false = true
      · simp only [hf, ite_true] at h ⊢
        exact hi _ _ _ h
      · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hm : f = "min" ∨ f = "max" ∨ f = "sort" ∨ f = "sort!" ∨ f = "%sort_by" ∨ f = "%obj_cmp"
        · simp only [hm, ite_true] at h ⊢
          exact (aryObjSendO_tame mode a f vs st).congr hi h
        · simp only [hm, ite_false] at h ⊢
          split
          · rename_i hs
            simp only [hs, ite_true] at h
            exact (arrSearchO_tame mode a f vs st).congr hi h
          · rfl
    · simp only [hA, ite_false] at h ⊢
      by_cases hH : c = "Hash"
      · subst hH
        simp only [ite_true] at h ⊢
        by_cases hf : enumFallback "Hash" f false = true
        · simp only [hf, ite_true] at h ⊢
          exact hi _ _ _ h
        · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
          split
          · rename_i hk
            simp only [hk, ite_true] at h
            exact (hashOwnKeyO_tame a f vs st).congr hi h
          · rfl
      · simp only [hH, ite_false] at h ⊢
        split
        · rename_i hp
          subst hp
          simp only [ite_true] at h ⊢
          exact procSendO_congr hi h
        · rename_i hp
          simp only [hp, ite_false] at h
          split
          · rename_i hS
            subst hS
            simp only [ite_true] at h
            exact strRefSendO_congr hi h
          · rename_i hS
            simp only [hS, ite_false] at h
            split
            · rfl
            · rename_i ha'
              simp only [ha', ite_false] at h
              split
              · rfl
              · rename_i hf
                simp only [hf, ite_false] at h
                exact hi _ _ _ h
  | str s =>
    simp only at h ⊢
    split
    · rename_i hr
      simp only [hr, ite_true] at h
      exact strSendO_congr hi h
    rename_i hr
    simp only [hr, Bool.false_eq_true, ite_false] at h
    split
    · rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · rename_i hg
        simp only [hg, and_self, ite_true] at h
        exact hi _ _ _ h
      · rename_i hg
        simp only [hg, ite_false] at h
        split
        · rename_i hs
          simp only [hs, ite_true] at h
          exact (strCmpO_tame mode s vs st).congr hi h
        · rename_i hs
          simp only [hs, ite_false] at h
          exact primSendO_congr hi h
  | range x y z =>
    simp only at h ⊢
    by_cases hf : (enumFallback "Range" f false || rangeNArg f vs) = true
    · simp only [hf, ite_true] at h ⊢
      exact hi _ _ _ h
    · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
      exact primSendO_congr hi h
  | frange x y z =>
    simp only at h ⊢
    by_cases hf : (frangeFallback y f && !(x.isStr && decide (f = "step")) || rangeNArg f vs) = true
    · simp only [hf, ite_true] at h ⊢
      exact hi _ _ _ h
    · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
      by_cases hs : (x.isStr && decide (f = "step")) = true
      · simp only [hs, ite_true] at h ⊢
        exact hi _ _ _ h
      · simp only [hs, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hr : rangeStrArg f vs = true
        · simp only [hr, ite_true] at h ⊢
          exact primSendO_congr hi h
        · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
          exact primSendO_congr hi h
  | nil =>
    simp only at h ⊢
    by_cases hf : (f = "to_a" ∨ f = "to_h" ∨ f = "%conv")
    · simp only [hf, ite_true] at h ⊢
      split
      · rename_i hc
        simp only [hc, ite_true] at h
        exact convO_congr hi h
      · rfl
    · simp only [hf, ite_false] at h ⊢
      exact primSendO_congr hi h
  | _ => exact primSendO_congr hi h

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
    by_cases hA : c = "Array"
    · subst hA
      simp only [ite_true] at h ⊢
      by_cases hf : enumFallback "Array" f false = true
      · simp only [hf, ite_true] at h ⊢
        exact hi _ _ _ h
      · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hm : f = "min" ∨ f = "max" ∨ f = "sort" ∨ f = "sort!" ∨ f = "%sort_by" ∨ f = "%obj_cmp"
        · simp only [hm, ite_true] at h ⊢
          exact (aryObjSendO_tame mode a f vs st).eventually hi h
        · simp only [hm, ite_false] at h ⊢
          split
          · rename_i hs
            simp only [hs, ite_true] at h
            exact (arrSearchO_tame mode a f vs st).eventually hi h
          · exact Eventually.of fun _ => rfl
    · simp only [hA, ite_false] at h ⊢
      by_cases hH : c = "Hash"
      · subst hH
        simp only [ite_true] at h ⊢
        by_cases hf : enumFallback "Hash" f false = true
        · simp only [hf, ite_true] at h ⊢
          exact hi _ _ _ h
        · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
          split
          · rename_i hk
            simp only [hk, ite_true] at h
            exact (hashOwnKeyO_tame a f vs st).eventually hi h
          · exact Eventually.of fun _ => rfl
      · simp only [hH, ite_false] at h ⊢
        split
        · rename_i hp
          subst hp
          simp only [ite_true] at h ⊢
          exact procSendO_eventually hi h
        · rename_i hp
          simp only [hp, ite_false] at h
          split
          · rename_i hS
            subst hS
            simp only [ite_true] at h
            exact strRefSendO_eventually hi h
          · rename_i hS
            simp only [hS, ite_false] at h
            split
            · exact Eventually.of fun _ => rfl
            · rename_i ha'
              simp only [ha', ite_false] at h
              split
              · exact Eventually.of fun _ => rfl
              · rename_i hf
                simp only [hf, ite_false] at h
                exact hi _ _ _ h
  | str s =>
    simp only at h ⊢
    split
    · rename_i hr
      simp only [hr, ite_true] at h
      exact strSendO_eventually hi h
    rename_i hr
    simp only [hr, Bool.false_eq_true, ite_false] at h
    split
    · exact Eventually.of fun _ => rfl
    · rename_i ha
      simp only [ha, ite_false] at h
      split
      · rename_i hg
        simp only [hg, and_self, ite_true] at h
        exact hi _ _ _ h
      · rename_i hg
        simp only [hg, ite_false] at h
        split
        · rename_i hs
          simp only [hs, ite_true] at h
          exact (strCmpO_tame mode s vs st).eventually hi h
        · rename_i hs
          simp only [hs, ite_false] at h
          exact primSendO_eventually hi h
  | range x y z =>
    simp only at h ⊢
    by_cases hf : (enumFallback "Range" f false || rangeNArg f vs) = true
    · simp only [hf, ite_true] at h ⊢
      exact hi _ _ _ h
    · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
      exact primSendO_eventually hi h
  | frange x y z =>
    simp only at h ⊢
    by_cases hf : (frangeFallback y f && !(x.isStr && decide (f = "step")) || rangeNArg f vs) = true
    · simp only [hf, ite_true] at h ⊢
      exact hi _ _ _ h
    · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢
      by_cases hs : (x.isStr && decide (f = "step")) = true
      · simp only [hs, ite_true] at h ⊢
        exact hi _ _ _ h
      · simp only [hs, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hr : rangeStrArg f vs = true
        · simp only [hr, ite_true] at h ⊢
          exact primSendO_eventually hi h
        · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
          exact primSendO_eventually hi h
  | nil =>
    simp only at h ⊢
    by_cases hf : (f = "to_a" ∨ f = "to_h" ∨ f = "%conv")
    · simp only [hf, ite_true] at h ⊢
      split
      · rename_i hc
        simp only [hc, ite_true] at h
        exact convO_eventually hi h
      · exact Eventually.of fun _ => rfl
    · simp only [hf, ite_false] at h ⊢
      exact primSendO_eventually hi h
  | _ => exact primSendO_eventually hi h

/-- Proc を `&` で渡すレシーバつきの呼び出しは、呼び出し先が（fuel 切れでなければ）等しいなら等しい。 -/
theorem procDispatchO_congr {inv inv' : String → List Value → St → Outcome Value} {v : Value}
    {f : String} {vs : List Value} {pv : Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s) (h : Conv (procDispatchO inv v f vs pv st)) :
    procDispatchO inv' v f vs pv st = procDispatchO inv v f vs pv st := by
  unfold procDispatchO at h ⊢
  cases v with
  | obj c fs =>
    simp only at h ⊢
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
      exact hi _ _ _ h
  | _ => exact hi _ _ _ h

theorem procDispatchO_eventually {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {v : Value} {f : String} {vs : List Value} {pv : Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (h : Conv (procDispatchO inv v f vs pv st)) :
    Eventually (fun F => procDispatchO (I F) v f vs pv st = procDispatchO inv v f vs pv st) := by
  unfold procDispatchO at h ⊢
  cases v with
  | obj c fs =>
    simp only at h ⊢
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
      exact hi _ _ _ h
  | _ => exact hi _ _ _ h

/-! ## ブロックの補題 -/

theorem blockO_congr {ps ls : List String} {run run' : St → Outcome Value} {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → run' s = run s) (h : Conv (blockO ps ls run ws st)) :
    blockO ps ls run' ws st = blockO ps ls run ws st := by
  unfold blockO at h ⊢
  split
  · rename_i hp
    simp only [hp, ite_true] at h
    exact excO_congr (fun h => handleO_congr (hr _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h) h
  · rename_i hp
    rw [ite_eq_right hp] at h
    exact excO_congr (fun h => handleO_congr (hr _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h) h

theorem blockO_eventually {ps ls : List String} {run : St → Outcome Value} {R : Nat → St → Outcome Value}
    {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → Eventually (fun F => R F s = run s)) (h : Conv (blockO ps ls run ws st)) :
    Eventually (fun F => blockO ps ls (R F) ws st = blockO ps ls run ws st) := by
  unfold blockO at h ⊢
  split
  · rename_i hp
    simp only [hp, ite_true] at h
    exact excO_eventually (fun h => handleO_eventually (K := fun _ => _) (KB := fun _ => _) (hr _)
      (fun _ _ _ => Eventually.of fun _ => rfl) (fun _ _ _ => Eventually.of fun _ => rfl) h) h
  · rename_i hp
    rw [ite_eq_right hp] at h
    exact excO_eventually (fun h => handleO_eventually (K := fun _ => _) (KB := fun _ => _) (hr _)
      (fun _ _ _ => Eventually.of fun _ => rfl) (fun _ _ _ => Eventually.of fun _ => rfl) h) h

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

theorem blockLoop_eventually' {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value} {n i : Nat} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (blockLoop blk next i n st)) :
    Eventually (fun F => blockLoop (BLK F) next i F st = blockLoop blk next i n st) := by
  obtain ⟨N, hN⟩ := blockLoop_eventually hb n i st h
  exact ⟨N, fun F hF => hN F F hF hF⟩

/-- ブロックつきの `sum` の繰り返し（`sumLoop`）の `blockLoop_congr`。 -/
theorem sumLoop_congr {chk : List Value → Bool} {blk blk' : List Value → St → Outcome Value} {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' : Nat) (acc : List Value) (i : Nat) (st : St), n ≤ n' → Conv (sumLoop chk blk next acc i n st) →
      sumLoop chk blk' next acc i n' st = sumLoop chk blk next acc i n st
  | 0, _, _, _, _, _, h => absurd rfl h
  | n + 1, n', acc, i, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    simp only [sumLoop] at h ⊢
    cases hx : next i st with
    | none => rfl
    | some x =>
      simp only [hx] at h ⊢
      have hc : Conv (blk [x] st) := fun he => h (by
        rcases hbx : blk [x] st with ⟨r, st1⟩
        simp only [hbx] at he
        subst he
        simp)
      rw [hb _ _ hc]
      rcases hbx : blk [x] st with ⟨e | v, st1⟩
      · cases e <;> rfl
      · simp only [hbx] at h ⊢
        exact bindO_congr (sumLoop_congr hb n n' (v :: acc) (i + 1) st1 (by omega)) (fun _ _ _ _ => rfl) h

/-- `sumLoop_congr` の「十分大きい fuel」版。 -/
theorem sumLoop_eventually {chk : List Value → Bool} {blk : List Value → St → Outcome Value}
    {BLK : Nat → List Value → St → Outcome Value} {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n : Nat) (acc : List Value) (i : Nat) (st : St), Conv (sumLoop chk blk next acc i n st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → sumLoop chk (BLK G) next acc i F st = sumLoop chk blk next acc i n st
  | 0, _, _, _, h => absurd rfl h
  | n + 1, acc, i, st, h => by
    simp only [sumLoop] at h
    cases hx : next i st with
    | none => exact ⟨1, fun F G hF _ => by
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [sumLoop, hx]⟩
    | some x =>
      simp only [hx] at h
      have hc : Conv (blk [x] st) := fun he => h (by
        rcases hbx : blk [x] st with ⟨r, st1⟩
        simp only [hbx] at he
        subst he
        simp)
      obtain ⟨N1, hN1⟩ := hb [x] st hc
      rcases hbx : blk [x] st with ⟨e | v, st1⟩
      · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [sumLoop, hx, hN1 G (by omega), hbx]
        cases e <;> rfl
      · simp only [hbx] at h
        obtain ⟨hc3, _⟩ := conv_bindO h
        obtain ⟨N2, hN2⟩ := sumLoop_eventually hb n (v :: acc) (i + 1) st1 hc3
        refine ⟨N1 + N2 + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [sumLoop, hx, hN1 G (by omega), hbx, hN2 F G (by omega) (by omega)]

theorem sumLoop_eventually' {chk : List Value → Bool} {blk : List Value → St → Outcome Value}
    {BLK : Nat → List Value → St → Outcome Value} {next : Nat → St → Option Value} {n i : Nat} {acc : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (sumLoop chk blk next acc i n st)) :
    Eventually (fun F => sumLoop chk (BLK F) next acc i F st = sumLoop chk blk next acc i n st) := by
  obtain ⟨N, hN⟩ := sumLoop_eventually hb n acc i st h
  exact ⟨N, fun F hF => hN F F hF hF⟩

/-! ## Hash の each -/

theorem hashEntryBlk_congr {blk blk' : List Value → St → Outcome Value} {a : Nat}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (hashEntryBlk blk a ws s) → hashEntryBlk blk' a ws s = hashEntryBlk blk a ws s := by
  intro ws s h
  unfold hashEntryBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => rfl
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [hk] at h ⊢
    exact hb _ _ h

theorem hashEntryBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {a : Nat} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (hashEntryBlk blk a ws s) → Eventually (fun F => hashEntryBlk (BLK F) a ws s = hashEntryBlk blk a ws s) := by
  intro ws s h
  unfold hashEntryBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => exact Eventually.of fun _ => rfl
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [hk] at h ⊢
    exact hb _ _ h

theorem hashSkipW_congr {W W' : List Value → St → Outcome Value} {es : List (Value × Value)} {a : Nat}
    (hb : ∀ ws s, Conv (W ws s) → W' ws s = W ws s) :
    ∀ ws s, Conv (hashSkipW es a W ws s) → hashSkipW es a W' ws s = hashSkipW es a W ws s := by
  intro ws s h
  unfold hashSkipW at h ⊢
  cases hk : hashSkipArg es a ws s with
  | none => rfl
  | some ws' =>
    simp only [hk] at h ⊢
    exact hb _ _ h

theorem hashSkipW_eventually {W : List Value → St → Outcome Value} {WF : Nat → List Value → St → Outcome Value}
    {es : List (Value × Value)} {a : Nat}
    (hb : ∀ ws s, Conv (W ws s) → Eventually (fun F => WF F ws s = W ws s)) :
    ∀ ws s, Conv (hashSkipW es a W ws s) → Eventually (fun F => hashSkipW es a (WF F) ws s = hashSkipW es a W ws s) := by
  intro ws s h
  unfold hashSkipW at h ⊢
  cases hk : hashSkipArg es a ws s with
  | none => exact Eventually.of fun _ => rfl
  | some ws' =>
    simp only [hk] at h ⊢
    exact hb _ _ h

theorem hashIterO_congr {W W' : List Value → St → Outcome Value} {n n' : Nat} {a : Nat}
    {k : List Value → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (W ws s) → W' ws s = W ws s) (hn : n ≤ n')
    (h : Conv (hashIterO W n a k st)) : hashIterO W' n' a k st = hashIterO W n a k st := by
  unfold hashIterO at h ⊢
  split
  · rfl
  · rename_i heq
    rw [heq] at h
    have hc : Conv (catchBrkO (blockLoop (hashSkipW _ a W) (timesNext _) 0 n (hashIterSet (· + 1) a st)) (fun rs s => k (hashDropSkips _ a rs s) s)) := h
    rw [catchBrkO_congr (blockLoop_congr (hashSkipW_congr hb) n n' 0 _ hn) (fun _ _ _ => rfl) hc]

theorem hashIterO_eventually {W : List Value → St → Outcome Value} {WF : Nat → List Value → St → Outcome Value}
    {n : Nat} {a : Nat} {k : List Value → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (W ws s) → Eventually (fun F => WF F ws s = W ws s))
    (h : Conv (hashIterO W n a k st)) :
    Eventually (fun F => hashIterO (WF F) F a k st = hashIterO W n a k st) := by
  unfold hashIterO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i heq
    rw [heq] at h
    have hc : Conv (catchBrkO (blockLoop (hashSkipW _ a W) (timesNext _) 0 n (hashIterSet (· + 1) a st)) (fun rs s => k (hashDropSkips _ a rs s) s)) := h
    exact (catchBrkO_eventually (fun hc => blockLoop_eventually' (hashSkipW_eventually hb) hc) hc).mono
      fun F hF => by rw [hF]

/-- ブロックつきの `sum` の congr。 -/
theorem sumStopO_congr {blk blk' : List Value → St → Outcome Value} {next : Nat → St → Option Value} {n n' : Nat}
    {k : List Value → St → Outcome Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (sumStopO blk next n k st)) : sumStopO blk' next n' k st = sumStopO blk next n k st := by
  have iter (nx : Nat → St → Option Value) (hc : Conv (sumIterO blk nx n k st)) : sumIterO blk' nx n' k st = sumIterO blk nx n k st :=
    catchBrkO_congr (sumLoop_congr hb n n' [] 0 st hn) (fun _ _ _ => rfl) hc
  have h1 : Conv (sumIterO blk next n k st) := by
    intro he
    generalize hr : sumIterO blk next n k st = r at he
    rcases r with ⟨e | v, s⟩
    · cases he
      exact h (by simp only [sumStopO, hr])
    · cases he
  unfold sumStopO at h ⊢
  rw [iter next h1]
  split
  · rename_i m s hr
    simp only [hr] at h
    split
    · rename_i hm
      simp only [hm, if_true] at h
      have h2 : Conv (sumLoop (sumOk k) blk next [] 0 n st) := by
        intro he
        generalize hq : sumLoop (sumOk k) blk next [] 0 n st = q at he h
        rcases q with ⟨e | v, s'⟩
        · cases he
          exact h rfl
        · cases he
      rw [sumLoop_congr hb n n' [] 0 st hn h2]
      split
      · rename_i rs s' hq
        simp only [hq] at h
        exact iter _ h
      · rfl
    · rfl
  · rfl

/-- ブロックつきの `sum` の「十分大きい fuel」版。 -/
theorem sumStopO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value} {n : Nat} {k : List Value → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (sumStopO blk next n k st)) :
    Eventually (fun F => sumStopO (BLK F) next F k st = sumStopO blk next n k st) := by
  have iter (nx : Nat → St → Option Value) (hc : Conv (sumIterO blk nx n k st)) :
      Eventually (fun F => sumIterO (BLK F) nx F k st = sumIterO blk nx n k st) :=
    catchBrkO_eventually (fun hc => sumLoop_eventually' hb hc) hc
  have h1 : Conv (sumIterO blk next n k st) := by
    intro he
    generalize hr : sumIterO blk next n k st = r at he
    rcases r with ⟨e | v, s⟩
    · cases he
      exact h (by simp only [sumStopO, hr])
    · cases he
  have e1 := iter next h1
  unfold sumStopO at h ⊢
  generalize hr : sumIterO blk next n k st = r at h e1 ⊢
  split at h
  · rename_i m s
    by_cases hm : m = sumStopMsg
    · simp only [hm, if_true] at h ⊢
      have h2 : Conv (sumLoop (sumOk k) blk next [] 0 n st) := by
        intro he
        generalize hq : sumLoop (sumOk k) blk next [] 0 n st = q at he h
        rcases q with ⟨e | v, s'⟩
        · cases he
          exact h rfl
        · cases he
      have e2 := sumLoop_eventually' hb h2
      generalize hq : sumLoop (sumOk k) blk next [] 0 n st = q at h e2 ⊢
      split at h
      · rename_i rs s'
        exact ((e1.and e2).and (iter _ h)).mono fun F ⟨⟨a, b⟩, c⟩ => by simp only [a, hm, if_true, b]; exact c
      · exact (e1.and e2).mono fun F ⟨a, b⟩ => by simp only [a, hm, if_true, b]
    · exact e1.mono fun F a => by simp only [a, hm, if_false]
  · rename_i hne
    refine e1.mono fun F a => ?_
    rw [a]
    rcases r with ⟨e | v, s⟩
    · cases e <;> first | rfl | exact absurd rfl (hne _ _)
    · rfl

theorem hashSumIterO_congr {W W' : List Value → St → Outcome Value} {n n' : Nat} {a : Nat}
    {k : List Value → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (W ws s) → W' ws s = W ws s) (hn : n ≤ n')
    (h : Conv (hashSumIterO W n a k st)) : hashSumIterO W' n' a k st = hashSumIterO W n a k st := by
  unfold hashSumIterO at h ⊢
  split
  · rfl
  · rename_i heq
    rw [heq] at h
    have hc : Conv (sumStopO (hashSkipW _ a W) (timesNext _) n (fun rs s => k (hashDropSkips _ a rs s) s) (hashIterSet (· + 1) a st)) := h
    rw [sumStopO_congr (hashSkipW_congr hb) hn hc]

theorem hashSumIterO_eventually {W : List Value → St → Outcome Value} {WF : Nat → List Value → St → Outcome Value}
    {n : Nat} {a : Nat} {k : List Value → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (W ws s) → Eventually (fun F => WF F ws s = W ws s))
    (h : Conv (hashSumIterO W n a k st)) :
    Eventually (fun F => hashSumIterO (WF F) F a k st = hashSumIterO W n a k st) := by
  unfold hashSumIterO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i heq
    rw [heq] at h
    have hc : Conv (sumStopO (hashSkipW _ a W) (timesNext _) n (fun rs s => k (hashDropSkips _ a rs s) s) (hashIterSet (· + 1) a st)) := h
    exact (sumStopO_eventually (hashSkipW_eventually hb) hc).mono
      fun F hF => by rw [hF]

theorem hashEachO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {a : Nat} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (hashEachO blk n v a st)) : hashEachO blk' n' v a st = hashEachO blk n v a st :=
  hashIterO_congr (hashEntryBlk_congr hb) hn h

theorem hashEachO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {a : Nat} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (hashEachO blk n v a st)) :
    Eventually (fun F => hashEachO (BLK F) F v a st = hashEachO blk n v a st) :=
  hashIterO_eventually (hashEntryBlk_eventually hb) h

/-- Enumerable の本体から呼ぶ Hash の `each`（組の配列を1つ渡す）。 -/
theorem hashAssocBlk_congr {blk blk' : List Value → St → Outcome Value} {a : Nat}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (hashAssocBlk blk a ws s) → hashAssocBlk blk' a ws s = hashAssocBlk blk a ws s := by
  intro ws s h
  unfold hashAssocBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => rfl
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [hk] at h ⊢
    exact bindO_congr (fun _ => rfl) (fun _ _ _ hc => hb _ _ hc) h

theorem hashAssocBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {a : Nat} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (hashAssocBlk blk a ws s) → Eventually (fun F => hashAssocBlk (BLK F) a ws s = hashAssocBlk blk a ws s) := by
  intro ws s h
  unfold hashAssocBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => exact Eventually.of fun _ => rfl
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [hk] at h ⊢
    exact bindO_eventually (fun _ => Eventually.of fun _ => rfl) (fun _ _ _ hc => hb _ _ hc) h

/-! ## map・select・reject・sum -/

theorem postBlk_congr {blk blk' : List Value → St → Outcome Value} {pre : List Value → St → Option (List Value)}
    {post : List Value → List Value → Value → St → Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (postBlk blk pre post ws s) → postBlk blk' pre post ws s = postBlk blk pre post ws s := by
  intro ws s h
  unfold postBlk at h ⊢
  cases hp : pre ws s with
  | none => rfl
  | some xs =>
    simp only [hp] at h ⊢
    exact bindO_congr (hb _ _) (fun _ _ _ _ => rfl) h

theorem postBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {pre : List Value → St → Option (List Value)} {post : List Value → List Value → Value → St → Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (postBlk blk pre post ws s) →
      Eventually (fun F => postBlk (BLK F) pre post ws s = postBlk blk pre post ws s) := by
  intro ws s h
  unfold postBlk at h ⊢
  cases hp : pre ws s with
  | none => exact Eventually.of fun _ => rfl
  | some xs =>
    simp only [hp] at h ⊢
    obtain ⟨hc1, _⟩ := conv_bindO h
    exact (hb _ _ hc1).mono fun F hF => by rw [hF]

theorem hashSelO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {a : Nat} {keep : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (hashSelO blk n a keep st)) : hashSelO blk' n' a keep st = hashSelO blk n a keep st := by
  unfold hashSelO at h ⊢
  split
  · rfl
  · rename_i heq
    rw [heq] at h
    exact catchBrkO_congr (blockLoop_congr (postBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h

theorem hashSelO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {a : Nat} {keep : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (hashSelO blk n a keep st)) :
    Eventually (fun F => hashSelO (BLK F) F a keep st = hashSelO blk n a keep st) := by
  unfold hashSelO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i heq
    rw [heq] at h
    exact catchBrkO_eventually (fun hc => blockLoop_eventually' (postBlk_eventually hb) hc) h

/-! ## Hash の select!・keep_if・reject!・delete_if -/

theorem hashKeepBlk_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {a : Nat} {keep : Bool}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (hashKeepBlk mode blk a keep ws s) → hashKeepBlk mode blk' a keep ws s = hashKeepBlk mode blk a keep ws s := by
  intro ws s h
  unfold hashKeepBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => rfl
  | some e =>
    obtain ⟨k, v⟩ := e
    simp only [hk] at h ⊢
    exact bindO_congr (hb _ _) (fun _ _ _ _ => rfl) h

theorem hashKeepBlk_eventually {mode : IntMode} {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {a : Nat} {keep : Bool} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (hashKeepBlk mode blk a keep ws s) →
      Eventually (fun F => hashKeepBlk mode (BLK F) a keep ws s = hashKeepBlk mode blk a keep ws s) := by
  intro ws s h
  unfold hashKeepBlk at h ⊢
  cases hk : hashEntry? a ws s with
  | none => exact Eventually.of fun _ => rfl
  | some e =>
    obtain ⟨k, v⟩ := e
    simp only [hk] at h ⊢
    obtain ⟨hc1, _⟩ := conv_bindO h
    exact (hb _ _ hc1).mono fun F hF => by rw [hF]

theorem hashKeepBangO_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {a : Nat}
    {keep bang : Bool} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (hashKeepBangO mode blk n v a keep bang st)) :
    hashKeepBangO mode blk' n' v a keep bang st = hashKeepBangO mode blk n v a keep bang st := by
  unfold hashKeepBangO at h ⊢
  split
  · rfl
  · rename_i heq
    simp only [heq] at h
    exact hashIterO_congr (hashKeepBlk_congr hb) hn h

theorem hashKeepBangO_eventually {mode : IntMode} {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {a : Nat} {keep bang : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (hashKeepBangO mode blk n v a keep bang st)) :
    Eventually (fun F => hashKeepBangO mode (BLK F) F v a keep bang st = hashKeepBangO mode blk n v a keep bang st) := by
  unfold hashKeepBangO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i heq
    simp only [heq] at h
    exact hashIterO_eventually (hashKeepBlk_eventually hb) h

/-! ## inject -/

theorem injLoop_congr {blk blk' : List Value → St → Outcome Value} {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' i : Nat) (acc : Option Value) (st : St), n ≤ n' → Conv (injLoop blk next i n acc st) →
      injLoop blk' next i n' acc st = injLoop blk next i n acc st
  | 0, _, _, _, _, _, h => absurd rfl h
  | n + 1, n', i, acc, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    simp only [injLoop] at h ⊢
    split
    · rfl
    · rename_i x hx
      simp only [hx] at h
      cases acc with
      | none => exact injLoop_congr hb n n' (i + 1) (some x) st (by omega) h
      | some m =>
        exact bindO_congr (hb _ _) (fun _ s1 _ hc => injLoop_congr hb n n' (i + 1) _ s1 (by omega) hc) h

theorem injLoop_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n i : Nat) (acc : Option Value) (st : St), Conv (injLoop blk next i n acc st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → injLoop (BLK G) next i F acc st = injLoop blk next i n acc st
  | 0, _, _, _, h => absurd rfl h
  | n + 1, i, acc, st, h => by
    simp only [injLoop] at h
    cases hx : next i st with
    | none => exact ⟨1, fun F G hF _ => by
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [injLoop, hx]⟩
    | some x =>
      simp only [hx] at h
      cases acc with
      | none =>
        obtain ⟨N, hN⟩ := injLoop_eventually hb n (i + 1) (some x) st h
        refine ⟨N + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [injLoop, hx, hN F G (by omega) (by omega)]
      | some m =>
        obtain ⟨hc1, hk⟩ := conv_bindO h
        obtain ⟨N1, hN1⟩ := hb [m, x] st hc1
        rcases hbx : blk [m, x] st with ⟨_ | v, st1⟩
        · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [injLoop, hx, hN1 G (by omega), hbx, bindO_error]
        · have hc2 := hk v st1 hbx
          obtain ⟨N2, hN2⟩ := injLoop_eventually hb n (i + 1) (some v) st1 hc2
          refine ⟨N1 + N2 + 1, fun F G hF hG => ?_⟩
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [injLoop, hx, hN1 G (by omega), hbx, bindO_ok, hN2 F G (by omega) (by omega)]

theorem injectO_congr {blk blk' : List Value → St → Outcome Value} {next : Nat → St → Option Value} {n n' : Nat}
    {init : Option Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (injectO blk next n init st)) : injectO blk' next n' init st = injectO blk next n init st :=
  catchBrkO_congr (injLoop_congr hb n n' 0 init st hn) (fun _ _ _ => rfl) h

theorem injectO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {next : Nat → St → Option Value} {n : Nat} {init : Option Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (injectO blk next n init st)) :
    Eventually (fun F => injectO (BLK F) next F init st = injectO blk next n init st) :=
  catchBrkO_eventually (fun hc => by
    obtain ⟨N, hN⟩ := injLoop_eventually hb n 0 init st hc
    exact ⟨N, fun F hF => hN F F hF hF⟩) h

/-! ## each_slice -/

theorem sliceBlk_congr {blk blk' : List Value → St → Outcome Value} {recv : Value} {a k : Nat}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (sliceBlk blk recv a k ws s) → sliceBlk blk' recv a k ws s = sliceBlk blk recv a k ws s := by
  intro ws s h
  unfold sliceBlk at h ⊢
  split
  · rename_i heq
    simp only [heq] at h
    refine bindO_congr (fun _ => rfl) (fun _ _ _ hc => ?_) h
    try dsimp only at hc ⊢
    split
    · rename_i hl
      simp only [hl, ite_true] at hc
      exact bindO_congr (hb _ _) (fun _ _ _ _ => rfl) hc
    · rename_i hl
      simp only [hl, ite_false] at hc
      exact hb _ _ hc
  · rfl

theorem sliceBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {recv : Value} {a k : Nat} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (sliceBlk blk recv a k ws s) →
      Eventually (fun F => sliceBlk (BLK F) recv a k ws s = sliceBlk blk recv a k ws s) := by
  intro ws s h
  unfold sliceBlk at h ⊢
  split
  · rename_i heq
    simp only [heq] at h
    refine bindO_eventually (fun _ => Eventually.of fun _ => rfl) (fun _ _ _ hc => ?_) h
    try dsimp only at hc ⊢
    split
    · rename_i hl
      simp only [hl, ite_true] at hc
      exact bindO_eventually (hb _ _) (fun _ _ _ _ => Eventually.of fun _ => rfl) hc
    · rename_i hl
      simp only [hl, ite_false] at hc
      exact hb _ _ hc
  · exact Eventually.of fun _ => rfl

theorem eachSliceO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {a : Nat} {k : Int}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (eachSliceO blk n v a k st)) : eachSliceO blk' n' v a k st = eachSliceO blk n v a k st := by
  unfold eachSliceO at h ⊢
  split
  · rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    split
    · rfl
    · rename_i hk'
      simp only [hk', ite_false] at h
      exact catchBrkO_congr (blockLoop_congr (sliceBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h

theorem eachSliceO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {a : Nat} {k : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (eachSliceO blk n v a k st)) :
    Eventually (fun F => eachSliceO (BLK F) F v a k st = eachSliceO blk n v a k st) := by
  unfold eachSliceO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    split
    · exact Eventually.of fun _ => rfl
    · rename_i hk'
      simp only [hk', ite_false] at h
      exact catchBrkO_eventually (fun hc => blockLoop_eventually' (sliceBlk_eventually hb) hc) h

/-! ## each_with_object・step -/

theorem memoBlk_congr {blk blk' : List Value → St → Outcome Value} {m : Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (memoBlk blk m ws s) → memoBlk blk' m ws s = memoBlk blk m ws s :=
  fun ws s h => hb (ws ++ [m]) s h

theorem memoBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {m : Value} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (memoBlk blk m ws s) → Eventually (fun F => memoBlk (BLK F) m ws s = memoBlk blk m ws s) :=
  fun ws s h => hb (ws ++ [m]) s h

theorem stepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {a b : Int} {x : Bool} {s : Int}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (stepO blk n v a b x s st)) : stepO blk' n' v a b x s st = stepO blk n v a b x s st := by
  unfold stepO at h ⊢
  split
  · rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h

theorem stepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {a b : Int} {x : Bool} {s : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (stepO blk n v a b x s st)) :
    Eventually (fun F => stepO (BLK F) F v a b x s st = stepO blk n v a b x s st) := by
  unfold stepO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h

theorem ratStepBlk_congr {blk blk' : List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (ratStepBlk blk ws s) → ratStepBlk blk' ws s = ratStepBlk blk ws s := by
  intro ws s
  unfold ratStepBlk
  split
  · exact hb _ _
  · exact fun _ => rfl

theorem ratStepBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (ratStepBlk blk ws s) → Eventually (fun F => ratStepBlk (BLK F) ws s = ratStepBlk blk ws s) := by
  intro ws s
  unfold ratStepBlk
  split
  · exact hb _ _
  · exact fun _ => Eventually.of fun _ => rfl

theorem numObjStepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v b e s : Value} {x : Bool}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (numObjStepO blk n v b e s x st)) : numObjStepO blk' n' v b e s x st = numObjStepO blk n v b e s x st := by
  revert h
  unfold numObjStepO
  dsimp only
  repeat' split
  all_goals first
    | exact fun _ => rfl
    | exact fun h => catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
    | exact fun h => catchBrkO_congr (blockLoop_congr (ratStepBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h

theorem numObjStepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v b e s : Value} {x : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (numObjStepO blk n v b e s x st)) :
    Eventually (fun F => numObjStepO (BLK F) F v b e s x st = numObjStepO blk n v b e s x st) := by
  revert h
  unfold numObjStepO
  dsimp only
  repeat' split
  all_goals first
    | exact fun _ => Eventually.of fun _ => rfl
    | exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
    | exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' (ratStepBlk_eventually hb) hc) h

theorem fstepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v b e s : Value} {x : Bool}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (fstepO blk n v b e s x st)) : fstepO blk' n' v b e s x st = fstepO blk n v b e s x st := by
  unfold fstepO at h ⊢
  split
  next _ _ _ h1 h2 h3 =>
    simp only [h1, h2, h3] at h
    split
    · rfl
    · rename_i hk
      simp only [hk, Bool.false_eq_true, ite_false] at h
      exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
  next hx =>
    split at h
    next h1 h2 h3 => exact absurd h3 (hx _ _ _ h1 h2)
    next => exact numObjStepO_congr hb hn h

theorem fstepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v b e s : Value} {x : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (fstepO blk n v b e s x st)) :
    Eventually (fun F => fstepO (BLK F) F v b e s x st = fstepO blk n v b e s x st) := by
  unfold fstepO at h ⊢
  split
  next _ _ _ h1 h2 h3 =>
    simp only [h1, h2, h3] at h
    split
    · exact Eventually.of fun _ => rfl
    · rename_i hk
      simp only [hk, Bool.false_eq_true, ite_false] at h
      exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
  next hx =>
    split at h
    next h1 h2 h3 => exact absurd h3 (hx _ _ _ h1 h2)
    next => exact numObjStepO_eventually hb h

theorem fixBlk_congr {blk blk' : List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ ws s, Conv (fixBlk blk ws s) → fixBlk blk' ws s = fixBlk blk ws s := by
  intro ws s h
  unfold fixBlk at h ⊢
  by_cases hk : ws.all fixBlk.fixVal = true
  · simp only [hk, ite_true] at h ⊢; exact hb _ _ h
  · simp only [hk, Bool.false_eq_true, ite_false]

theorem fixBlk_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ ws s, Conv (fixBlk blk ws s) → Eventually (fun F => fixBlk (BLK F) ws s = fixBlk blk ws s) := by
  intro ws s h
  unfold fixBlk at h ⊢
  by_cases hk : ws.all fixBlk.fixVal = true
  · simp only [hk, ite_true] at h ⊢; exact hb _ _ h
  · exact Eventually.of fun _ => by simp only [hk, Bool.false_eq_true, ite_false]

theorem infStepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {a d : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (infStepO blk n v a d st)) : infStepO blk' n' v a d st = infStepO blk n v a d st := by
  unfold infStepO at h ⊢
  split
  · rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    split
    · rename_i hf
      simp only [hf, ite_true] at h
      exact catchBrkO_congr (blockLoop_congr (fixBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h
    · rename_i hf
      simp only [hf, Bool.false_eq_true, ite_false] at h
      revert h
      split
      · split
        · exact fun h => fstepO_congr hb hn h
        · exact fun _ => rfl
      · exact fun _ => rfl

theorem infStepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {a d : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (infStepO blk n v a d st)) :
    Eventually (fun F => infStepO (BLK F) F v a d st = infStepO blk n v a d st) := by
  unfold infStepO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hk
    simp only [hk, ite_false] at h
    split
    · rename_i hf
      simp only [hf, ite_true] at h
      exact catchBrkO_eventually (fun hc => blockLoop_eventually' (fixBlk_eventually hb) hc) h
    · rename_i hf
      simp only [hf, Bool.false_eq_true, ite_false] at h
      revert h
      split
      · split
        · exact fun h => fstepO_eventually hb h
        · exact fun _ => Eventually.of fun _ => rfl
      · exact fun _ => Eventually.of fun _ => rfl

theorem numStepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v m s : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (numStepO blk n v m s st)) : numStepO blk' n' v m s st = numStepO blk n v m s st := by
  revert h
  unfold numStepO
  split <;> intro h
  · exact infStepO_congr hb hn h
  · revert h
    cases s.toFloat? with
    | some u => exact fun h => fstepO_congr hb hn h
    | none =>
      cases stepFloat? s with
      | some u => exact fun h => numObjStepO_congr hb hn h
      | none => exact fun _ => rfl
  · exact stepO_congr hb hn h
  · revert h
    split
    · exact fun h => infStepO_congr hb hn h
    · exact fun h => fstepO_congr hb hn h
  · exact fstepO_congr hb hn h

theorem numStepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v m s : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (numStepO blk n v m s st)) :
    Eventually (fun F => numStepO (BLK F) F v m s st = numStepO blk n v m s st) := by
  revert h
  unfold numStepO
  split <;> intro h
  · exact infStepO_eventually hb h
  · revert h
    cases s.toFloat? with
    | some u => exact fun h => fstepO_eventually hb h
    | none =>
      cases stepFloat? s with
      | some u => exact fun h => numObjStepO_eventually hb h
      | none => exact fun _ => Eventually.of fun _ => rfl
  · exact stepO_eventually hb h
  · revert h
    split
    · exact fun h => infStepO_eventually hb h
    · exact fun h => fstepO_eventually hb h
  · exact fstepO_eventually hb h

theorem numStepKwO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {kvs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (numStepKwO blk n v kvs st)) : numStepKwO blk' n' v kvs st = numStepKwO blk n v kvs st := by
  revert h
  unfold numStepKwO
  split
  · exact fun h => numStepO_congr hb hn h
  · exact fun _ => rfl

theorem numStepKwO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {kvs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (numStepKwO blk n v kvs st)) :
    Eventually (fun F => numStepKwO (BLK F) F v kvs st = numStepKwO blk n v kvs st) := by
  revert h
  unfold numStepKwO
  split
  · exact fun h => numStepO_eventually hb h
  · exact fun _ => Eventually.of fun _ => rfl

/-! ## String の Range の `each` と `String#upto` -/

theorem walkLoop_congr {blk blk' : List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' : Nat) (w : StrWalk) (st : St), n ≤ n' → Conv (walkLoop blk w n st) →
      walkLoop blk' w n' st = walkLoop blk w n st
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, n', w, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    simp only [walkLoop] at h ⊢
    split
    · rfl
    · rfl
    · rename_i s w' hw
      simp only [hw] at h
      exact bindO_congr (hb _ _) (fun _ s1 _ hc => bindO_congr
        (walkLoop_congr hb n n' w' s1 (by omega)) (fun _ _ _ _ => rfl) hc) h

theorem walkLoop_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n : Nat) (w : StrWalk) (st : St), Conv (walkLoop blk w n st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → walkLoop (BLK G) w F st = walkLoop blk w n st
  | 0, _, _, h => absurd rfl h
  | n + 1, w, st, h => by
    simp only [walkLoop] at h
    cases hx : w.step with
    | error e => exact ⟨1, fun F G hF _ => by
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [walkLoop, hx]⟩
    | ok o =>
      cases o with
      | none => exact ⟨1, fun F G hF _ => by
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [walkLoop, hx]⟩
      | some p =>
        obtain ⟨s, w'⟩ := p
        simp only [hx] at h
        obtain ⟨hc1, hk⟩ := conv_bindO h
        obtain ⟨N1, hN1⟩ := hb [.str s] st hc1
        rcases hbx : blk [.str s] st with ⟨_ | v, st1⟩
        · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [walkLoop, hx, hN1 G (by omega), hbx, bindO_error]
        · have hc2 := hk v st1 hbx
          obtain ⟨hc3, _⟩ := conv_bindO hc2
          obtain ⟨N2, hN2⟩ := walkLoop_eventually hb n w' st1 hc3
          refine ⟨N1 + N2 + 1, fun F G hF hG => ?_⟩
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [walkLoop, hx, hN1 G (by omega), hbx, bindO_ok, hN2 F G (by omega) (by omega)]

theorem strUptoO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {b : String}
    {e : Option String} {x : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strUptoO blk n v b e x st)) : strUptoO blk' n' v b e x st = strUptoO blk n v b e x st := by
  unfold strUptoO at h ⊢
  split
  · rfl
  · rename_i w hw
    simp only [hw] at h
    exact catchBrkO_congr (walkLoop_congr hb n n' w st hn) (fun _ _ _ => rfl) h

theorem strUptoO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {b : String} {e : Option String} {x : Bool} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strUptoO blk n v b e x st)) :
    Eventually (fun F => strUptoO (BLK F) F v b e x st = strUptoO blk n v b e x st) := by
  unfold strUptoO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i w hw
    simp only [hw] at h
    exact catchBrkO_eventually (fun hc => by
      obtain ⟨N, hN⟩ := walkLoop_eventually hb n w st hc
      exact ⟨N, fun F hF => hN F F hF hF⟩) h

/-! ## 整数の幅の String の Range の `step` -/

theorem walkEveryLoop_congr {blk blk' : List Value → St → Outcome Value} {k : Int}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' : Nat) (w : StrWalk) (c : Int) (st : St), n ≤ n' → Conv (walkEveryLoop blk k w c n st) →
      walkEveryLoop blk' k w c n' st = walkEveryLoop blk k w c n st
  | 0, _, _, _, _, _, h => absurd rfl h
  | n + 1, n', w, c, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    simp only [walkEveryLoop] at h ⊢
    split
    · rfl
    · rfl
    · rename_i s w' hw
      simp only [hw] at h
      split
      · rename_i hc
        simp only [hc, ite_true] at h
        exact bindO_congr (hb _ _) (fun _ s1 _ hc => bindO_congr
          (walkEveryLoop_congr hb n n' w' k s1 (by omega)) (fun _ _ _ _ => rfl) hc) h
      · rename_i hc
        simp only [hc, ite_false] at h
        exact walkEveryLoop_congr hb n n' w' (c - 1) st (by omega) h

theorem walkEveryLoop_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {k : Int} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n : Nat) (w : StrWalk) (c : Int) (st : St), Conv (walkEveryLoop blk k w c n st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → walkEveryLoop (BLK G) k w c F st = walkEveryLoop blk k w c n st
  | 0, _, _, _, h => absurd rfl h
  | n + 1, w, c, st, h => by
    simp only [walkEveryLoop] at h
    cases hx : w.step with
    | error e => exact ⟨1, fun F G hF _ => by
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        simp only [walkEveryLoop, hx]⟩
    | ok o =>
      cases o with
      | none => exact ⟨1, fun F G hF _ => by
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [walkEveryLoop, hx]⟩
      | some p =>
        obtain ⟨s, w'⟩ := p
        simp only [hx] at h
        by_cases hc : c - 1 = 0
        · simp only [hc, ite_true] at h
          obtain ⟨hc1, hk⟩ := conv_bindO h
          obtain ⟨N1, hN1⟩ := hb [.str s] st hc1
          rcases hbx : blk [.str s] st with ⟨_ | v, st1⟩
          · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
            obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
            simp only [walkEveryLoop, hx, hc, ite_true, hN1 G (by omega), hbx, bindO_error]
          · have hc2 := hk v st1 hbx
            obtain ⟨hc3, _⟩ := conv_bindO hc2
            obtain ⟨N2, hN2⟩ := walkEveryLoop_eventually hb n w' k st1 hc3
            refine ⟨N1 + N2 + 1, fun F G hF hG => ?_⟩
            obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
            simp only [walkEveryLoop, hx, hc, ite_true, hN1 G (by omega), hbx, bindO_ok, hN2 F G (by omega) (by omega)]
        · simp only [hc, ite_false] at h
          obtain ⟨N, hN⟩ := walkEveryLoop_eventually hb n w' (c - 1) st h
          refine ⟨N + 1, fun F G hF hG => ?_⟩
          obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
          simp only [walkEveryLoop, hx, hc, ite_false, hN F G (by omega) (by omega)]

theorem strStepO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {b : String}
    {e : Option String} {x : Bool} {k : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strStepO blk n v b e x k st)) : strStepO blk' n' v b e x k st = strStepO blk n v b e x k st := by
  unfold strStepO at h ⊢
  split
  · rfl
  · rename_i hk
    simp only [hk] at h
    split
    · rfl
    · rename_i w hw
      simp only [hw] at h
      exact catchBrkO_congr (walkEveryLoop_congr hb n n' w 1 st hn) (fun _ _ _ => rfl) h

theorem strStepO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {b : String} {e : Option String} {x : Bool} {k : Int} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strStepO blk n v b e x k st)) :
    Eventually (fun F => strStepO (BLK F) F v b e x k st = strStepO blk n v b e x k st) := by
  unfold strStepO at h ⊢
  split
  · exact Eventually.of fun _ => rfl
  · rename_i hk
    simp only [hk] at h
    split
    · exact Eventually.of fun _ => rfl
    · rename_i w hw
      simp only [hw] at h
      exact catchBrkO_eventually (fun hc => by
        obtain ⟨N, hN⟩ := walkEveryLoop_eventually hb n w 1 st hc
        exact ⟨N, fun F hF => hN F F hF hF⟩) h

theorem strItemsO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {ys : Option (List Value)} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strItemsO blk n v f ys st)) : strItemsO blk' n' v f ys st = strItemsO blk n v f ys st := by
  revert h
  unfold strItemsO
  split <;> intro h
  · exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
  · rfl

theorem strItemsO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {ys : Option (List Value)} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strItemsO blk n v f ys st)) :
    Eventually (fun F => strItemsO (BLK F) F v f ys st = strItemsO blk n v f ys st) := by
  revert h
  unfold strItemsO
  split <;> intro h
  · exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
  · exact Eventually.of fun _ => rfl

theorem strMatchBlkO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {s : String} {vs : List Value}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strMatchBlkO blk n s vs st)) : strMatchBlkO blk' n' s vs st = strMatchBlkO blk n s vs st := by
  revert h
  unfold strMatchBlkO
  split <;> intro h
  · rfl
  · exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
  · rfl

theorem strMatchBlkO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {s : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strMatchBlkO blk n s vs st)) :
    Eventually (fun F => strMatchBlkO (BLK F) F s vs st = strMatchBlkO blk n s vs st) := by
  revert h
  unfold strMatchBlkO
  split <;> intro h
  · exact Eventually.of fun _ => rfl
  · exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
  · exact Eventually.of fun _ => rfl

/-! ### ブロックを包む関数（docs/decisions/2026-12-22-string-block-more.md） -/

/-- ブロックを包む関数 `W` が、ブロックの fuel を増やしても結果を変えないこと（`WrapCongr`）と、十分大きい fuel で同じ結果に
なること（`WrapEv`）。包む関数ごとに示しておけば、繰り返しの補題（`blockLoop_congr` など）にそのまま渡せる。 -/
def WrapCongr (W : (List Value → St → Outcome Value) → List Value → St → Outcome Value) : Prop :=
  ∀ blk blk' : List Value → St → Outcome Value, (∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) →
    ∀ ws s, Conv (W blk ws s) → W blk' ws s = W blk ws s

def WrapEv (W : (List Value → St → Outcome Value) → List Value → St → Outcome Value) : Prop :=
  ∀ (blk : List Value → St → Outcome Value) (BLK : Nat → List Value → St → Outcome Value),
    (∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) →
    ∀ ws s, Conv (W blk ws s) → Eventually (fun F => W (BLK F) ws s = W blk ws s)

theorem strOfBlk_congr : WrapCongr strOfBlk := fun _ _ hb ws s h =>
  bindO_congr (fun hc => hb ws s hc) (fun _ _ _ _ => rfl) h
theorem strOfBlk_eventually : WrapEv strOfBlk := fun _ _ hb ws s h =>
  bindO_eventually (fun hc => hb ws s hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h

theorem strLockBlk_congr {f : String} {a : Nat} {s : String} {ps : List Nat} : WrapCongr (strLockBlk f a s ps) :=
  fun _ _ hb ws s h => bindO_congr (fun hc => hb ws s hc) (fun _ _ _ _ => rfl) h
theorem strLockBlk_eventually {f : String} {a : Nat} {s : String} {ps : List Nat} : WrapEv (strLockBlk f a s ps) :=
  fun _ _ hb ws s h => bindO_eventually (fun hc => hb ws s hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h

theorem strRelockBlk_congr {keep : Bool} {a : Nat} {s : String} : WrapCongr (strRelockBlk keep a s) := by
  intro _ _ hb ws st h
  revert h; unfold strRelockBlk
  split
  · exact fun h => bindO_congr (fun hc => hb ws st hc) (fun _ _ _ _ => rfl) h
  · exact fun h => hb _ _ h
theorem strRelockBlk_eventually {keep : Bool} {a : Nat} {s : String} : WrapEv (strRelockBlk keep a s) := by
  intro _ _ hb ws st h
  revert h; unfold strRelockBlk
  split
  · exact fun h => bindO_eventually (fun hc => hb ws st hc) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  · exact fun h => hb _ _ h

theorem mdWholeBlk_congr : WrapCongr mdWholeBlk := by
  intro _ _ hb ws s h
  revert h; unfold mdWholeBlk
  repeat' split
  all_goals first | exact fun h => hb _ _ h | exact fun _ => rfl
theorem mdWholeBlk_eventually : WrapEv mdWholeBlk := by
  intro _ _ hb ws s h
  revert h; unfold mdWholeBlk
  repeat' split
  all_goals first | exact fun h => hb _ _ h | exact fun _ => Eventually.of fun _ => rfl

theorem mdScanBlk_congr {md spread : Bool} : WrapCongr (mdScanBlk md spread) := by
  intro _ _ hb ws s h
  revert h; unfold mdScanBlk
  dsimp only
  repeat' split
  all_goals first
    | exact fun h => hb _ _ h
    | exact fun h => bindO_congr (fun _ => rfl) (fun _ _ _ hc => hb _ _ hc) h
    | exact fun _ => rfl
theorem mdScanBlk_eventually {md spread : Bool} : WrapEv (mdScanBlk md spread) := by
  intro _ _ hb ws s h
  revert h; unfold mdScanBlk
  dsimp only
  repeat' split
  all_goals first
    | exact fun h => hb _ _ h
    | exact fun h => bindO_eventually (fun _ => Eventually.of fun _ => rfl) (fun _ _ _ hc => hb _ _ hc) h
    | exact fun _ => Eventually.of fun _ => rfl

theorem fetchBlk_congr {get : Value → St → Except Error (Option Value)} : WrapCongr (fetchBlk get) := by
  intro _ _ hb ws s h
  revert h; unfold fetchBlk
  split
  all_goals first | exact fun h => hb _ _ h | exact fun _ => rfl
theorem fetchBlk_eventually {get : Value → St → Except Error (Option Value)} : WrapEv (fetchBlk get) := by
  intro _ _ hb ws s h
  revert h; unfold fetchBlk
  split
  all_goals first | exact fun h => hb _ _ h | exact fun _ => Eventually.of fun _ => rfl

theorem fetchValuesO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {get : Value → St → Except Error (Option Value)}
    {ks : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (fetchValuesO blk n get ks st)) : fetchValuesO blk' n' get ks st = fetchValuesO blk n get ks st :=
  catchBrkO_congr (blockLoop_congr (fetchBlk_congr _ _ hb) n n' 0 st hn) (fun _ _ _ => rfl) h

theorem fetchValuesO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {get : Value → St → Except Error (Option Value)} {ks : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (fetchValuesO blk n get ks st)) :
    Eventually (fun F => fetchValuesO (BLK F) F get ks st = fetchValuesO blk n get ks st) :=
  catchBrkO_eventually (fun hc => blockLoop_eventually' (fetchBlk_eventually _ _ hb) hc) h

theorem gsubRunO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {hits : List Value} {build : List String → String}
    {k : String → St → Outcome Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (gsubRunO blk n hits build k st)) : gsubRunO blk' n' hits build k st = gsubRunO blk n hits build k st :=
  catchBrkO_congr (blockLoop_congr (strOfBlk_congr _ _ hb) n n' 0 st hn) (fun _ _ _ => rfl) h

theorem gsubRunO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {hits : List Value} {build : List String → String} {k : String → St → Outcome Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (gsubRunO blk n hits build k st)) :
    Eventually (fun F => gsubRunO (BLK F) F hits build k st = gsubRunO blk n hits build k st) :=
  catchBrkO_eventually (fun hc => blockLoop_eventually' (strOfBlk_eventually _ _ hb) hc) h

theorem strGsubBlkO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {all : Bool} {s t : String}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strGsubBlkO blk n all s t st)) : strGsubBlkO blk' n' all s t st = strGsubBlkO blk n all s t st :=
  gsubRunO_congr hb hn h

theorem strGsubBlkO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {all : Bool} {s t : String} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strGsubBlkO blk n all s t st)) :
    Eventually (fun F => strGsubBlkO (BLK F) F all s t st = strGsubBlkO blk n all s t st) :=
  gsubRunO_eventually hb h

theorem reGsubBlkO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {md all : Bool} {s : String}
    {re : Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (reGsubBlkO blk n md all s re st)) : reGsubBlkO blk' n' md all s re st = reGsubBlkO blk n md all s re st := by
  revert h
  unfold reGsubBlkO
  split
  · exact fun h => gsubRunO_congr hb hn h
  · exact fun _ => rfl

theorem reGsubBlkO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {md all : Bool} {s : String} {re : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (reGsubBlkO blk n md all s re st)) :
    Eventually (fun F => reGsubBlkO (BLK F) F md all s re st = reGsubBlkO blk n md all s re st) := by
  revert h
  unfold reGsubBlkO
  split
  · exact fun h => gsubRunO_eventually hb h
  · exact fun _ => Eventually.of fun _ => rfl

theorem reScanBlkO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {md spread : Bool} {v : Value} {s : String}
    {re : Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (reScanBlkO blk n md spread v s re st)) :
    reScanBlkO blk' n' md spread v s re st = reScanBlkO blk n md spread v s re st :=
  strItemsO_congr (mdScanBlk_congr _ _ hb) hn h

theorem reScanBlkO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {md spread : Bool} {v : Value} {s : String} {re : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (reScanBlkO blk n md spread v s re st)) :
    Eventually (fun F => reScanBlkO (BLK F) F md spread v s re st = reScanBlkO blk n md spread v s re st) :=
  strItemsO_eventually (mdScanBlk_eventually _ _ hb) h

theorem strValBlockO_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strValBlockO blk n v f vs st)) : strValBlockO blk' n' v f vs st = strValBlockO blk n v f vs st := by
  revert h
  unfold strValBlockO
  split <;> first | exact fun h => strGsubBlkO_congr hb hn h | exact fun h => reGsubBlkO_congr hb hn h | exact fun h => reGsubBlkO_congr (mdWholeBlk_congr _ _ hb) hn h | exact fun h => reScanBlkO_congr hb hn h | exact fun h => strItemsO_congr hb hn h | exact fun h => strMatchBlkO_congr hb hn h | exact fun _ => rfl | (split <;> first | exact fun h => strUptoO_congr hb hn h | exact fun _ => rfl)

theorem strValBlockO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strValBlockO blk n v f vs st)) :
    Eventually (fun F => strValBlockO (BLK F) F v f vs st = strValBlockO blk n v f vs st) := by
  revert h
  unfold strValBlockO
  split <;> first | exact fun h => strGsubBlkO_eventually hb h | exact fun h => reGsubBlkO_eventually hb h | exact fun h => reGsubBlkO_eventually (mdWholeBlk_eventually _ _ hb) h | exact fun h => reScanBlkO_eventually hb h | exact fun h => strItemsO_eventually hb h | exact fun h => strMatchBlkO_eventually hb h | exact fun _ => Eventually.of fun _ => rfl | (split <;> first | exact fun h => strUptoO_eventually hb h | exact fun _ => Eventually.of fun _ => rfl)

theorem intToO_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {up : Bool} {a : Int} {w : Value}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (intToO mode blk n up a w st)) : intToO mode blk' n' up a w st = intToO mode blk n up a w st := by
  revert h
  unfold intToO
  split
  · exact fun _ => rfl
  · exact fun h => catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h

theorem intToO_eventually {mode : IntMode} {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {up : Bool} {a : Int} {w : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (intToO mode blk n up a w st)) :
    Eventually (fun F => intToO mode (BLK F) F up a w st = intToO mode blk n up a w st) := by
  revert h
  unfold intToO
  split
  · exact fun _ => Eventually.of fun _ => rfl
  · exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h

/-- 組と順が決まっているとき（`spinelSortO`・`nminBlockO`）の、ブロックで比べた符号。 -/
theorem blkSignO_tame : TameCmp (fun inv => blkSignO (inv "")) := fun x y st =>
  Tame.bindO (Tame.call "" [x, y] st) fun _ _ => Tame.const _

theorem Tame.catchBrkO {Φ : Invoke → Outcome α} (k : α → St → Outcome Value) (h : Tame Conv Φ) :
    Tame Conv (fun inv => catchBrkO (Φ inv) k) := Tame.post (SpinelSem.catchBrkO · k) h fun _ => conv_of_catchBrkO

theorem nminBlockO_tame (mode : IntMode) (rev : Bool) (n a : Nat) (st : St) : Tame Conv (fun inv => nminBlockO mode (inv "") rev n a st) := by
  unfold nminBlockO
  split
  · exact Tame.const _
  · refine Tame.catchBrkO _ ?_
    split
    · exact nminRunO_tame _ blkSignO_tame _ _ _ _
    · exact Tame.bindO (sortAnyO_tame blkSignO_tame _ _) fun _ _ => Tame.const _

/-- ブロックつきの Array#product が、組を1つずつ渡すところ。 -/
theorem rowsBlock_congr {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {rows : Value} {v : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n') :
    let go := fun (b : List Value → St → Outcome Value) (n : Nat) => (match rows with
      | .ref _ r => match arrGetF st.heap r with
        | some rs => catchBrkO (blockLoop b (itemNext rs) 0 n st) (fun _ st' => (.ok v, st'))
        | none => (.error danglingError, st)
      | _ => (.error danglingError, st) : Outcome Value)
    Conv (go blk n) → go blk' n' = go blk n := by
  intro go
  simp only [go]
  repeat' split
  all_goals first
    | exact fun _ => rfl
    | exact fun h => catchBrkO_congr (blockLoop_congr hb n n' 0 _ hn) (fun _ _ _ => rfl) h

theorem rowsBlock_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value} {n : Nat}
    {rows : Value} {v : Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    let go := fun (b : List Value → St → Outcome Value) (n : Nat) => (match rows with
      | .ref _ r => match arrGetF st.heap r with
        | some rs => catchBrkO (blockLoop b (itemNext rs) 0 n st) (fun _ st' => (.ok v, st'))
        | none => (.error danglingError, st)
      | _ => (.error danglingError, st) : Outcome Value)
    Conv (go blk n) → Eventually (fun F => go (BLK F) F = go blk n) := by
  intro go
  simp only [go]
  repeat' split
  all_goals first
    | exact fun _ => Eventually.of fun _ => rfl
    | exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h

theorem hashBangSendO_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (hashBangSendO mode blk n v f vs st)) : hashBangSendO mode blk' n' v f vs st = hashBangSendO mode blk n v f vs st := by
  revert h
  unfold hashBangSendO
  split <;>
    first
    | exact fun h => hashKeepBangO_congr hb hn h
    | exact fun h => hashIterO_congr (hashAssocBlk_congr hb) hn h
    | exact fun h => hashSumIterO_congr (hashAssocBlk_congr hb) hn h
    | exact fun h => fetchValuesO_congr hb hn h
    | exact fun h => catchBrkO_congr (fetchBlk_congr _ _ hb _ _) (fun _ _ _ => rfl) h
    | exact fun h => bindO_congr (fun _ => rfl) (fun _ _ _ hk => rowsBlock_congr hb hn hk) h
    | exact fun h => intToO_congr hb hn h
    | exact fun h => (nminBlockO_tame _ _ _ _ _).blkCongr (Φ := fun blk => nminBlockO _ blk _ _ _ _) hb h
    | (split
       · exact fun _ => rfl
       · exact fun h => strValBlockO_congr hb hn h)
    | exact fun _ => rfl

theorem hashBangSendO_eventually {mode : IntMode} {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (hashBangSendO mode blk n v f vs st)) :
    Eventually (fun F => hashBangSendO mode (BLK F) F v f vs st = hashBangSendO mode blk n v f vs st) := by
  revert h
  unfold hashBangSendO
  split <;>
    first
    | exact fun h => hashKeepBangO_eventually hb h
    | exact fun h => hashIterO_eventually (hashAssocBlk_eventually hb) h
    | exact fun h => hashSumIterO_eventually (hashAssocBlk_eventually hb) h
    | exact fun h => fetchValuesO_eventually hb h
    | exact fun h => catchBrkO_eventually (fetchBlk_eventually _ _ hb _ _) h
    | exact fun h => bindO_eventually (fun _ => Eventually.of fun _ => rfl) (fun _ _ _ hk => rowsBlock_eventually hb hk) h
    | exact fun h => intToO_eventually hb h
    | exact fun h => (nminBlockO_tame _ _ _ _ _).blkEventually (Φ := fun blk => nminBlockO _ blk _ _ _ _) hb h
    | (split
       · exact fun _ => Eventually.of fun _ => rfl
       · exact fun h => strValBlockO_eventually hb h)
    | exact fun _ => Eventually.of fun _ => rfl

theorem stepMoreO_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (stepMoreO mode blk n v f vs st)) : stepMoreO mode blk' n' v f vs st = stepMoreO mode blk n v f vs st := by
  revert h
  unfold stepMoreO
  split <;> first | exact fun h => numStepO_congr hb hn h | exact fun h => numStepKwO_congr hb hn h | exact fun h => fstepO_congr hb hn h | exact fun h => infStepO_congr hb hn h | exact fun h => strUptoO_congr hb hn h | exact fun h => strStepO_congr hb hn h | exact fun h => catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h | exact fun h => hashBangSendO_congr hb hn h | exact fun h => numObjStepO_congr hb hn h | (split <;> first | exact fun _ => rfl | exact fun h => numObjStepO_congr hb hn h) | (split <;> first | exact fun h => fstepO_congr hb hn h | (split <;> first | exact fun h => catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h | exact fun h => fstepO_congr hb hn h)) | (split <;> first | exact fun _ => rfl | (split <;> first | (split <;> first | exact fun h => infStepO_congr hb hn h | exact fun h => fstepO_congr hb hn h) | exact fun _ => rfl)) | exact fun _ => rfl

theorem stepMoreO_eventually {mode : IntMode} {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (stepMoreO mode blk n v f vs st)) :
    Eventually (fun F => stepMoreO mode (BLK F) F v f vs st = stepMoreO mode blk n v f vs st) := by
  revert h
  unfold stepMoreO
  split <;> first | exact fun h => numStepO_eventually hb h | exact fun h => numStepKwO_eventually hb h | exact fun h => fstepO_eventually hb h | exact fun h => infStepO_eventually hb h | exact fun h => strUptoO_eventually hb h | exact fun h => strStepO_eventually hb h | exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h | exact fun h => hashBangSendO_eventually hb h | exact fun h => numObjStepO_eventually hb h | (split <;> first | exact fun _ => Eventually.of fun _ => rfl | exact fun h => numObjStepO_eventually hb h) | (split <;> first | exact fun h => fstepO_eventually hb h | (split <;> first | exact fun h => catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h | exact fun h => fstepO_eventually hb h)) | (split <;> first | exact fun _ => Eventually.of fun _ => rfl | (split <;> first | (split <;> first | exact fun h => infStepO_eventually hb h | exact fun h => fstepO_eventually hb h) | exact fun _ => Eventually.of fun _ => rfl)) | exact fun _ => Eventually.of fun _ => rfl

/-! ### 中身を読みながらブロックを呼ぶ String のメソッド -/

theorem strLockO_congr {as : List Nat} {run run' : St → Outcome Value} {st : St}
    (hr : ∀ s, Conv (run s) → run' s = run s) (h : Conv (strLockO as run st)) : strLockO as run' st = strLockO as run st := by
  unfold strLockO at h ⊢
  dsimp only at h ⊢
  rw [hr _ (by simpa [Conv] using h)]

theorem strLockO_eventually {as : List Nat} {run : St → Outcome Value} {R : Nat → St → Outcome Value} {st : St}
    (hr : ∀ s, Conv (run s) → Eventually (fun F => R F s = run s)) (h : Conv (strLockO as run st)) :
    Eventually (fun F => strLockO as (R F) st = strLockO as run st) := by
  unfold strLockO at h ⊢
  dsimp only at h ⊢
  obtain ⟨N, hN⟩ := hr _ (by simpa [Conv] using h)
  exact ⟨N, fun F hF => by show (_, _) = _; rw [hN F hF]⟩

theorem gsubBangO_congr {blk blk' : List Value → St → Outcome Value} {n n' a : Nat} {f : String}
    {pl : Option (List Value × (List String → String))} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (gsubBangO blk n a f pl st)) : gsubBangO blk' n' a f pl st = gsubBangO blk n a f pl st := by
  revert h
  unfold gsubBangO
  repeat' split
  all_goals first | exact fun h => gsubRunO_congr hb hn h | exact fun _ => rfl

theorem gsubBangO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n a : Nat} {f : String} {pl : Option (List Value × (List String → String))} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (gsubBangO blk n a f pl st)) :
    Eventually (fun F => gsubBangO (BLK F) F a f pl st = gsubBangO blk n a f pl st) := by
  revert h
  unfold gsubBangO
  repeat' split
  all_goals first | exact fun h => gsubRunO_eventually hb h | exact fun _ => Eventually.of fun _ => rfl

/-- 受け手を書き換えてよい `scan` の繰り返し（`scanLiveO`）の `blockLoop_congr`。 -/
theorem scanLiveO_congr {blk blk' : List Value → St → Outcome Value} {a : Nat} {re : Value} {md : Bool}
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) :
    ∀ (n n' : Nat) (tr : Option (Option ReCaps × ReCaps)) (s : String) (ms : List ReCaps) (st : St), n ≤ n' → Conv (scanLiveO blk a re md n tr s ms st) →
      scanLiveO blk' a re md n' tr s ms st = scanLiveO blk a re md n tr s ms st
  | 0, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, n', tr, s, ms, st, hn, h => by
    obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    cases ms with
    | nil => rfl
    | cons caps ms =>
      simp only [scanLiveO] at h ⊢
      refine bindO_congr (fun hc => hb _ _ hc) (fun _ st1 _ hk => ?_) h
      revert hk
      split
      · split
        · exact fun hk => scanLiveO_congr hb n n' _ _ _ _ (by omega) hk
        · split
          · exact fun hk => scanLiveO_congr hb n n' _ _ _ _ (by omega) hk
          · exact fun _ => rfl
      · exact fun _ => rfl

/-- `scanLiveO_congr` の「十分大きい fuel」版。 -/
theorem scanLiveO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value} {a : Nat}
    {re : Value} {md : Bool} (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s)) :
    ∀ (n : Nat) (tr : Option (Option ReCaps × ReCaps)) (s : String) (ms : List ReCaps) (st : St), Conv (scanLiveO blk a re md n tr s ms st) →
      ∃ N, ∀ F G, N ≤ F → N ≤ G → scanLiveO (BLK G) a re md F tr s ms st = scanLiveO blk a re md n tr s ms st
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, tr, s, [], st, _ => ⟨1, fun F G hF _ => by
      obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
      rfl⟩
  | n + 1, tr, s, caps :: ms, st, h => by
    simp only [scanLiveO] at h
    have hc : Conv (blk [mdVal re s caps] st) := (conv_bindO h).1
    obtain ⟨N1, hN1⟩ := hb _ st hc
    rcases hbx : blk [mdVal re s caps] st with ⟨e | v, st1⟩
    · refine ⟨N1 + 1, fun F G hF hG => ?_⟩
      obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
      simp only [scanLiveO, hN1 G (by omega), hbx, bindO]
    · simp only [hbx, bindO] at h
      suffices key : ∃ N, ∀ F G, N ≤ F → N ≤ G → scanLiveO (BLK G) a re md (F + 1) tr s (caps :: ms) st =
          scanLiveO blk a re md (n + 1) tr s (caps :: ms) st from by
        obtain ⟨N2, hN2⟩ := key
        refine ⟨N2 + 1, fun F G hF hG => ?_⟩
        obtain ⟨F, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
        exact hN2 F G (by omega) (by omega)
      cases hg : strGetF st1.heap a with
      | none => exact ⟨N1, fun F G _ hG => by simp only [scanLiveO, hN1 G hG, hbx, bindO, hg]⟩
      | some t =>
        simp only [hg] at h
        by_cases ht : t = s
        · simp only [ht, ite_true] at h
          obtain ⟨N2, hN2⟩ := scanLiveO_eventually hb n _ _ _ _ h
          exact ⟨N1 + N2, fun F G hF hG => by
            simp only [scanLiveO, hN1 G (by omega), hbx, bindO, hg, ht, ite_true, hN2 F G (by omega) (by omega)]⟩
        · simp only [ht, ite_false] at h
          cases hr : reHitsAfter re t caps with
          | none => exact ⟨N1, fun F G _ hG => by simp only [scanLiveO, hN1 G hG, hbx, bindO, hg, ht, ite_false, hr]⟩
          | some ms' =>
            simp only [hr] at h
            obtain ⟨N2, hN2⟩ := scanLiveO_eventually hb n _ _ _ _ h
            exact ⟨N1 + N2, fun F G hF hG => by
              simp only [scanLiveO, hN1 G (by omega), hbx, bindO, hg, ht, ite_false, hr, hN2 F G (by omega) (by omega)]⟩

theorem refScanO_congr {blk blk' : List Value → St → Outcome Value} {n n' a : Nat} {md spread : Bool} {s : String} {re : Value}
    {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (refScanO blk n md spread a s re st)) :
    refScanO blk' n' md spread a s re st = refScanO blk n md spread a s re st := by
  revert h
  unfold refScanO
  split
  · exact fun h => catchBrkO_congr (scanLiveO_congr (mdScanBlk_congr _ _ hb) n n' _ _ _ _ hn) (fun _ _ _ => rfl) h
  · exact fun _ => rfl

theorem refScanO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value} {n a : Nat}
    {md spread : Bool} {s : String} {re : Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (refScanO blk n md spread a s re st)) :
    Eventually (fun F => refScanO (BLK F) F md spread a s re st = refScanO blk n md spread a s re st) := by
  revert h
  unfold refScanO
  split
  · refine fun h => catchBrkO_eventually (fun hc => ?_) h
    obtain ⟨N, hN⟩ := scanLiveO_eventually (mdScanBlk_eventually _ _ hb) n _ _ _ _ hc
    exact ⟨N, fun F hF => hN F F hF hF⟩
  · exact fun _ => Eventually.of fun _ => rfl

theorem strMutRunO_congr {blk blk' : List Value → St → Outcome Value} {n n' a : Nat} {s f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strMutRunO blk n a s f vs st)) : strMutRunO blk' n' a s f vs st = strMutRunO blk n a s f vs st := by
  revert h
  unfold strMutRunO
  split <;> first
    | exact fun h => gsubBangO_congr hb hn h
    | exact fun h => gsubBangO_congr (mdWholeBlk_congr _ _ hb) hn h
    | (split
       · split
         · exact fun h => gsubBangO_congr hb hn h
         · exact fun h => gsubBangO_congr (fun _ _ hc => bindO_congr (fun h' => hb _ _ h') (fun _ _ _ _ => rfl) hc) hn h
         · exact fun _ => rfl
       · exact fun _ => rfl)
    | exact fun h => refScanO_congr hb hn h
    | exact fun h => strItemsO_congr hb hn h
    | exact fun h => strValBlockO_congr hb hn h
    | exact fun _ => rfl

theorem strMutRunO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n a : Nat} {s f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strMutRunO blk n a s f vs st)) :
    Eventually (fun F => strMutRunO (BLK F) F a s f vs st = strMutRunO blk n a s f vs st) := by
  revert h
  unfold strMutRunO
  split <;> first
    | exact fun h => gsubBangO_eventually hb h
    | exact fun h => gsubBangO_eventually (mdWholeBlk_eventually _ _ hb) h
    | (split
       · split
         · exact fun h => gsubBangO_eventually hb h
         · exact fun h => gsubBangO_eventually (BLK := fun F ws s1 => bindO (BLK F ws s1) (fun _ s2 => (.ok .nil, s2)))
             (fun _ _ hc => bindO_eventually (K := fun _ _ s2 => (.ok .nil, s2)) (fun h' => hb _ _ h')
               (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h
         · exact fun _ => Eventually.of fun _ => rfl
       · exact fun _ => Eventually.of fun _ => rfl)
    | exact fun h => refScanO_eventually hb h
    | exact fun h => strItemsO_eventually hb h
    | exact fun h => strValBlockO_eventually hb h
    | exact fun _ => Eventually.of fun _ => rfl

theorem strMutBlkO_congr {blk blk' : List Value → St → Outcome Value} {n n' a : Nat} {s f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strMutBlkO blk n a s f vs st)) : strMutBlkO blk' n' a s f vs st = strMutBlkO blk n a s f vs st := by
  unfold strMutBlkO at h ⊢
  by_cases h1 : isFrozenAt st.heap a = true
  · simp only [h1, ite_true] at h ⊢
    by_cases h2 : ["gsub!", "%gsub_pack!", "sub!", "%gsub_blk!", "%sub_blk!"].contains f = true
    · simp only [h2, ite_true]
    · by_cases h3 : (strOpenPats st.heap vs).isEmpty = true
      · simp only [h2, h3, ite_true, ite_false, Bool.false_eq_true] at h ⊢
        exact strMutRunO_congr hb hn h
      · simp only [h2, h3, ite_false, Bool.false_eq_true]
  · simp only [h1, ite_false, Bool.false_eq_true] at h ⊢
    exact strLockO_congr (fun _ hc => strMutRunO_congr (strLockBlk_congr _ _ (strRelockBlk_congr _ _ hb)) hn hc) h

theorem strMutBlkO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n a : Nat} {s f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strMutBlkO blk n a s f vs st)) :
    Eventually (fun F => strMutBlkO (BLK F) F a s f vs st = strMutBlkO blk n a s f vs st) := by
  unfold strMutBlkO at h ⊢
  by_cases h1 : isFrozenAt st.heap a = true
  · simp only [h1, ite_true] at h ⊢
    by_cases h2 : ["gsub!", "%gsub_pack!", "sub!", "%gsub_blk!", "%sub_blk!"].contains f = true
    · simp only [h2, ite_true]; exact Eventually.of fun _ => trivial
    · by_cases h3 : (strOpenPats st.heap vs).isEmpty = true
      · simp only [h2, h3, ite_true, ite_false, Bool.false_eq_true] at h ⊢
        exact strMutRunO_eventually hb h
      · simp only [h2, h3, ite_false, Bool.false_eq_true]; exact Eventually.of fun _ => trivial
  · simp only [h1, ite_false, Bool.false_eq_true] at h ⊢
    exact strLockO_eventually (fun _ hc => strMutRunO_eventually (strLockBlk_eventually _ _ (strRelockBlk_eventually _ _ hb)) hc) h

theorem strBlockO_congr {blk blk' : List Value → St → Outcome Value} {n n' a : Nat} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (strBlockO blk n a f vs st)) : strBlockO blk' n' a f vs st = strBlockO blk n a f vs st := by
  revert h
  unfold strBlockO
  split <;> intro h <;> first
    | exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
    | exact strMatchBlkO_congr hb hn h
    | exact strValBlockO_congr hb hn h
    | (revert h; split <;> intro h <;> first | exact strMutBlkO_congr hb hn h | exact catchBrkO_congr (blockLoop_congr hb n n' 0 _ hn) (fun _ _ _ => rfl) h | exact strUptoO_congr hb hn h | rfl)
    | rfl

theorem strBlockO_eventually {blk : List Value → St → Outcome Value} {BLK : Nat → List Value → St → Outcome Value}
    {n a : Nat} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (strBlockO blk n a f vs st)) :
    Eventually (fun F => strBlockO (BLK F) F a f vs st = strBlockO blk n a f vs st) := by
  revert h
  unfold strBlockO
  split <;> intro h <;> first
    | exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
    | exact strMatchBlkO_eventually hb h
    | exact strValBlockO_eventually hb h
    | (revert h; split <;> intro h <;> first | exact strMutBlkO_eventually hb h | exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h | exact strUptoO_eventually hb h | exact Eventually.of fun _ => rfl)
    | exact Eventually.of fun _ => rfl

/-! ## ブロックつきの Array#sort・sort!（docs/decisions/2026-12-13-array-rest.md） -/

theorem blkCmpO_tame : TameCmp (fun inv => blkCmpO (inv "")) := fun x y st =>
  Tame.post (fun r => blkCmpO (fun _ _ => r) x y st) (Tame.call "" [x, y] st) fun r h => by
    obtain ⟨r, s⟩ := r
    intro hr
    simp only at hr
    subst hr
    exact h rfl

theorem blkCmpRowO_tame (i : Nat) (x : Value) :
    ∀ (j : Nat) (ys : List Value) (st : St), Tame Conv (fun inv => blkCmpRowO (inv "") i x j ys st)
  | _, [], _ => Tame.const _
  | j, y :: ys, st => by
    simp only [blkCmpRowO]
    split
    · exact Tame.bindO (blkCmpRowO_tame i x (j + 1) ys st) fun _ _ => Tame.const _
    · exact Tame.bindO (blkCmpO_tame x y st) fun _ s => Tame.bindO (blkCmpRowO_tame i x (j + 1) ys s) fun _ _ => Tame.const _

theorem blkCmpTableO_tame (all : List Value) :
    ∀ (i : Nat) (xs : List Value) (st : St), Tame Conv (fun inv => blkCmpTableO (inv "") all i xs st)
  | _, [], _ => Tame.const _
  | i, x :: xs, st => by
    simp only [blkCmpTableO]
    exact Tame.bindO (blkCmpRowO_tame i x 0 all st) fun _ s => Tame.bindO (blkCmpTableO_tame all (i + 1) xs s) fun _ _ => Tame.const _

theorem sortBlockO_tame (xs : List Value) (st : St) : Tame Conv (fun inv => sortBlockO (inv "") xs st) :=
  Tame.bindO (blkCmpTableO_tame xs 0 xs st) fun _ _ => Tame.const _

theorem sortBlockModeO_tame (mode : IntMode) (xs : List Value) (st : St) : Tame Conv (fun inv => sortBlockModeO mode (inv "") xs st) := by
  refine Tame.comp (K := fun inv r => match r with
      | (.error (.outOfModel m), st') => if sortStepsKnown mode xs.length then spinelSortO (inv "") xs st else (.error (.outOfModel m), st')
      | r => r) (sortBlockO_tame xs st) (fun r => ?_) fun inv r h => ?_
  · split
    · split
      · exact sortAnyO_tame blkSignO_tame xs st
      · exact Tame.const _
    · exact Tame.const _
  · obtain ⟨r, s⟩ := r
    intro hr
    simp only at hr
    subst hr
    exact h rfl

theorem arySortBlockO_tame (mode : IntMode) (a : Nat) (bang : Bool) (st : St) : Tame Conv (fun inv => arySortBlockO mode (inv "") a bang st) := by
  unfold arySortBlockO
  repeat' split
  all_goals first
    | exact Tame.catchBrkO _ (sortBangO_tame _ _ _ (sortBlockModeO_tame _ _ _))
    | exact Tame.catchBrkO _ (sortBlockModeO_tame _ _ _)
    | exact Tame.const _

theorem blockSendO_congr {mode : IntMode} {blk blk' : List Value → St → Outcome Value} {n n' : Nat} {v : Value} {f : String}
    {vs : List Value} {st : St} (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (blockSendO mode blk n v f vs st)) : blockSendO mode blk' n' v f vs st = blockSendO mode blk n v f vs st := by
  revert h
  unfold blockSendO
  split <;> intro h <;>
    first
    | exact catchBrkO_congr (blockLoop_congr hb n n' 0 st hn) (fun _ _ _ => rfl) h
    | exact catchBrkO_congr (blockLoop_congr (postBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h
    | exact hashEachO_congr hb hn h
    | exact hashIterO_congr (hashAssocBlk_congr hb) hn h
    | exact hashIterO_congr (hashEntryBlk_congr hb) hn h
    | exact sumStopO_congr hb hn h
    | exact hashSumIterO_congr (hashEntryBlk_congr hb) hn h
    | exact hashSelO_congr hb hn h
    | exact injectO_congr hb hn h
    | exact catchBrkO_congr (blockLoop_congr (postBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) (by unfold eachIdxO at h; exact h)
    | exact eachSliceO_congr hb hn h
    | exact catchBrkO_congr (blockLoop_congr (memoBlk_congr hb) n n' 0 st hn) (fun _ _ _ => rfl) h
    | exact stepO_congr hb hn h
    | exact fstepO_congr hb hn h
    | exact stepMoreO_congr hb hn h
    | exact (arySortBlockO_tame _ _ _ _).blkCongr (Φ := fun blk => arySortBlockO _ blk _ _ _) hb h
    | rfl
    | (split at h
       · exact eachSliceO_congr hb hn h
       · rfl)

theorem blockSendO_eventually {mode : IntMode} {blk : List Value → St → Outcome Value}
    {BLK : Nat → List Value → St → Outcome Value}
    {n : Nat} {v : Value} {f : String} {vs : List Value} {st : St}
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (blockSendO mode blk n v f vs st)) :
    Eventually (fun F => blockSendO mode (BLK F) F v f vs st = blockSendO mode blk n v f vs st) := by
  revert h
  unfold blockSendO
  split <;> intro h <;>
    first
    | exact catchBrkO_eventually (fun hc => blockLoop_eventually' hb hc) h
    | exact catchBrkO_eventually (fun hc => blockLoop_eventually' (postBlk_eventually hb) hc) h
    | exact hashEachO_eventually hb h
    | exact hashIterO_eventually (hashAssocBlk_eventually hb) h
    | exact hashIterO_eventually (hashEntryBlk_eventually hb) h
    | exact sumStopO_eventually hb h
    | exact hashSumIterO_eventually (hashEntryBlk_eventually hb) h
    | exact hashSelO_eventually hb h
    | exact injectO_eventually hb h
    | exact catchBrkO_eventually (fun hc => blockLoop_eventually' (postBlk_eventually hb) hc) (by unfold eachIdxO at h; exact h)
    | exact eachSliceO_eventually hb h
    | exact catchBrkO_eventually (fun hc => blockLoop_eventually' (memoBlk_eventually hb) hc) h
    | exact stepO_eventually hb h
    | exact fstepO_eventually hb h
    | exact stepMoreO_eventually hb h
    | exact (arySortBlockO_tame _ _ _ _).blkEventually (Φ := fun blk => arySortBlockO _ blk _ _ _) hb h
    | exact Eventually.of fun _ => rfl
    | (split at h
       · exact eachSliceO_eventually hb h
       · exact Eventually.of fun _ => rfl)

/-! ## yield の補題 -/

/-- 渡されたブロックが（fuel 切れでなければ）一致する。両方ともないか、両方あって一致する。 -/
def BlkAgree : Option Blk → Option Blk → Prop
  | none, none => True
  | some b, some b' => ∀ ws s, Conv (b ws s) → b' ws s = b ws s
  | _, _ => False

theorem BlkAgree.refl : ∀ b : Option Blk, BlkAgree b b
  | none => trivial
  | some _ => fun _ _ _ => rfl

/-- 評価器の側のブロック（fuel `F` ごとに作られる `B F`）が、Lean のコードの側のブロック `b` と、十分大きな fuel で一致する。 -/
def BlkEv (B : Nat → Option Blk) : Option Blk → Prop
  | none => ∀ F, B F = none
  | some y => ∃ X : Nat → Blk, (∀ F, B F = some (X F)) ∧ ∀ ws s, Conv (y ws s) → Eventually (fun F => X F ws s = y ws s)

theorem BlkEv.none' : BlkEv (fun _ => none) none := fun _ => rfl

theorem BlkEv.some_of {X : Nat → Blk} {y : Blk} (h : ∀ ws s, Conv (y ws s) → Eventually (fun F => X F ws s = y ws s)) :
    BlkEv (fun F => some (X F)) (some y) := ⟨X, fun _ => rfl, h⟩

theorem BlkEv.shift {B : Nat → Option Blk} {b : Option Blk} (h : BlkEv B b) : BlkEv (fun F => B (F + 1)) b := by
  cases b with
  | none => exact fun F => h (F + 1)
  | some y =>
    obtain ⟨X, hX, hy⟩ := h
    refine ⟨fun F => X (F + 1), fun F => hX (F + 1), fun ws s hc => ?_⟩
    obtain ⟨N, hN⟩ := hy ws s hc
    exact ⟨N, fun F hF => hN (F + 1) (by omega)⟩

theorem yieldO_congr {b b' : Option Blk} {vs : List Value} {st : St} (hb : BlkAgree b b')
    (h : Conv (yieldO b vs st)) : yieldO b' vs st = yieldO b vs st := by
  unfold yieldO at h ⊢
  cases hm : List.lookup blockMarker st.env with
  | none => rfl
  | some _ =>
    rw [hm] at h
    cases b <;> cases b' <;> simp_all [BlkAgree]

theorem yieldO_eventually {B : Nat → Option Blk} {b : Option Blk} {vs : List Value} {st : St} (hb : BlkEv B b)
    (h : Conv (yieldO b vs st)) : Eventually (fun F => yieldO (B F) vs st = yieldO b vs st) := by
  unfold yieldO at h ⊢
  cases hm : List.lookup blockMarker st.env with
  | none => exact Eventually.of fun _ => rfl
  | some _ =>
    rw [hm] at h
    cases b with
    | none => exact Eventually.of fun F => by simp [hb F]
    | some y =>
      obtain ⟨X, hX, hy⟩ := hb
      exact (hy vs st h).mono fun F hF => by simp [hX F, hF]

theorem yieldBlkO_congr {ps ls : List String} {run run' : St → Outcome Value} {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → run' s = run s) (h : Conv (yieldBlkO ps ls run ws st)) :
    yieldBlkO ps ls run' ws st = yieldBlkO ps ls run ws st := by
  unfold yieldBlkO at h ⊢
  cases hfr : st.frames with
  | nil => rfl
  | cons E F =>
    simp only [hfr] at h ⊢
    exact excO_congr (fun h => handleO_congr (fun hc => by rw [hr _ (conv_of_retToO hc)])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) h) h

theorem yieldBlkO_eventually {ps ls : List String} {run : St → Outcome Value} {R : Nat → St → Outcome Value}
    {ws : List Value} {st : St}
    (hr : ∀ s, Conv (run s) → Eventually (fun F => R F s = run s)) (h : Conv (yieldBlkO ps ls run ws st)) :
    Eventually (fun F => yieldBlkO ps ls (R F) ws st = yieldBlkO ps ls run ws st) := by
  unfold yieldBlkO at h ⊢
  cases hfr : st.frames with
  | nil => exact Eventually.of fun _ => rfl
  | cons E F =>
    simp only [hfr] at h ⊢
    exact excO_eventually (fun h => handleO_eventually (X := fun F' => retToO (.retOut F.length) (R F' _)) (K := fun _ => _)
      (KB := fun _ => _)
      (fun hc => (hr _ (conv_of_retToO hc)).mono fun F' hF => by simp only [hF])
      (fun _ _ _ => Eventually.of fun _ => rfl) (fun _ _ _ => Eventually.of fun _ => rfl) h) h

theorem conv_of_callBlockO {inv : St → Outcome Value} {st : St} (h : Conv (callBlockO inv st)) :
    Conv (inv { st with frames := st.env :: st.frames }) := by
  unfold callBlockO at h
  revert h
  rcases inv { st with frames := st.env :: st.frames } with ⟨e | _, _⟩
  · cases e <;> simp [Conv]
  · intro _; exact conv_ok _ _

theorem callBlockO_congr {inv inv' : St → Outcome Value} {st : St}
    (hi : Conv (inv { st with frames := st.env :: st.frames }) →
      inv' { st with frames := st.env :: st.frames } = inv { st with frames := st.env :: st.frames })
    (h : Conv (callBlockO inv st)) : callBlockO inv' st = callBlockO inv st := by
  have hc := conv_of_callBlockO h
  unfold callBlockO
  rw [hi hc]

theorem callBlockO_eventually {inv : St → Outcome Value} {I : Nat → St → Outcome Value} {st : St}
    (hi : Conv (inv { st with frames := st.env :: st.frames }) →
      Eventually (fun F => I F { st with frames := st.env :: st.frames } = inv { st with frames := st.env :: st.frames }))
    (h : Conv (callBlockO inv st)) : Eventually (fun F => callBlockO (I F) st = callBlockO inv st) := by
  have hc := conv_of_callBlockO h
  unfold callBlockO
  exact (hi hc).mono fun F hF => by rw [hF]

theorem blockDispatchO_congr {mode : IntMode} {inv inv' : String → List Value → St → Outcome Value} {blk blk' : Blk} {n n' : Nat}
    {v : Value} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → inv' g ws s = inv g ws s)
    (hb : ∀ ws s, Conv (blk ws s) → blk' ws s = blk ws s) (hn : n ≤ n')
    (h : Conv (blockDispatchO mode inv blk n v f vs st)) :
    blockDispatchO mode inv' blk' n' v f vs st = blockDispatchO mode inv blk n v f vs st := by
  cases v with
  | obj c fs =>
    simp only [blockDispatchO] at h ⊢
    by_cases hf : f = "initialize"
    · simp [hf]
    · simp only [hf, ite_false] at h ⊢
      exact callBlockO_congr (hi _ _ _) h
  | ref c a =>
    simp only [blockDispatchO] at h ⊢
    by_cases ha : c = "Array" ∨ c = "Hash"
    · simp only [ha, ite_true] at h ⊢
      by_cases he : enumFallback c f true = true
      · simp only [he, ite_true] at h ⊢
        exact callBlockO_congr (hi _ _ _) h
      · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
        exact blockSendO_congr hb hn h
    · simp only [ha, ite_false] at h ⊢
      by_cases hs : c = "String" ∧ isReservedOpen "String" f = true
      · simp only [hs, and_self, ite_true] at h ⊢
        split
        · rename_i hg
          simp only [hg, ite_true] at h
          exact dispatchO_congr hi h
        · rename_i hg
          simp only [hg, ite_false] at h
          exact strBlockO_congr hb hn h
      simp only [hs, ite_false] at h ⊢
      by_cases hp : c = "Proc" ∧ procCallAlias f = true
      · simp only [hp, and_self, ite_true] at h ⊢
        split at h
        · rename_i hh; simp only [hh, ite_true]
        · rename_i hh; simp only [hh, Bool.false_eq_true, ite_false]; exact hi _ _ _ h
      simp only [hp, ite_false] at h ⊢
      by_cases hf : f = "initialize"
      · simp [hf]
      · simp only [hf, ite_false] at h ⊢
        exact callBlockO_congr (hi _ _ _) h
  | range x y z =>
    simp only [blockDispatchO] at h ⊢
    by_cases he : enumFallback "Range" f true = true
    · simp only [he, ite_true] at h ⊢
      exact callBlockO_congr (hi _ _ _) h
    · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
      exact blockSendO_congr hb hn h
  | frange x y z =>
    simp only [blockDispatchO] at h ⊢
    by_cases hm : frangeBlockFallback x y f = true
    · simp only [hm, ite_true] at h ⊢
      exact callBlockO_congr (hi _ _ _) h
    · simp only [hm, Bool.false_eq_true, ite_false] at h ⊢
      exact blockSendO_congr hb hn h
  | int _ | bool _ | nil | str _ | float _ | sym _ | exc _ _ => exact blockSendO_congr hb hn h

theorem blockDispatchO_eventually {mode : IntMode} {inv : String → List Value → St → Outcome Value}
    {I : Nat → String → List Value → St → Outcome Value} {blk : Blk} {BLK : Nat → Blk} {n : Nat}
    {v : Value} {f : String} {vs : List Value} {st : St}
    (hi : ∀ g ws s, Conv (inv g ws s) → Eventually (fun F => I F g ws s = inv g ws s))
    (hb : ∀ ws s, Conv (blk ws s) → Eventually (fun F => BLK F ws s = blk ws s))
    (h : Conv (blockDispatchO mode inv blk n v f vs st)) :
    Eventually (fun F => blockDispatchO mode (I F) (BLK F) F v f vs st = blockDispatchO mode inv blk n v f vs st) := by
  cases v with
  | obj c fs =>
    simp only [blockDispatchO] at h ⊢
    by_cases hf : f = "initialize"
    · exact Eventually.of fun _ => by simp only [hf, ite_true]
    · simp only [hf, ite_false] at h ⊢
      exact callBlockO_eventually (hi _ _ _) h
  | ref c a =>
    simp only [blockDispatchO] at h ⊢
    by_cases ha : c = "Array" ∨ c = "Hash"
    · simp only [ha, ite_true] at h ⊢
      by_cases he : enumFallback c f true = true
      · simp only [he, ite_true] at h ⊢
        exact callBlockO_eventually (hi _ _ _) h
      · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
        exact blockSendO_eventually hb h
    · simp only [ha, ite_false] at h ⊢
      by_cases hs : c = "String" ∧ isReservedOpen "String" f = true
      · simp only [hs, and_self, ite_true] at h ⊢
        split
        · rename_i hg
          simp only [hg, ite_true] at h
          exact dispatchO_eventually hi h
        · rename_i hg
          simp only [hg, ite_false] at h
          exact strBlockO_eventually hb h
      simp only [hs, ite_false] at h ⊢
      by_cases hp : c = "Proc" ∧ procCallAlias f = true
      · simp only [hp, and_self, ite_true] at h ⊢
        split at h
        · rename_i hh; exact Eventually.of fun _ => by simp only [hh, ite_true]
        · rename_i hh; simp only [hh, Bool.false_eq_true, ite_false]; exact hi _ _ _ h
      simp only [hp, ite_false] at h ⊢
      by_cases hf : f = "initialize"
      · exact Eventually.of fun _ => by simp only [hf, ite_true]
      · simp only [hf, ite_false] at h ⊢
        exact callBlockO_eventually (hi _ _ _) h
  | range x y z =>
    simp only [blockDispatchO] at h ⊢
    by_cases he : enumFallback "Range" f true = true
    · simp only [he, ite_true] at h ⊢
      exact callBlockO_eventually (hi _ _ _) h
    · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
      exact blockSendO_eventually hb h
  | frange x y z =>
    simp only [blockDispatchO] at h ⊢
    by_cases hm : frangeBlockFallback x y f = true
    · simp only [hm, ite_true] at h ⊢
      exact callBlockO_eventually (hi _ _ _) h
    · simp only [hm, Bool.false_eq_true, ite_false] at h ⊢
      exact blockSendO_eventually hb h
  | int _ | bool _ | nil | str _ | float _ | sym _ | exc _ _ => exact blockSendO_eventually hb h

theorem whileLoop_succ (cond body : RubyM Value) (c : Ctx) (i : Nat) (st : St) :
    whileLoop cond body c (i + 1) st =
      bindO (cond c st) (fun vc st1 =>
        if vc.truthy then handleO (body c st1) (fun _ st2 => whileLoop cond body c i st2) (fun v st2 => (.ok v, st2))
        else (.ok .nil, st1)) := by
  simp only [whileLoop]
  rcases cond c st with ⟨_ | vc, st1⟩
  · rfl
  · simp only [bindO_ok]
    split
    · rcases body c st1 with ⟨e | _, _⟩
      · cases e <;> rfl
      · rfl
    · rfl

/-! ## 評価器の単調性 -/

section Mono
variable {mode : IntMode} {ms : Methods}

theorem eval_succ : ∀ F,
    (∀ e st b b', BlkAgree b b' → Conv (eval mode ms F e st b) → eval mode ms (F + 1) e st b' = eval mode ms F e st b) ∧
    (∀ as st b b', BlkAgree b b' → Conv (evalArgs mode ms F as st b) →
      evalArgs mode ms (F + 1) as st b' = evalArgs mode ms F as st b)
  | 0 => ⟨fun _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ h => absurd rfl h⟩
  | F + 1 => by
    obtain ⟨ih, iha⟩ := eval_succ F
    refine ⟨fun e st b b' hb h => ?_, fun as st b b' hb h => ?_⟩
    · cases e with
      | int _ | bool _ | nil | var _ | str _ | self | ivar _ | float _ _ | blockGiven | cvar _ | procLit _ _ _ _ | sym _ | const _ => rfl
      | cassign x e =>
        rw [eval_cassign] at h ⊢; rw [eval_cassign]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | callProc f args pe =>
        rw [eval_callProc] at h ⊢; rw [eval_callProc]
        exact bindO_congr (iha args st b b' hb) (fun _ s1 _ hk => bindO_congr (ih pe s1 b b' hb)
          (fun _ _ _ hd => homeO_congr (fun hd' => invokeO_congr (fun m s hm => ih m.body s b b' hb hm) hd') hd) hk) h
      | sendProc r f args pe =>
        rw [eval_sendProc] at h ⊢; rw [eval_sendProc]
        exact bindO_congr (ih r st b b' hb) (fun _ s1 _ hk => bindO_congr (iha args s1 b b' hb)
          (fun _ s2 _ hk2 => bindO_congr (ih pe s2 b b' hb)
            (fun _ _ _ hd => homeO_congr (fun hd' => procDispatchO_congr (fun _ _ _ hc =>
              invokeO_congr (fun m s hm => ih m.body s b b' hb hm) hc) hd') hd) hk2) hk) h
      | andOp x y =>
        rw [eval_andOp] at h ⊢; rw [eval_andOp]
        exact bindO_congr (ih x st b b' hb)
          (fun _ s1 _ hk => ite_congr' (fun _ hc => ih y s1 b b' hb hc) (fun _ _ => rfl) hk) h
      | orOp x y =>
        rw [eval_orOp] at h ⊢; rw [eval_orOp]
        exact bindO_congr (ih x st b b' hb)
          (fun _ s1 _ hk => ite_congr' (fun _ _ => rfl) (fun _ hc => ih y s1 b b' hb hc) hk) h
      | notOp e =>
        rw [eval_notOp] at h ⊢; rw [eval_notOp]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | caseWhen sub arms bodies =>
        rw [eval_caseWhen] at h ⊢; rw [eval_caseWhen]
        exact bindO_congr (ih sub st b b' hb)
          (fun _ s1 _ hk => caseO_congr (fun _ s hc => ih _ s b b' hb hc) hk) h
      | isA e cls =>
        rw [eval_isA] at h ⊢; rw [eval_isA]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | raiseC cls e =>
        rw [eval_raiseC] at h ⊢; rw [eval_raiseC]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | raiseV e =>
        rw [eval_raiseV] at h ⊢; rw [eval_raiseV]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | rescue body arms hs =>
        rw [eval_rescue] at h ⊢; rw [eval_rescue]
        exact rescueO_congr (ih body st b b' hb) (fun _ s hc => ih _ s b b' hb hc) h
      | ensure body e =>
        rw [eval_ensure] at h ⊢; rw [eval_ensure]
        exact ensureO_congr (ih body st b b' hb) (fun s hc => ih e s b b' hb hc) h
      | rescueEx body arms hs els he =>
        rw [eval_rescueEx] at h ⊢; rw [eval_rescueEx]
        exact rescueExO_congr (ih body st b b' hb) (fun _ s hc => ih _ s b b' hb hc)
          (fun v s hc => by
            cases he
            · rfl
            · exact ih els s b b' hb hc)
          (fun s hc => ih _ s b b' hb hc) h
      | retry => rfl
      | next e =>
        rw [eval_next] at h ⊢; rw [eval_next]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | brk e =>
        rw [eval_brk] at h ⊢; rw [eval_brk]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | ret e =>
        rw [eval_ret] at h ⊢; rw [eval_ret]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | callBlock f args ps ls body =>
        rw [eval_callBlock] at h ⊢; rw [eval_callBlock]
        have hy : BlkAgree (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' b)))
            (some (yieldBlkO ps ls (fun s'' => eval mode ms (F + 1) body s'' b'))) :=
          fun ws s hc => yieldBlkO_congr (fun s' hs => ih body s' b b' hb hs) hc
        exact bindO_congr (iha args st b b' hb)
          (fun _ _ _ hd => callBlockO_congr (fun hi => invokeO_congr (fun m s hm => ih m.body s _ _ hy hm) hi) hd) h
      | interp parts =>
        rw [eval_interp] at h ⊢; rw [eval_interp]
        exact bindO_congr (iha parts st b b' hb) (fun _ _ _ _ => rfl) h
      | send r f args =>
        rw [eval_send] at h ⊢; rw [eval_send]
        exact bindO_congr (ih r st b b' hb) (fun _ s1 _ hk => bindO_congr (iha args s1 b b' hb)
          (fun _ _ _ hd => dispatchO_congr (fun _ _ _ hc =>
            invokeO_congr (fun m s hm => ih m.body s b b' hb hm) hc) hd) hk) h
      | ivarSet x e =>
        rw [eval_ivarSet] at h ⊢; rw [eval_ivarSet]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | new cls args =>
        rw [eval_new] at h ⊢; rw [eval_new]
        exact bindO_congr (iha args st b b' hb)
          (fun _ s1 _ hk => invokeO_congr (fun m s hc => ih m.body s b b' hb hc) hk) h
      | arr es =>
        rw [eval_arr] at h ⊢; rw [eval_arr]
        exact bindO_congr (iha es st b b' hb) (fun _ _ _ _ => rfl) h
      | hash es =>
        rw [eval_hash] at h ⊢; rw [eval_hash]
        exact bindO_congr (iha es st b b' hb) (fun _ _ _ _ => rfl) h
      | sendBlock r f args ps ls body =>
        rw [eval_sendBlock] at h ⊢; rw [eval_sendBlock]
        have hy : BlkAgree (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' b)))
            (some (yieldBlkO ps ls (fun s'' => eval mode ms (F + 1) body s'' b'))) :=
          fun ws s hc => yieldBlkO_congr (fun s' hs => ih body s' b b' hb hs) hc
        exact bindO_congr (ih r st b b' hb) (fun _ s1 _ hk => bindO_congr (iha args s1 b b' hb)
          (fun _ _ _ hd => blockDispatchO_congr
            (fun _ _ _ hi => invokeO_congr (fun m s hm => ih m.body s _ _ hy hm) hi)
            (fun ws s hbk => blockO_congr (fun s' hs => ih body s' b b' hb hs) hbk)
            (Nat.le_succ F) hd) hk) h
      | yield args =>
        rw [eval_yield] at h ⊢; rw [eval_yield]
        exact bindO_congr (iha args st b b' hb) (fun _ _ _ hk => yieldO_congr hb hk) h
      | assign x e =>
        rw [eval_assign] at h ⊢; rw [eval_assign]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | neg e =>
        rw [eval_neg] at h ⊢; rw [eval_neg]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | binop op x y =>
        rw [eval_binop] at h ⊢; rw [eval_binop]
        exact bindO_congr (ih x st b b' hb) (fun _ s1 _ hk => bindO_congr (ih y s1 b b' hb) (fun _ _ _ _ => rfl) hk) h
      | opCall op x y =>
        rw [eval_opCall] at h ⊢; rw [eval_opCall]
        exact bindO_congr (ih x st b b' hb) (fun _ s1 _ hk => bindO_congr (ih y s1 b b' hb)
          (fun _ _ _ hd => binopD_congr (fun _ _ _ hc =>
            invokeO_congr (fun m s hm => ih m.body s b b' hb hm) hc) hd) hk) h
      | range x y ex =>
        rw [eval_range] at h ⊢; rw [eval_range]
        exact bindO_congr (ih x st b b' hb) (fun _ s1 _ hk => bindO_congr (ih y s1 b b' hb) (fun _ _ _ _ => rfl) hk) h
      | ite c t e =>
        rw [eval_ite] at h ⊢; rw [eval_ite]
        exact bindO_congr (ih c st b b' hb) (fun _ s1 _ hk => ih _ s1 b b' hb hk) h
      | seq x y =>
        rw [eval_seq] at h ⊢; rw [eval_seq]
        exact bindO_congr (ih x st b b' hb) (fun _ s1 _ hk => ih y s1 b b' hb hk) h
      | call f args =>
        rw [eval_call] at h ⊢; rw [eval_call]
        exact bindO_congr (iha args st b b' hb)
          (fun _ s1 _ hk => invokeO_congr (fun m s hc => ih m.body s b b' hb hc) hk) h
      | puts args =>
        rw [eval_puts] at h ⊢; rw [eval_puts]
        exact bindO_congr (iha args st b b' hb) (fun _ _ _ _ => rfl) h
      | pOut args =>
        rw [eval_pOut] at h ⊢; rw [eval_pOut]
        exact bindO_congr (iha args st b b' hb) (fun _ _ _ hd => pD_congr (fun _ _ _ hc =>
          invokeO_congr (fun m s hm => ih m.body s b b' hb hm) hc) hd) h
      | masgn ts args =>
        rw [eval_masgn] at h ⊢; rw [eval_masgn]
        exact bindO_congr (iha args st b b' hb) (fun _ _ _ _ => rfl) h
      | constSet x e =>
        rw [eval_constSet] at h ⊢; rw [eval_constSet]
        exact bindO_congr (ih e st b b' hb) (fun _ _ _ _ => rfl) h
      | printOut args =>
        rw [eval_printOut] at h ⊢; rw [eval_printOut]
        exact bindO_congr (iha args st b b' hb) (fun _ _ _ _ => rfl) h
      | whileLoop c y =>
        rw [eval_while] at h ⊢; rw [eval_while]
        refine bindO_congr (ih c st b b' hb) (fun vc s1 _ hk => ?_) h
        split
        · rename_i hv
          simp only [hv, ite_true] at hk
          exact handleO_congr (ih y s1 b b' hb) (fun _ s2 hw => ih _ s2 b b' hb hw) (fun _ _ _ => rfl) hk
        · rfl
      | doWhile y cnd =>
        rw [eval_doWhile] at h ⊢; rw [eval_doWhile]
        exact handleO_congr (ih y st b b' hb) (fun _ s1 hw => ih _ s1 b b' hb hw) (fun _ _ _ => rfl) h
    · cases as with
      | nil => rfl
      | cons a as =>
        rw [evalArgs_cons] at h ⊢; rw [evalArgs_cons]
        exact bindO_congr (ih a st b b' hb) (fun _ s1 _ hk => bindO_congr (iha as s1 b b' hb) (fun _ _ _ _ => rfl) hk) h

/-- **評価器の単調性**: fuel 切れでない結果は、fuel を増やしても変わらない。 -/
theorem eval_mono {F F' : Nat} {e : Expr} {st : St} (h : Conv (eval mode ms F e st)) (hF : F ≤ F') :
    eval mode ms F' e st = eval mode ms F e st := by
  obtain ⟨d, rfl⟩ : ∃ d, F' = F + d := ⟨F' - F, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, (eval_succ (F + d)).1 e st none none trivial (by rw [ih (by omega)]; exact h), ih (by omega)]

theorem evalArgs_mono {F F' : Nat} {as : List Expr} {st : St} (h : Conv (evalArgs mode ms F as st))
    (hF : F ≤ F') : evalArgs mode ms F' as st = evalArgs mode ms F as st := by
  obtain ⟨d, rfl⟩ : ∃ d, F' = F + d := ⟨F' - F, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, (eval_succ (F + d)).2 as st none none trivial (by rw [ih (by omega)]; exact h), ih (by omega)]

theorem runTop_mono {F F' : Nat} (hF : F ≤ F') :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (runTop mode F ms p st) →
      runTop mode F' ms p st = runTop mode F ms p st
  | [], _, _, _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_mono hF rest (m :: ms) st h
    · rfl
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_mono hF rest _ _ h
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
    denote call (.neg e) c st = bindO (denote call e c st) (fun v st' => negO c.mode v st') := rfl
theorem denote_binop (op : BinOp) (a b : Expr) :
    denote call (.binop op a b) c st =
      bindO (denote call a c st) (fun va st1 =>
        bindO (denote call b c st1) (fun vb st2 => binopO c.mode op va vb st2)) := rfl
theorem denote_opCall (op : BinOp) (a b : Expr) :
    denote call (.opCall op a b) c st =
      bindO (denote call a c st) (fun va st1 =>
        bindO (denote call b c st1) (fun vb st2 => binopD c.mode (fun g ws s => call g ws c s) op va vb st2)) := rfl
theorem denote_range (a b : Expr) (x : Bool) :
    denote call (.range a b x) c st =
      bindO (denote call a c st) (fun va st1 =>
        bindO (denote call b c st1) (fun vb st2 => liftE st2 (evalRange x va vb))) := rfl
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
theorem denote_pOut (args : List Expr) :
    denote call (.pOut args) c st = bindO (denoteArgs call args c st) (fun vs st1 => pM call vs c st1) := rfl

theorem denote_printOut (args : List Expr) :
    denote call (.printOut args) c st = bindO (denoteArgs call args c st) (fun vs st1 => printM vs c st1) := rfl
theorem denote_while (cnd b : Expr) :
    denote call (.whileLoop cnd b) c st = whileLoop (denote call cnd) (denote call b) c c.fuel st := rfl
theorem denote_doWhile (b cnd : Expr) :
    denote call (.doWhile b cnd) c st =
      handleO (denote call b c st) (fun _ st1 => whileLoop (denote call cnd) (denote call b) c c.fuel st1)
        (fun v st1 => (.ok v, st1)) := rfl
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
theorem denote_hash (es : List Expr) :
    denote call (.hash es) c st = bindO (denoteArgs call es c st) (fun vs st1 => hashLitO vs st1) := rfl
theorem denote_sendBlock (r : Expr) (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    denote call (.sendBlock r f args ps ls body) c st =
      bindO (denote call r c st) (fun v st1 =>
        bindO (denoteArgs call args c st1) (fun vs st2 =>
          blockDispatchO c.mode (fun g ws s => call g ws { c with blk := some (yieldBlkO ps ls (fun s => denote call body c s)) } s)
            (blockO ps ls (fun s => denote call body c s)) c.fuel v (pairBlockName ps v f) vs st2)) := rfl
theorem denote_yield (args : List Expr) :
    denote call (.yield args) c st = bindO (denoteArgs call args c st) (fun vs st1 => yieldO c.blk vs st1) := rfl
theorem denote_blockGiven : denote call .blockGiven c st = (.ok (.bool (List.lookup blockMarker st.env).isSome), st) := rfl
theorem denote_next (e : Expr) :
    denote call (.next e) c st = bindO (denote call e c st) (fun v st' => (.error (.next v), st')) := rfl
theorem denote_brk (e : Expr) :
    denote call (.brk e) c st = bindO (denote call e c st) (fun v st' => (.error (.brk v), st')) := rfl

theorem denote_ret (e : Expr) :
    denote call (.ret e) c st = bindO (denote call e c st) (fun v st' => (.error (.ret v), st')) := rfl
theorem denote_callBlock (f : String) (args : List Expr) (ps ls : List String) (body : Expr) :
    denote call (.callBlock f args ps ls body) c st =
      bindO (denoteArgs call args c st) (fun vs st1 =>
        callBlockO (call (blockName f) vs { c with blk := some (yieldBlkO ps ls (fun s => denote call body c s)) }) st1) := rfl
theorem denote_ivarSet (x : String) (e : Expr) :
    denote call (.ivarSet x e) c st = bindO (denote call e c st) (fun v st' => ivarSetO st' x v) := rfl
theorem denote_sym (s : String) : denote call (.sym s) c st = (.ok (.sym s), st) := rfl
theorem denote_const (x : String) : denote call (.const x) c st = constO st x := rfl
theorem denote_constSet (x : String) (e : Expr) :
    denote call (.constSet x e) c st = bindO (denote call e c st) (fun v st' => constSetO st' x v) := rfl
theorem denote_masgn (ts : List MTarget) (args : List Expr) :
    denote call (.masgn ts args) c st = bindO (denoteArgs call args c st) (fun vs st1 => masgnO ts vs st1) := rfl
theorem denote_new (cls : String) (args : List Expr) :
    denote call (.new cls args) c st =
      bindO (denoteArgs call args c st) (fun vs st1 => call (ctorName cls) (.obj cls [] :: vs) c st1) := rfl
theorem denote_cvar (x : String) : denote call (.cvar x) c st = cvarO st x := rfl
theorem denote_cassign (x : String) (e : Expr) :
    denote call (.cassign x e) c st = bindO (denote call e c st) (fun v st' => cassignO st' x v) := rfl
theorem denote_procLit (lam : Bool) (ps cs : List String) (body : Expr) :
    denote call (.procLit lam ps cs body) c st = procLitO lam ps cs body st := rfl
theorem denote_callProc (f : String) (args : List Expr) (pe : Expr) :
    denote call (.callProc f args pe) c st =
      bindO (denoteArgs call args c st) (fun vs st1 =>
        bindO (denote call pe c st1) (fun pv st2 => homeO pe.isBlockLit pv st2 (call (procArgName f) (pv :: vs) c st2))) := rfl
theorem denote_sendProc (r : Expr) (f : String) (args : List Expr) (pe : Expr) :
    denote call (.sendProc r f args pe) c st =
      bindO (denote call r c st) (fun v st1 =>
        bindO (denoteArgs call args c st1) (fun vs st2 =>
          bindO (denote call pe c st2) (fun pv st3 =>
            homeO pe.isBlockLit pv st3 (procDispatchO (fun g ws s => call g ws c s) v f vs pv st3)))) := rfl
theorem denote_andOp (a b : Expr) :
    denote call (.andOp a b) c st =
      bindO (denote call a c st) (fun va st1 => if va.truthy then denote call b c st1 else (.ok va, st1)) := by
  show bindO _ _ = bindO _ _
  congr 1; funext va st1
  by_cases hv : va.truthy = true <;> simp [hv]
theorem denote_orOp (a b : Expr) :
    denote call (.orOp a b) c st =
      bindO (denote call a c st) (fun va st1 => if va.truthy then (.ok va, st1) else denote call b c st1) := by
  show bindO _ _ = bindO _ _
  congr 1; funext va st1
  by_cases hv : va.truthy = true <;> simp [hv]
theorem denote_notOp (e : Expr) :
    denote call (.notOp e) c st = bindO (denote call e c st) (fun v st1 => (.ok (.bool !v.truthy), st1)) := rfl
theorem pickM_denoteList : ∀ (bodies : List Expr) (i : Nat),
    pickM (denoteList call bodies) i = denote call (pickBody bodies i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, i + 1 => pickM_denoteList bs i
theorem denote_isA (e : Expr) (cls : String) :
    denote call (.isA e cls) c st = bindO (denote call e c st) (fun v st1 => (.ok (.bool (isAVH st1.heap v cls)), st1)) := rfl
theorem denote_raiseC (cls : String) (e : Expr) :
    denote call (.raiseC cls e) c st = bindO (denote call e c st) (fun v st1 => liftE st1 (raiseCE cls v)) := rfl
theorem denote_raiseV (e : Expr) :
    denote call (.raiseV e) c st = bindO (denote call e c st) (fun v st1 => liftE st1 (raiseVE v)) := rfl
theorem denote_rescue (body : Expr) (arms : List RescueArm) (hs : List Expr) :
    denote call (.rescue body arms hs) c st =
      rescueO c.mode arms (denote call body c st) (fun i s => denote call (pickBody hs i) c s) := by
  show rescueO c.mode arms (denote call body c st) (fun i s => pickM (denoteList call hs) i c s) = _
  simp only [pickM_denoteList]
theorem denote_ensure (body e : Expr) :
    denote call (.ensure body e) c st = ensureO (denote call body c st) (fun s => denote call e c s) := rfl
theorem denote_rescueEx (body : Expr) (arms : List RescueArm) (hs : List Expr) (els : Expr) (he : Bool) :
    denote call (.rescueEx body arms hs els he) c st =
      rescueLoop (denote call body) arms (denoteList call hs) (denote call els) he c c.fuel st := rfl
theorem denote_retry : denote call .retry c st = (.error .retry, st) := rfl
theorem rescueLoop_succ_denote (body : Expr) (arms : List RescueArm) (hs : List Expr) (els : Expr) (he : Bool) (i : Nat) :
    rescueLoop (denote call body) arms (denoteList call hs) (denote call els) he c (i + 1) st =
      rescueExO c.mode arms (denote call body c st) (fun j s => denote call (pickBody hs j) c s)
        (fun v s => if he then denote call els c s else (.ok v, s))
        (fun s => rescueLoop (denote call body) arms (denoteList call hs) (denote call els) he c i s) := by
  simp only [rescueLoop, pickM_denoteList]
theorem denote_caseWhen (sub : Expr) (arms : List (List CasePat)) (bodies : List Expr) :
    denote call (.caseWhen sub arms bodies) c st =
      bindO (denote call sub c st) (fun v st1 =>
        caseO (caseSelect c.mode v arms) (fun i s => denote call (pickBody bodies i) c s) st1) := by
  show bindO _ _ = bindO _ _
  congr 1; funext v st1
  show caseO _ (fun i s => pickM (denoteList call bodies) i c s) st1 = _
  simp only [pickM_denoteList]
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

/-- 評価器 → Lean のコード（一般の形）。評価器に渡すブロック `b` と、Lean のコードの文脈のブロック `bd` が一致するとき。 -/
theorem denote_of_eval_aux : ∀ F,
    (∀ e st b bd k j, F ≤ k → F ≤ j → BlkAgree b bd → Conv (eval mode ms F e st b) →
      denote (table ms k) e ⟨mode, j, bd⟩ st = eval mode ms F e st b) ∧
    (∀ as st b bd k j, F ≤ k → F ≤ j → BlkAgree b bd → Conv (evalArgs mode ms F as st b) →
      denoteArgs (table ms k) as ⟨mode, j, bd⟩ st = evalArgs mode ms F as st b) ∧
    (∀ cnd y st b bd k j i, F ≤ k → F ≤ j → F ≤ i → BlkAgree b bd → Conv (eval mode ms F (.whileLoop cnd y) st b) →
      whileLoop (denote (table ms k) cnd) (denote (table ms k) y) ⟨mode, j, bd⟩ i st =
        eval mode ms F (.whileLoop cnd y) st b) ∧
    (∀ body arms hs els he st b bd k j i, F ≤ k → F ≤ j → F ≤ i → BlkAgree b bd →
      Conv (eval mode ms F (.rescueEx body arms hs els he) st b) →
      rescueLoop (denote (table ms k) body) arms (denoteList (table ms k) hs) (denote (table ms k) els) he ⟨mode, j, bd⟩ i st =
        eval mode ms F (.rescueEx body arms hs els he) st b)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ _ _ h => absurd rfl h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h⟩
  | F + 1 => by
    obtain ⟨ih, iha, ihw, ihr⟩ := denote_of_eval_aux F
    have hw : ∀ cnd y st b bd k j i, F + 1 ≤ k → F + 1 ≤ j → F + 1 ≤ i → BlkAgree b bd →
        Conv (eval mode ms (F + 1) (.whileLoop cnd y) st b) →
        whileLoop (denote (table ms k) cnd) (denote (table ms k) y) ⟨mode, j, bd⟩ i st =
          eval mode ms (F + 1) (.whileLoop cnd y) st b := by
      intro cnd y st b bd k j i hk hj hi hb h
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [eval_while] at h ⊢
      rw [whileLoop_succ]
      refine bindO_congr (ih cnd st b bd k j (by omega) (by omega) hb) (fun vc s1 _ hc => ?_) h
      split
      · rename_i hv
        simp only [hv, ite_true] at hc
        exact handleO_congr (ih y s1 b bd k j (by omega) (by omega) hb)
          (fun _ s2 hc2 => ihw cnd y s2 b bd k j i (by omega) (by omega) (by omega) hb hc2) (fun _ _ _ => rfl) hc
      · rfl
    have hr : ∀ body arms hs els he st b bd k j i, F + 1 ≤ k → F + 1 ≤ j → F + 1 ≤ i → BlkAgree b bd →
        Conv (eval mode ms (F + 1) (.rescueEx body arms hs els he) st b) →
        rescueLoop (denote (table ms k) body) arms (denoteList (table ms k) hs) (denote (table ms k) els) he ⟨mode, j, bd⟩ i st =
          eval mode ms (F + 1) (.rescueEx body arms hs els he) st b := by
      intro body arms hs els he st b bd k j i hk hj hi hb h
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [eval_rescueEx] at h ⊢
      rw [rescueLoop_succ_denote]
      exact rescueExO_congr (ih body st b bd k j (by omega) (by omega) hb)
        (fun _ s hc => ih _ s b bd k j (by omega) (by omega) hb hc)
        (fun v s hc => by
          cases he
          · rfl
          · exact ih els s b bd k j (by omega) (by omega) hb hc)
        (fun s hc => ihr body arms hs els he s b bd k j i (by omega) (by omega) (by omega) hb hc) h
    refine ⟨fun e st b bd k j hk hj hb h => ?_, fun as st b bd k j hk hj hb h => ?_, ?_, ?_⟩
    · cases e with
      | int _ => cases mode <;> rfl
      | bool _ | nil | var _ | str _ | self | ivar _ | float _ _ | blockGiven | cvar _ | procLit _ _ _ _ | sym _ | const _
      | retry => rfl
      | cassign x e =>
        rw [eval_cassign] at h ⊢; rw [denote_cassign]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | callProc f args pe =>
        rw [eval_callProc] at h ⊢; rw [denote_callProc]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine bindO_congr (iha args st b bd (k + 1) j (by omega) (by omega) hb) (fun vs s1 _ hc => ?_) h
        refine bindO_congr (ih pe s1 b bd (k + 1) j (by omega) (by omega) hb) (fun pv s2 _ hc2 => ?_) hc
        refine homeO_congr (fun hc3 => ?_) hc2
        rw [table_succ]
        exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hc3
      | sendProc r f args pe =>
        rw [eval_sendProc] at h ⊢; rw [denote_sendProc]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact bindO_congr (ih r st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (iha args s1 b bd (k + 1) j (by omega) (by omega) hb)
            (fun _ s2 _ hc2 => bindO_congr (ih pe s2 b bd (k + 1) j (by omega) (by omega) hb)
              (fun _ _ _ hd => homeO_congr (fun hd' => procDispatchO_congr (fun g ws s hi => by
                rw [table_succ]
                exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hi) hd') hd) hc2) hc) h
      | andOp x y =>
        rw [eval_andOp] at h ⊢; rw [denote_andOp]
        exact bindO_congr (ih x st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => ite_congr' (fun _ hc' => ih y s1 b bd k j (by omega) (by omega) hb hc') (fun _ _ => rfl) hc) h
      | orOp x y =>
        rw [eval_orOp] at h ⊢; rw [denote_orOp]
        exact bindO_congr (ih x st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => ite_congr' (fun _ _ => rfl) (fun _ hc' => ih y s1 b bd k j (by omega) (by omega) hb hc') hc) h
      | notOp e =>
        rw [eval_notOp] at h ⊢; rw [denote_notOp]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | caseWhen sub arms bodies =>
        rw [eval_caseWhen] at h ⊢; rw [denote_caseWhen]
        exact bindO_congr (ih sub st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => caseO_congr (fun _ s hc' => ih _ s b bd k j (by omega) (by omega) hb hc') hc) h
      | isA e cls =>
        rw [eval_isA] at h ⊢; rw [denote_isA]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | raiseC cls e =>
        rw [eval_raiseC] at h ⊢; rw [denote_raiseC]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | raiseV e =>
        rw [eval_raiseV] at h ⊢; rw [denote_raiseV]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | rescue body arms hs =>
        rw [eval_rescue] at h ⊢; rw [denote_rescue]
        exact rescueO_congr (ih body st b bd k j (by omega) (by omega) hb)
          (fun _ s hc => ih _ s b bd k j (by omega) (by omega) hb hc) h
      | ensure body e =>
        rw [eval_ensure] at h ⊢; rw [denote_ensure]
        exact ensureO_congr (ih body st b bd k j (by omega) (by omega) hb)
          (fun s hc => ih e s b bd k j (by omega) (by omega) hb hc) h
      | next e =>
        rw [eval_next] at h ⊢; rw [denote_next]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | brk e =>
        rw [eval_brk] at h ⊢; rw [denote_brk]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | ret e =>
        rw [eval_ret] at h ⊢; rw [denote_ret]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | callBlock f args ps ls body =>
        rw [eval_callBlock] at h ⊢; rw [denote_callBlock]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hy : BlkAgree (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' b)))
            (some (yieldBlkO ps ls (fun s => denote (table ms (k + 1)) body ⟨mode, j, bd⟩ s))) :=
          fun ws s hc => yieldBlkO_congr (fun s' hs => ih body s' b bd (k + 1) j (by omega) (by omega) hb hs) hc
        exact bindO_congr (iha args st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ _ _ hd => callBlockO_congr (fun hi => by
            rw [table_succ]
            exact invokeO_congr (fun m s hm => ih m.body s _ _ k j (by omega) (by omega) hy hm) hi) hd) h
      | interp parts =>
        rw [eval_interp] at h ⊢; rw [denote_interp]
        exact bindO_congr (iha parts st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | send r f args =>
        rw [eval_send] at h ⊢; rw [denote_send]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact bindO_congr (ih r st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (iha args s1 b bd (k + 1) j (by omega) (by omega) hb)
            (fun _ _ _ hd => dispatchO_congr (fun g ws s hi => by
              rw [table_succ]
              exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hi) hd) hc) h
      | ivarSet x e =>
        rw [eval_ivarSet] at h ⊢; rw [denote_ivarSet]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | new cls args =>
        rw [eval_new] at h ⊢; rw [denote_new]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine bindO_congr (iha args st b bd (k + 1) j (by omega) (by omega) hb) (fun vs s1 _ hc => ?_) h
        rw [table_succ]
        exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hc
      | arr es =>
        rw [eval_arr] at h ⊢; rw [denote_arr]
        exact bindO_congr (iha es st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | hash es =>
        rw [eval_hash] at h ⊢; rw [denote_hash]
        exact bindO_congr (iha es st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | sendBlock r f args ps ls body =>
        rw [eval_sendBlock] at h ⊢; rw [denote_sendBlock]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hy : BlkAgree (some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' b)))
            (some (yieldBlkO ps ls (fun s => denote (table ms (k + 1)) body ⟨mode, j, bd⟩ s))) :=
          fun ws s hc => yieldBlkO_congr (fun s' hs => ih body s' b bd (k + 1) j (by omega) (by omega) hb hs) hc
        exact bindO_congr (ih r st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (iha args s1 b bd (k + 1) j (by omega) (by omega) hb)
            (fun _ _ _ hd => blockDispatchO_congr
              (fun g ws s hi => by
                rw [table_succ]
                exact invokeO_congr (fun m s hm => ih m.body s _ _ k j (by omega) (by omega) hy hm) hi)
              (fun ws s hbk => blockO_congr (fun s' hs => ih body s' b bd (k + 1) j (by omega) (by omega) hb hs) hbk)
              (Nat.le_of_succ_le hj) hd) hc) h
      | yield args =>
        rw [eval_yield] at h ⊢; rw [denote_yield]
        exact bindO_congr (iha args st b bd k j (by omega) (by omega) hb) (fun _ _ _ hk => yieldO_congr hb hk) h
      | assign x e =>
        rw [eval_assign] at h ⊢; rw [denote_assign]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | neg e =>
        rw [eval_neg] at h ⊢; rw [denote_neg]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | binop op x y =>
        rw [eval_binop] at h ⊢; rw [denote_binop]
        exact bindO_congr (ih x st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (ih y s1 b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) hc) h
      | opCall op x y =>
        rw [eval_opCall] at h ⊢; rw [denote_opCall]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact bindO_congr (ih x st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (ih y s1 b bd (k + 1) j (by omega) (by omega) hb)
            (fun _ _ _ hd => binopD_congr (fun g ws s hi => by
              rw [table_succ]
              exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hi) hd) hc) h
      | range x y ex =>
        rw [eval_range] at h ⊢; rw [denote_range]
        exact bindO_congr (ih x st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (ih y s1 b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) hc) h
      | ite cnd t e =>
        rw [eval_ite] at h ⊢; rw [denote_ite]
        exact bindO_congr (ih cnd st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => ih _ s1 b bd k j (by omega) (by omega) hb hc) h
      | seq x y =>
        rw [eval_seq] at h ⊢; rw [denote_seq]
        exact bindO_congr (ih x st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => ih y s1 b bd k j (by omega) (by omega) hb hc) h
      | call f args =>
        rw [eval_call] at h ⊢; rw [denote_call]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine bindO_congr (iha args st b bd (k + 1) j (by omega) (by omega) hb) (fun vs s1 _ hc => ?_) h
        rw [table_succ]
        exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hc
      | puts args =>
        rw [eval_puts] at h ⊢; rw [denote_puts]
        exact bindO_congr (iha args st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | pOut args =>
        rw [eval_pOut] at h ⊢; rw [denote_pOut]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact bindO_congr (iha args st b bd (k + 1) j (by omega) (by omega) hb)
          (fun _ _ _ hd => pD_congr (fun g ws s hi => by
            rw [table_succ]
            exact invokeO_congr (fun m s hm => ih m.body s b bd k j (by omega) (by omega) hb hm) hi) hd) h
      | masgn ts args =>
        rw [eval_masgn] at h ⊢; rw [denote_masgn]
        exact bindO_congr (iha args st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | constSet x e =>
        rw [eval_constSet] at h ⊢; rw [denote_constSet]
        exact bindO_congr (ih e st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | printOut args =>
        rw [eval_printOut] at h ⊢; rw [denote_printOut]
        exact bindO_congr (iha args st b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) h
      | whileLoop cnd y =>
        rw [denote_while]
        exact hw cnd y st b bd k j j hk hj hj hb h
      | rescueEx body arms hs els he =>
        rw [denote_rescueEx]
        exact hr body arms hs els he st b bd k j j hk hj hj hb h
      | doWhile y cnd =>
        rw [eval_doWhile] at h ⊢; rw [denote_doWhile]
        exact handleO_congr (ih y st b bd k j (by omega) (by omega) hb)
          (fun _ s1 hc => ihw cnd y s1 b bd k j j (by omega) (by omega) (by omega) hb hc) (fun _ _ _ => rfl) h
    · cases as with
      | nil => rfl
      | cons a as =>
        rw [evalArgs_cons] at h ⊢; rw [denoteArgs_cons]
        exact bindO_congr (ih a st b bd k j (by omega) (by omega) hb)
          (fun _ s1 _ hc => bindO_congr (iha as s1 b bd k j (by omega) (by omega) hb) (fun _ _ _ _ => rfl) hc) h
    · exact hw
    · exact hr

end EvalToDenote

/-- **評価器 → Lean のコード**: 評価器が fuel `F` で fuel 切れでない結果を出すなら、呼び出しの深さ `k` と
while の上限 `j` が `F` 以上の Lean のコードも同じ結果を出す。 -/
theorem denote_of_eval {mode : IntMode} {ms : Methods} {F k j : Nat} {e : Expr} {st : St}
    (hk : F ≤ k) (hj : F ≤ j) (h : Conv (eval mode ms F e st)) :
    denote (table ms k) e { mode, fuel := j } st = eval mode ms F e st :=
  (denote_of_eval_aux F).1 e st none none k j hk hj trivial h

/-! ## Lean のコード → 評価器 -/

/-- while の繰り返しについて: 条件と本体が評価器と一致するなら、繰り返し全体も一致する。 -/
theorem eval_of_whileLoop {mode : IntMode} {ms : Methods} {c : Ctx} {cnd y : Expr} {bd : Option Blk}
    {dc dy : RubyM Value}
    (hc : ∀ B, BlkEv B bd → ∀ st, Conv (dc c st) → Eventually (fun F => eval mode ms F cnd st (B F) = dc c st))
    (hy : ∀ B, BlkEv B bd → ∀ st, Conv (dy c st) → Eventually (fun F => eval mode ms F y st (B F) = dy c st)) :
    ∀ i (B : Nat → Option Blk), BlkEv B bd → ∀ st, Conv (whileLoop dc dy c i st) →
      Eventually (fun F => eval mode ms F (.whileLoop cnd y) st (B F) = whileLoop dc dy c i st)
  | 0, _, _, _, h => absurd rfl h
  | i + 1, B, hB, st, h => by
    rw [whileLoop_succ] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_while]
    refine bindO_eventually (hc _ hB.shift st) (fun vc s1 _ hk => ?_) h
    by_cases hv : vc.truthy = true
    · simp only [hv, ite_true] at hk ⊢
      exact handleO_eventually (KB := fun _ => _) (hy _ hB.shift s1)
        (fun _ s2 hw => eval_of_whileLoop hc hy i _ hB.shift s2 hw) (fun _ _ _ => Eventually.of fun _ => rfl) hk
    · simp only [hv] at hk ⊢
      exact Eventually.of fun _ => rfl

/-- `rescue` の else と retry の繰り返しについて: 本体・節の本体・else の節が評価器と一致するなら、繰り返し全体も一致する。 -/
theorem eval_of_rescueLoop {mode : IntMode} {ms : Methods} {c : Ctx} {body : Expr} {arms : List RescueArm} {hs : List Expr}
    {els : Expr} {he : Bool} {bd : Option Blk} {db de : RubyM Value} {dhs : List (RubyM Value)} (hm : c.mode = mode)
    (hb : ∀ B, BlkEv B bd → ∀ st, Conv (db c st) → Eventually (fun F => eval mode ms F body st (B F) = db c st))
    (hh : ∀ i B, BlkEv B bd → ∀ st, Conv (pickM dhs i c st) →
      Eventually (fun F => eval mode ms F (pickBody hs i) st (B F) = pickM dhs i c st))
    (hel : ∀ B, BlkEv B bd → ∀ st, Conv (de c st) → Eventually (fun F => eval mode ms F els st (B F) = de c st)) :
    ∀ i (B : Nat → Option Blk), BlkEv B bd → ∀ st, Conv (rescueLoop db arms dhs de he c i st) →
      Eventually (fun F => eval mode ms F (.rescueEx body arms hs els he) st (B F) = rescueLoop db arms dhs de he c i st)
  | 0, _, _, _, h => absurd rfl h
  | i + 1, B, hB, st, h => by
    simp only [rescueLoop, hm] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_rescueEx]
    exact rescueExO_eventually (KE := fun F v s => if he then eval mode ms F els s (B (F + 1)) else (.ok v, s))
      (hb _ hB.shift st) (fun i' s hc => hh i' _ hB.shift s hc)
      (fun v s hc => by
        cases he
        · exact Eventually.of fun _ => rfl
        · exact hel _ hB.shift s hc)
      (fun s hc => eval_of_rescueLoop hm hb hh hel i _ hB.shift s hc) h

section DenoteToEval
variable {mode : IntMode} {ms : Methods} {j : Nat} {call : Callee}

mutual
/-- 呼び出し先 `call` が評価器のメソッド呼び出しと（十分大きな fuel で）一致するなら、
`call` を使って翻訳した Lean のコードも評価器と一致する。渡すブロックについても、評価器の側の `B F` と
Lean のコードの側の `bd` が十分大きな fuel で一致するとき。 -/
theorem eval_of_denote_open
    (hcall : ∀ (bd : Option Blk) (P : Nat → Option Blk), BlkEv P bd → ∀ f vs st, Conv (call f vs ⟨mode, j, bd⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s (P F)) f vs st = call f vs ⟨mode, j, bd⟩ st)) :
    ∀ (e : Expr) (bd : Option Blk) (B : Nat → Option Blk), BlkEv B bd → ∀ (st : St),
      Conv (denote call e ⟨mode, j, bd⟩ st) →
      Eventually (fun F => eval mode ms F e st (B F) = denote call e ⟨mode, j, bd⟩ st)
  | .int _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => by cases mode <;> rfl)
  | .bool _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .nil, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .var _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .str _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .float _ _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .self, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .ivar _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .blockGiven, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .cvar _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .procLit _ _ _ _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .sym _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .const _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .cassign x e, bd, B, hB, st, h => by
    rw [denote_cassign] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_cassign]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .callProc f args pe, bd, B, hB, st, h => by
    rw [denote_callProc] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_callProc]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_open hcall pe bd _ hB.shift s1)
        (fun _ s2 _ hc2 => homeO_eventually (fun hc3 => hcall bd _ hB.shift _ _ s2 hc3) hc2) hc) h
  | .sendProc r f args pe, bd, B, hB, st, h => by
    rw [denote_sendProc] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_sendProc]
    exact bindO_eventually (eval_of_denote_open hcall r bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift s1)
        (fun _ s2 _ hc2 => bindO_eventually (eval_of_denote_open hcall pe bd _ hB.shift s2)
          (fun _ _ _ hd => homeO_eventually (fun hd' => procDispatchO_eventually (fun g ws s hi => hcall bd _ hB.shift g ws s hi) hd') hd) hc2) hc) h
  | .andOp a b, bd, B, hB, st, h => by
    rw [denote_andOp] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_andOp]
    exact bindO_eventually (eval_of_denote_open hcall a bd _ hB.shift st)
      (fun _ s1 _ hc => ite_eventually' (fun _ hc' => eval_of_denote_open hcall b bd _ hB.shift s1 hc')
        (fun _ _ => Eventually.of fun _ => rfl) hc) h
  | .orOp a b, bd, B, hB, st, h => by
    rw [denote_orOp] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_orOp]
    exact bindO_eventually (eval_of_denote_open hcall a bd _ hB.shift st)
      (fun _ s1 _ hc => ite_eventually' (fun _ _ => Eventually.of fun _ => rfl)
        (fun _ hc' => eval_of_denote_open hcall b bd _ hB.shift s1 hc') hc) h
  | .notOp e, bd, B, hB, st, h => by
    rw [denote_notOp] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_notOp]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .caseWhen sub arms bodies, bd, B, hB, st, h => by
    rw [denote_caseWhen] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_caseWhen]
    exact bindO_eventually (eval_of_denote_open hcall sub bd _ hB.shift st)
      (fun _ s1 _ hc => caseO_eventually (fun i s hc' => eval_of_denote_openList hcall bodies i bd _ hB.shift s hc') hc) h
  | .isA e cls, bd, B, hB, st, h => by
    rw [denote_isA] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_isA]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .raiseC cls e, bd, B, hB, st, h => by
    rw [denote_raiseC] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_raiseC]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .raiseV e, bd, B, hB, st, h => by
    rw [denote_raiseV] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_raiseV]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .rescue body arms hs, bd, B, hB, st, h => by
    rw [denote_rescue] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_rescue]
    exact rescueO_eventually (eval_of_denote_open hcall body bd _ hB.shift st)
      (fun i s hc => eval_of_denote_openList hcall hs i bd _ hB.shift s hc) h
  | .rescueEx body arms hs els he, bd, B, hB, st, h => by
    rw [denote_rescueEx] at h ⊢
    exact eval_of_rescueLoop rfl (eval_of_denote_open hcall body bd)
      (fun i B' hB' s hc => by
        rw [pickM_denoteList] at hc ⊢
        exact eval_of_denote_openList hcall hs i bd B' hB' s hc)
      (eval_of_denote_open hcall els bd) j B hB st h
  | .retry, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | .ensure body e, bd, B, hB, st, h => by
    rw [denote_ensure] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ensure]
    exact ensureO_eventually (eval_of_denote_open hcall body bd _ hB.shift st)
      (fun s hc => eval_of_denote_open hcall e bd _ hB.shift s hc) h
  | .next e, bd, B, hB, st, h => by
    rw [denote_next] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_next]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .brk e, bd, B, hB, st, h => by
    rw [denote_brk] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_brk]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .ret e, bd, B, hB, st, h => by
    rw [denote_ret] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ret]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .callBlock f args ps ls body, bd, B, hB, st, h => by
    rw [denote_callBlock] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_callBlock]
    have hbody := eval_of_denote_open hcall body bd _ hB.shift
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun _ _ _ hd => callBlockO_eventually (fun hi =>
        hcall _ (fun F => some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' (B (F + 1)))))
          (BlkEv.some_of fun ws s hc => yieldBlkO_eventually hbody hc) _ _ _ hi) hd) h
  | .ivarSet x e, bd, B, hB, st, h => by
    rw [denote_ivarSet] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ivarSet]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .new cls args, bd, B, hB, st, h => by
    rw [denote_new] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_new]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun vs s1 _ hc => hcall bd _ hB.shift _ _ s1 hc) h
  | .arr es, bd, B, hB, st, h => by
    rw [denote_arr] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_arr]
    exact bindO_eventually (eval_of_denote_openArgs hcall es bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .hash es, bd, B, hB, st, h => by
    rw [denote_hash] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_hash]
    exact bindO_eventually (eval_of_denote_openArgs hcall es bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .sendBlock r f args ps ls body, bd, B, hB, st, h => by
    rw [denote_sendBlock] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_sendBlock]
    have hbody := eval_of_denote_open hcall body bd _ hB.shift
    exact bindO_eventually (eval_of_denote_open hcall r bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift s1)
        (fun _ _ _ hd => blockDispatchO_eventually
          (fun g ws s hi => hcall _ (fun F => some (yieldBlkO ps ls (fun s'' => eval mode ms F body s'' (B (F + 1)))))
            (BlkEv.some_of fun ws s hc => yieldBlkO_eventually hbody hc) g ws s hi)
          (fun ws s hb => blockO_eventually hbody hb) hd) hc) h
  | .yield args, bd, B, hB, st, h => by
    rw [denote_yield] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_yield]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun _ _ _ hc => yieldO_eventually hB.shift hc) h
  | .interp parts, bd, B, hB, st, h => by
    rw [denote_interp] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_interp]
    exact bindO_eventually (eval_of_denote_openArgs hcall parts bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .send r f args, bd, B, hB, st, h => by
    rw [denote_send] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_send]
    exact bindO_eventually (eval_of_denote_open hcall r bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift s1)
        (fun _ _ _ hd => dispatchO_eventually (fun g ws s hi => hcall bd _ hB.shift g ws s hi) hd) hc) h
  | .assign x e, bd, B, hB, st, h => by
    rw [denote_assign] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_assign]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .neg e, bd, B, hB, st, h => by
    rw [denote_neg] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_neg]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .binop op x y, bd, B, hB, st, h => by
    rw [denote_binop] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_binop]
    exact bindO_eventually (eval_of_denote_open hcall x bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_open hcall y bd _ hB.shift s1)
        (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h
  | .opCall op x y, bd, B, hB, st, h => by
    rw [denote_opCall] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_opCall]
    exact bindO_eventually (eval_of_denote_open hcall x bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_open hcall y bd _ hB.shift s1)
        (fun _ _ _ hd => binopD_eventually (fun g ws s hi => hcall bd _ hB.shift g ws s hi) hd) hc) h
  | .range x y ex, bd, B, hB, st, h => by
    rw [denote_range] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_range]
    exact bindO_eventually (eval_of_denote_open hcall x bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_open hcall y bd _ hB.shift s1)
        (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h
  | .ite cnd t e, bd, B, hB, st, h => by
    rw [denote_ite] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_ite]
    refine bindO_eventually (eval_of_denote_open hcall cnd bd _ hB.shift st) (fun vc s1 _ hc => ?_) h
    by_cases hv : vc.truthy = true
    · simp only [hv, ite_true] at hc ⊢; exact eval_of_denote_open hcall t bd _ hB.shift s1 hc
    · simp only [hv] at hc ⊢; exact eval_of_denote_open hcall e bd _ hB.shift s1 hc
  | .seq x y, bd, B, hB, st, h => by
    rw [denote_seq] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_seq]
    exact bindO_eventually (eval_of_denote_open hcall x bd _ hB.shift st)
      (fun _ s1 _ hc => eval_of_denote_open hcall y bd _ hB.shift s1 hc) h
  | .call f args, bd, B, hB, st, h => by
    rw [denote_call] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_call]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun vs s1 _ hc => hcall bd _ hB.shift f vs s1 hc) h
  | .puts args, bd, B, hB, st, h => by
    rw [denote_puts] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_puts]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .pOut args, bd, B, hB, st, h => by
    rw [denote_pOut] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_pOut]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st)
      (fun _ _ _ hd => pD_eventually (fun g ws s hi => hcall bd _ hB.shift g ws s hi) hd) h
  | .masgn ts args, bd, B, hB, st, h => by
    rw [denote_masgn] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_masgn]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .constSet x e, bd, B, hB, st, h => by
    rw [denote_constSet] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_constSet]
    exact bindO_eventually (eval_of_denote_open hcall e bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .printOut args, bd, B, hB, st, h => by
    rw [denote_printOut] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_printOut]
    exact bindO_eventually (eval_of_denote_openArgs hcall args bd _ hB.shift st) (fun _ _ _ _ => Eventually.of fun _ => rfl) h
  | .whileLoop cnd y, bd, B, hB, st, h => by
    rw [denote_while] at h ⊢
    exact eval_of_whileLoop (eval_of_denote_open hcall cnd bd) (eval_of_denote_open hcall y bd) j B hB st h
  | .doWhile y cnd, bd, B, hB, st, h => by
    rw [denote_doWhile] at h ⊢
    refine Eventually.shift ?_
    simp only [eval_doWhile]
    exact handleO_eventually (KB := fun _ => _) (eval_of_denote_open hcall y bd _ hB.shift st)
      (fun _ s1 hw => eval_of_whileLoop (eval_of_denote_open hcall cnd bd) (eval_of_denote_open hcall y bd) j _ hB.shift s1 hw)
      (fun _ _ _ => Eventually.of fun _ => rfl) h

theorem eval_of_denote_openArgs
    (hcall : ∀ (bd : Option Blk) (P : Nat → Option Blk), BlkEv P bd → ∀ f vs st, Conv (call f vs ⟨mode, j, bd⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s (P F)) f vs st = call f vs ⟨mode, j, bd⟩ st)) :
    ∀ (as : List Expr) (bd : Option Blk) (B : Nat → Option Blk), BlkEv B bd → ∀ (st : St),
      Conv (denoteArgs call as ⟨mode, j, bd⟩ st) →
      Eventually (fun F => evalArgs mode ms F as st (B F) = denoteArgs call as ⟨mode, j, bd⟩ st)
  | [], _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | a :: as, bd, B, hB, st, h => by
    rw [denoteArgs_cons] at h ⊢
    refine Eventually.shift ?_
    simp only [evalArgs_cons]
    exact bindO_eventually (eval_of_denote_open hcall a bd _ hB.shift st)
      (fun _ s1 _ hc => bindO_eventually (eval_of_denote_openArgs hcall as bd _ hB.shift s1)
        (fun _ _ _ _ => Eventually.of fun _ => rfl) hc) h

/-- `case/when` の本体の並びの i 番目について。 -/
theorem eval_of_denote_openList
    (hcall : ∀ (bd : Option Blk) (P : Nat → Option Blk), BlkEv P bd → ∀ f vs st, Conv (call f vs ⟨mode, j, bd⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s (P F)) f vs st = call f vs ⟨mode, j, bd⟩ st)) :
    ∀ (bs : List Expr) (i : Nat) (bd : Option Blk) (B : Nat → Option Blk), BlkEv B bd → ∀ (st : St),
      Conv (denote call (pickBody bs i) ⟨mode, j, bd⟩ st) →
      Eventually (fun F => eval mode ms F (pickBody bs i) st (B F) = denote call (pickBody bs i) ⟨mode, j, bd⟩ st)
  | [], _, _, _, _, _, _ => Eventually.shift (Eventually.of fun _ => rfl)
  | b :: _, 0, bd, B, hB, st, h => eval_of_denote_open hcall b bd B hB st h
  | _ :: bs, i + 1, bd, B, hB, st, h => eval_of_denote_openList hcall bs i bd B hB st h
end

end DenoteToEval

/-- メソッド表から作った呼び出し先 `table ms k` は、評価器のメソッド呼び出しと一致する（深さ `k` の帰納法）。
渡すブロック `bd` は、評価器の側の `P F` と十分大きな fuel で一致するもの。 -/
theorem table_eventually {mode : IntMode} {ms : Methods} {j : Nat} :
    ∀ k (bd : Option Blk) (P : Nat → Option Blk), BlkEv P bd → ∀ f vs st, Conv (table ms k f vs ⟨mode, j, bd⟩ st) →
      Eventually (fun F => invokeO mode ms (fun m s => eval mode ms F m.body s (P F)) f vs st =
        table ms k f vs ⟨mode, j, bd⟩ st)
  | 0, _, _, _, _, _, _, h => absurd rfl h
  | k + 1, bd, P, hP, f, vs, st, h => by
    rw [table_succ] at h ⊢
    exact invokeO_eventually (fun m s hm => eval_of_denote_open (table_eventually k) m.body bd P hP s hm) h

/-- **Lean のコード → 評価器**: Lean のコードが fuel 切れでない結果を出すなら、十分大きな fuel の評価器も同じ結果を出す。 -/
theorem eval_of_denote {mode : IntMode} {ms : Methods} {k j : Nat} {e : Expr} {st : St}
    (h : Conv (denote (table ms k) e { mode, fuel := j } st)) :
    Eventually (fun F => eval mode ms F e st = denote (table ms k) e { mode, fuel := j } st) :=
  eval_of_denote_open (table_eventually k) e none (fun _ => none) BlkEv.none' st h

/-- **一般の定理（式）**: fuel 切れでない結果 `r` について、「十分大きな fuel の評価器の結果が `r`」と
「十分大きな深さ・上限の Lean のコードの結果が `r`」は同値。 -/
theorem denote_correct (mode : IntMode) (ms : Methods) (e : Expr) (st : St) (r : Outcome Value)
    (hr : Conv r) :
    (∃ N, ∀ fuel, N ≤ fuel → eval mode ms fuel e st = r) ↔
      (∃ N, ∀ k, N ≤ k → denote (table ms k) e { mode, fuel := k } st = r) := by
  constructor
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    refine ⟨N, fun k hk => ?_⟩
    rw [← h]
    exact denote_of_eval hk hk (by rw [h]; exact hr)
  · rintro ⟨N, hN⟩
    have h := hN N (Nat.le_refl _)
    obtain ⟨M, hM⟩ := eval_of_denote (h ▸ hr : Conv (denote (table ms N) e { mode, fuel := N } st))
    exact ⟨M, fun fuel hf => by rw [hM fuel hf, h]⟩

/-! ## プログラム全体 -/

section Top
variable {mode : IntMode}

theorem denoteTop_expr (k : Nat) (ms : Methods) (e : Expr) (rest : Program) (c : Ctx) (st : St) :
    denoteTop k ms (.expr e :: rest) c st =
      bindO (denote (table ms k) e c st) (fun _ st1 => denoteTop k ms rest c st1) := rfl

/-- 名前がトップレベルに定義できる（`topDefOk`）`def` は、メソッド表の先頭に入る。 -/
theorem denoteTop_defn (k : Nat) (ms : Methods) (m : MethodDef) (rest : Program) (h : topDefOk m = true) :
    denoteTop k ms (.defn m :: rest) = denoteTop k (m :: ms) rest := by
  funext c st; simp only [denoteTop, h, ite_true]

theorem denoteTop_nil (k : Nat) (ms : Methods) (c : Ctx) (st : St) :
    denoteTop k ms [] c st = (.ok (), st) := rfl

theorem denoteTop_of_runTop {F k : Nat} (hk : F ≤ k) :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (runTop mode F ms p st) →
      denoteTop k ms p { mode, fuel := k } st = runTop mode F ms p st
  | [], _, _, _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact denoteTop_of_runTop hk rest (m :: ms) st h
    · rfl
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact denoteTop_of_runTop hk rest _ _ h
    · rfl
  | .expr e :: rest, ms, st, h => by
    rw [runTop_expr] at h ⊢; rw [denoteTop_expr]
    exact bindO_congr (fun hc => denote_of_eval hk hk hc)
      (fun _ s1 _ hc => denoteTop_of_runTop hk rest ms s1 hc) h

theorem runTop_of_denoteTop {k : Nat} :
    ∀ (p : Program) (ms : Methods) (st : St), Conv (denoteTop k ms p { mode, fuel := k } st) →
      Eventually (fun F => runTop mode F ms p st = denoteTop k ms p { mode, fuel := k } st)
  | [], _, _, _ => Eventually.of fun _ => rfl
  | .defn m :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_of_denoteTop rest (m :: ms) st h
    · exact Eventually.of fun _ => rfl
  | .classDef cd :: rest, ms, st, h => by
    simp only [runTop, denoteTop] at h ⊢
    split
    · rename_i hok
      simp only [hok, ite_true] at h
      exact runTop_of_denoteTop rest _ _ h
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
    runDenote mode k p = (toRunResult (denoteTop k [] p { mode, fuel := k } { env := [], out := [] })).adjust mode p := by
  unfold runDenote
  rcases denoteTop k [] p { mode, fuel := k } { env := [], out := [] } with ⟨_ | ⟨⟩, _⟩ <;> rfl

theorem conv_of_adjust {p : Program} {x : Outcome Unit}
    (h : ((toRunResult x).adjust mode p).error ≠ some .outOfFuel) : Conv x := by
  rcases x with ⟨e | ⟨⟩, st⟩
  · intro he
    cases he
    by_cases hw : p.hasWhile <;> simp [toRunResult, RunResult.adjust, RunResult.fuelOut, spinelPromotion, topError, hw] at h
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
