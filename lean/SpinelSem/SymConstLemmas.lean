import SpinelSem.LogicLemmas

/-!
# Symbol・定数・多重代入を使う仕様の証明の補題

docs/decisions/2026-12-02-symbol-const-masgn.md。`rubym` の simp の集合にも入れる。
-/

namespace SpinelSem

variable {c : Ctx} {st : St} {m : IntMode}

/-! ## Symbol -/

theorem symLit_run (s : String) : symLit s c st = (.ok (.sym s), st) := rfl

/-- Symbol どうしの `==` は名前の等しさ。 -/
theorem evalBinOp_eq_sym (a b : String) : evalBinOp m .eq (.sym a) (.sym b) = .ok (.bool (decide (a = b))) := by
  simp [evalBinOp]

/-- Symbol どうしの `!=`。 -/
theorem evalBinOp_ne_sym (a b : String) : evalBinOp m .ne (.sym a) (.sym b) = .ok (.bool (decide (a ≠ b))) := by
  simp [evalBinOp]

/-- Symbol の値を Symbol のリテラルと照合する。 -/
theorem patsMatch_sym_sym (p s : String) (ps : List CasePat) :
    patsMatch m (.sym s) (.sym p :: ps) = if p = s then .ok true else patsMatch m (.sym s) ps := by
  simp only [patsMatch, CasePat.eval, caseEq, evalBinOp_eq_sym, truthy_bool]
  by_cases hx : p = s <;> simp [hx]

/-! ## 定数 -/

theorem constM_run {x : String} {v : Value} (h : constGet st.heap x = some v) : constM x c st = (.ok v, st) := by
  simp [constM, constO, h]

theorem constSetM_run {x : String} (v : Value) (h : constGet st.heap x = none) :
    constSetM x v c st = (.ok v, { st with heap := st.heap ++ [.const x v] }) := by
  simp [constSetM, constSetO, h]

/-- 置いた定数は、その後にヒープの末尾へ何を足しても読める。 -/
theorem constGet_append_of_some {h : Heap} {x : String} {v : Value} (hv : constGet h x = some v) (h' : Heap) :
    constGet (h ++ h') x = some v := by
  induction h with
  | nil => simp [constGet] at hv
  | cons o h ih =>
    cases o with
    | const y w =>
      simp only [constGet, List.cons_append] at hv ⊢
      split at hv
      · rename_i hy; simp_all
      · rename_i hy; simp only [hy, ite_false]; exact ih hv
    | _ => simpa [constGet] using ih hv

/-- 定数を置いた直後のヒープからは、その定数が読める（同じ名前の定数がまだないとき）。 -/
theorem constGet_append_const {h : Heap} {x : String} (v : Value) (hn : constGet h x = none) :
    constGet (h ++ [.const x v]) x = some v := by
  induction h with
  | nil => simp [constGet]
  | cons o h ih =>
    cases o with
    | const y w =>
      simp only [constGet, List.cons_append] at hn ⊢
      split at hn
      · simp at hn
      · rename_i hy; simp only [hy, ite_false]; exact ih hn
    | _ => simpa [constGet] using ih hn

/-! ## 多重代入 -/

/-- 左辺がどれもふつうのローカル変数のとき、左から順に代入する。値は nil。 -/
def setVars (env : Env) : List String → List Value → Env
  | [], _ => env
  | x :: xs, ws => setVars (env.set x (ws.headD .nil)) xs ws.tail

theorem masgnLoop_vars (xs : List String) (ws : List Value) (st : St) :
    masgnLoop (xs.map MTarget.var) ws st = (.ok .nil, { st with env := setVars st.env xs ws }) := by
  induction xs generalizing ws st with
  | nil => rfl
  | cons x xs ih => simp [masgnLoop, mtargetO, setVars, bindO, ih]

/-- 右辺が2つ以上（`a, b = e1, e2`）なら、右辺の値をそのまま左辺に配る。 -/
theorem masgnM_vars (xs : List String) {vs : List Value} (hv : 2 ≤ vs.length) :
    masgnM (xs.map MTarget.var) vs c st = (.ok .nil, { st with env := setVars st.env xs vs }) := by
  simp only [masgnM, masgnO]
  rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
  · simp at hv
  · simp at hv
  · have h2 : masgnVals st.heap (v :: w :: vs) = v :: w :: vs := by cases v <;> rfl
    rw [h2]; exact masgnLoop_vars xs (v :: w :: vs) st

/-- `a, b = e1, e2`。 -/
theorem masgnM_var2 (a b : String) (v w : Value) :
    masgnM [.var a, .var b] [v, w] c st = (.ok .nil, { st with env := (st.env.set a v).set b w }) :=
  masgnM_vars [a, b] (vs := [v, w]) (by simp)

/-- 右辺が配列1つ（`a, b = xs`）なら、配列の要素を左辺に配る。 -/
theorem masgnM_vars_arr (xs : List String) {cls : String} {a : Nat} {ys : List Value} (ha : arrGet st.heap a = some ys) :
    masgnM (xs.map MTarget.var) [.ref cls a] c st = (.ok .nil, { st with env := setVars st.env xs ys }) := by
  simp only [masgnM, masgnO, masgnVals, arrGetF, ha]
  exact masgnLoop_vars xs ys st

attribute [rubym] symLit_run evalBinOp_eq_sym evalBinOp_ne_sym patsMatch_sym_sym masgnM_var2

end SpinelSem
