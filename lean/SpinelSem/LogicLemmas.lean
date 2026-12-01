import SpinelSem.StringLemmas

namespace SpinelSem

/-!
# `&&`・`||`・`!`・`case/when` を使う仕様の証明のための補題（BalasRuby 段階10）

docs/decisions/2026-12-01-logic-case.md。

- `andM`・`orM`・`notM`・`caseM` を状態に当てた形（`simp` の集合 `rubym` に入れる）
- `case/when` のパターンの照合: Integer の値と Integer のリテラル、String の値と String のリテラルは
  `pat === v` が等しさそのものなので、`patsMatch` は `if n = x then ... else ...` の並びになる
- 選ばれた when の番号（`caseSelect`）と本体の選び出し（`caseO`・`pickM`）を `if` の形にほどく
-/

section Run
variable {c : Ctx} {st : St} {m : IntMode}

theorem andM_run (a b : RubyM Value) :
    andM a b c st = bindO (a c st) (fun v s => if v.truthy then b c s else (.ok v, s)) := by
  show bindO _ _ = bindO _ _
  congr 1; funext v s
  by_cases h : v.truthy = true <;> simp [h]

theorem orM_run (a b : RubyM Value) :
    orM a b c st = bindO (a c st) (fun v s => if v.truthy then (.ok v, s) else b c s) := by
  show bindO _ _ = bindO _ _
  congr 1; funext v s
  by_cases h : v.truthy = true <;> simp [h]

theorem notM_run (v : Value) : notM v c st = (.ok (.bool !v.truthy), st) := rfl

theorem caseM_run (v : Value) (arms : List (List CasePat)) (bodies : List (RubyM Value)) :
    caseM v arms bodies c st = caseO (caseSelect c.mode v arms) (fun i s => pickM bodies i c s) st := rfl

theorem caseO_ok (i : Nat) (k : Nat → St → Outcome Value) : caseO (.ok i) k st = k i st := rfl

theorem caseO_error (e : Error) (k : Nat → St → Outcome Value) : caseO (.error e) k st = (.error e, st) := rfl

theorem caseO_ite {p : Prop} [Decidable p] (r1 r2 : Except Error Nat) (k : Nat → St → Outcome Value) :
    caseO (if p then r1 else r2) k st = if p then caseO r1 k st else caseO r2 k st := by
  split <;> rfl

theorem except_map_ok {α β : Type} (f : α → β) (a : α) : Except.map f (.ok a : Except Error α) = .ok (f a) := rfl

theorem except_map_ite {α β : Type} {p : Prop} [Decidable p] (f : α → β) (a b : Except Error α) :
    Except.map f (if p then a else b) = if p then Except.map f a else Except.map f b := by
  split <;> rfl

theorem except_bind_ite {α β : Type} {p : Prop} [Decidable p] (f : α → Except Error β) (a b : Except Error α) :
    Except.bind (if p then a else b) f = if p then Except.bind a f else Except.bind b f := by
  split <;> rfl

theorem except_bind_ok {α β : Type} (f : α → Except Error β) (a : α) : Except.bind (.ok a : Except Error α) f = f a := rfl

theorem pickM_nil (i : Nat) : pickM [] i = pure .nil := by cases i <;> rfl
theorem pickM_zero (b : RubyM Value) (bs : List (RubyM Value)) : pickM (b :: bs) 0 = b := rfl
theorem pickM_succ (b : RubyM Value) (bs : List (RubyM Value)) (i : Nat) : pickM (b :: bs) (i + 1) = pickM bs i := rfl

/-- 選ばれた when の番号を、先頭の when の照合の結果で書く。 -/
theorem caseSelect_nil (v : Value) : caseSelect m v [] = .ok 0 := rfl

theorem caseSelect_cons (v : Value) (a : List CasePat) (as : List (List CasePat)) :
    caseSelect m v (a :: as) =
      Except.bind (patsMatch m v a) (fun b => if b = true then .ok 0 else Except.map (· + 1) (caseSelect m v as)) := by
  simp only [caseSelect]
  rcases patsMatch m v a with e | b
  · rfl
  · cases b <;> rfl

theorem patsMatch_nil (v : Value) : patsMatch m v [] = .ok false := rfl

/-- Integer の値を Integer のリテラルと照合する（リテラルはモードの範囲に収まる）。 -/
theorem patsMatch_int_int {n : Int} (h : Fits m n) (x : Int) (ps : List CasePat) :
    patsMatch m (.int x) (.int n :: ps) = if n = x then .ok true else patsMatch m (.int x) ps := by
  simp only [patsMatch, CasePat.eval, evalLit_of_fits h, caseEq, evalBinOp_eq, truthy_bool]
  by_cases hx : n = x <;> simp [hx]

/-- String の値を String のリテラルと照合する（リテラルは ASCII）。 -/
theorem patsMatch_str_str {s : String} (h : isAscii s = true) (t : String) (ps : List CasePat) :
    patsMatch m (.str t) (.str s :: ps) = if s = t then .ok true else patsMatch m (.str t) ps := by
  simp only [patsMatch, CasePat.eval, evalStr_of_ascii h, caseEq, evalBinOp_eq_str, truthy_bool]
  by_cases hx : s = t <;> simp [hx]

/-- `&&`・`||` の後ろの続きを、if の両方の枝に入れる。 -/
theorem bindO_ite {α β : Type} {p : Prop} [Decidable p] (a b : Outcome α) (k : α → St → Outcome β) :
    bindO (if p then a else b) k = if p then bindO a k else bindO b k := by
  split <;> rfl

@[simp] theorem truthy_not (v : Value) : (Value.bool !v.truthy).truthy = !v.truthy := truthy_bool _

end Run

attribute [rubym] andM_run orM_run notM_run caseM_run caseO_ok caseO_error caseO_ite except_map_ok except_map_ite
  except_bind_ite except_bind_ok pickM_nil pickM_zero pickM_succ caseSelect_nil caseSelect_cons patsMatch_nil
  patsMatch_int_int patsMatch_str_str truthy_not bindO_ite

end SpinelSem
