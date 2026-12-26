import SpinelSem.EvalEqns

/-!
# Kernel の変換関数と nil の to_a・to_h

docs/decisions/2026-12-14-kernel-conversions.md。`harness/ast.rb` は `Integer(x)` などを `nil.%conv("Integer", x)` に読む。

- `strictDigits_cons_digit`・`strictDigits_digits`: 数字は上の桁から読む（`baseVal`）
- `strictDigits_underscore`: 数字の前に `_` を1つ挟んでも読んだ値は変わらない
- `strictDigits_spaces`・`strictDigits_digits_spaces`: 数字の並びの後ろの空白は読み飛ばす
- `strictInum_digits`: 0 で始まらない数字の並びは、正の基数でも基数 0（10進）でもその値。前後の空白と `-` の符号を許す
- `dispatchO_integer_int`・`dispatchO_integer_float`・`dispatchO_integer_str`・`dispatchO_float_int`: `Integer(n)` は n、
  `Integer(x)` は `x.to_i`、`Integer(s)` は `strictInum` で読んだ数、`Float(n)` は `n.to_f`
- `dispatchO_nil_to_a`・`dispatchO_nil_to_h`・`dispatchO_array_nil`: `nil.to_a`・`nil.to_h`・`Array(nil)` は新しい空の配列・Hash、
  `dispatchO_array_ary`: `Array(a)` は a 自身、`dispatchO_array_range`: `Array(a..b)` は Range の `to_a`
-/

namespace SpinelSem

/-- 基数 b の数字の値の並びを上の桁から読んだ値（`acc` はそれまでの値）。 -/
def baseVal (b : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => baseVal b (acc * b + d) ds

/-- `_`・空白・符号は、どの基数（36 以下）でも数字ではない。 -/
theorem digitIn_underscore {b : Nat} (hb : b ≤ 36) : digitIn b '_' = none := by
  simp [digitIn]; decide +revert

theorem digitIn_of_space {b : Nat} (hb : b ≤ 36) {c : Char} (hc : isRubySpace c = true) : digitIn b c = none := by
  simp only [isRubySpace, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> simp [digitIn] <;> omega

theorem strictDigits_cons_digit (sp : Char → Bool) (b acc : Nat) {c : Char} {v : Nat} (hc : digitIn b c = some v)
    (r : List Char) : strictDigits sp b acc (c :: r) = strictDigits sp b (acc * b + v) r := by
  cases r <;> simp [strictDigits, hc]

theorem strictDigits_digits (sp : Char → Bool) (b : Nat) (post : List Char) :
    ∀ (acc : Nat) (cs : List Char) (vs : List Nat), cs.map (digitIn b) = vs.map some →
      strictDigits sp b acc (cs ++ post) = strictDigits sp b (baseVal b acc vs) post
  | acc, [], [], _ => rfl
  | acc, c :: cs, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.cons_append, strictDigits_cons_digit sp b acc h.1]
    exact strictDigits_digits sp b post _ cs vs h.2
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem strictDigits_underscore (sp : Char → Bool) {b : Nat} (hb : b ≤ 36) (acc : Nat) {d : Char} {v : Nat}
    (hd : digitIn b d = some v) (r : List Char) :
    strictDigits sp b acc ('_' :: d :: r) = strictDigits sp b acc (d :: r) := by
  rw [strictDigits_cons_digit sp b acc hd]
  simp [strictDigits, digitIn_underscore hb, hd]

theorem strictDigits_spaces {b : Nat} (hb : b ≤ 36) (acc : Nat) :
    ∀ (ws : List Char), ws ≠ [] → (∀ c ∈ ws, isRubySpace c = true) → strictDigits isRubySpace b acc ws = some acc
  | c :: r, _, h => by
    have hc : isRubySpace c = true := h c (by simp)
    have hu : c ≠ '_' := by rintro rfl; simp [isRubySpace] at hc
    cases r with
    | nil => simp [strictDigits, digitIn_of_space hb hc, hu, hc]
    | cons d r =>
      have hr : (d :: r).all isRubySpace = true := by
        simp only [List.all_eq_true]; exact fun x hx => h x (by simp [hx])
      simp only [strictDigits, digitIn_of_space hb hc, hu, hc, ite_false, Bool.true_and]
      simp [hr]

/-- 数字の並びの後ろに空白だけを置いたもの: 読んだ値は数字の並びの値。 -/
theorem strictDigits_digits_spaces {b : Nat} (hb : b ≤ 36) (acc : Nat) (cs post : List Char) (vs : List Nat)
    (hcs : cs.map (digitIn b) = vs.map some) (hpost : ∀ c ∈ post, isRubySpace c = true) :
    strictDigits isRubySpace b acc (cs ++ post) = some (baseVal b acc vs) := by
  rw [strictDigits_digits isRubySpace b post acc cs vs hcs]
  cases post with
  | nil => rfl
  | cons c r => exact strictDigits_spaces hb _ (c :: r) (by simp) hpost

/-- 0 で始まらない数字の並び `d :: ds`（値 `v :: vs`）は、基数 b（2〜36）か基数 0（10進）で、前に空白、`-`、後ろに空白を
置いてもその値（符号つき）。 -/
theorem strictInum_digits {b : Nat} (hb : 2 ≤ b ∧ b ≤ 36) {base : Int} (hbase : base = b ∨ (base = 0 ∧ b = 10))
    (pre post : List Char) (hpre : ∀ c ∈ pre, isRubySpace c = true) (hpost : ∀ c ∈ post, isRubySpace c = true)
    (neg : Bool) {d : Char} {v : Nat} {ds : List Char} {vs : List Nat}
    (hd : digitIn b d = some v) (hd0 : d ≠ '0') (hds : ds.map (digitIn b) = vs.map some) :
    strictInum isRubySpace base (pre ++ ((if neg then ['-'] else []) ++ d :: (ds ++ post))) =
      .ok (if neg then -(baseVal b v vs : Int) else baseVal b v vs) := by
  have hdsp : isRubySpace d = false := by
    cases h : isRubySpace d
    · rfl
    · simp [digitIn_of_space hb.2 h] at hd
  have hdm : d ≠ '-' := by rintro rfl; simp [digitIn] at hd; omega
  have hdp : d ≠ '+' := by rintro rfl; simp [digitIn] at hd; omega
  have hdrop : ∀ r, (pre ++ r).dropWhile isRubySpace = r.dropWhile isRubySpace := by
    intro r
    induction pre with
    | nil => rfl
    | cons c p ih =>
      simp only [List.cons_append, List.dropWhile_cons, hpre c (by simp), ite_true]
      exact ih (fun x hx => hpre x (by simp [hx]))
  have hbody : strictBody isRubySpace b (d :: (ds ++ post)) = some (baseVal b v vs) := by
    simp only [strictBody, hd]
    exact strictDigits_digits_spaces hb.2 v ds post vs hds hpost
  have hpre' : ∀ t : List Char, inumPrefix base (d :: t) = some ((b : Int), d :: t) := by
    intro t
    rcases hbase with rfl | ⟨rfl, rfl⟩
    · have : ¬ ((b : Int) ≤ 0) := by omega
      unfold inumPrefix
      simp only [this, ite_false]
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hd0
      · rfl
    · unfold inumPrefix
      simp only [show (0 : Int) ≤ 0 from by decide, ite_true]
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hd0
      · simp
  have hsq : ∀ t : List Char, sqzLead isRubySpace (d :: t) = d :: t := by
    intro t; unfold sqzLead; split
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hd0
    · rfl
  have hsgn : ∀ t : List Char, inumSign (d :: t) = (none, d :: t) := by
    intro t; unfold inumSign; split
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hdm
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hdp
    · rfl
  have hrad : ¬ ¬ (2 ≤ (b : Int) ∧ (b : Int) ≤ 36) := by omega
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    unfold strictInum
    rw [hdrop, List.dropWhile_cons, hdsp]
    simp only [Bool.false_eq_true, ite_false, List.isEmpty_cons, Bool.and_false, hsgn, Option.isSome_none,
      Bool.false_and, hpre', hrad, Int.toNat_natCast, hsq, hbody]
    simp
  | true =>
    simp only [ite_true, List.singleton_append]
    unfold strictInum
    rw [hdrop, List.dropWhile_cons]
    simp only [show isRubySpace '-' = false from rfl, Bool.false_eq_true, ite_false, List.isEmpty_cons, Bool.and_false,
      inumSign, Option.isSome_some, Bool.true_and, hpre', hrad, Int.toNat_natCast, hsq, hbody]
    simp

/-! ### 評価器の呼び出し（`dispatchO` の nil の場合） -/

theorem dispatchO_integer_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Integer", .int n] st = (.ok (.int n), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, intConvE, strDeref, liftE]

theorem dispatchO_integer_float (mode : IntMode) (inv : String → List Value → St → Outcome Value) (x : Float.Model)
    (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Integer", .float x] st = liftE st (floatToInt mode .trunc x) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, intConvE, strDeref]

@[simp] theorem floatConvObjE_int (mode : IntMode) (exc : Bool) (n : Int) :
    floatConvObjE mode exc (.int n) = floatConvE exc (.int n) := rfl

@[simp] theorem floatConvObjE_str (mode : IntMode) (exc : Bool) (s : String) :
    floatConvObjE mode exc (.str s) = floatConvE exc (.str s) := rfl

/-- `Integer(s)`: NUL を含まない s を `strictInum`（基数 0）で読めれば、その数（Spinel モードでは int64 に収まるとき）。 -/
theorem dispatchO_integer_str (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St)
    (hnul : '\x00' ∉ s.toList) {n : Int} (h : strictInum isRubySpace 0 s.toList = .ok n)
    (hfit : mode = .cruby ∨ inInt64 n) :
    dispatchO mode inv .nil "%conv" [.str "Integer", .str s] st = (.ok (.int n), st) := by
  rcases hfit with rfl | hfit
  · simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, intConvE, strDeref, strIntConv, hnul, h, liftE]
  · cases mode <;> simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, intConvE, strDeref, strIntConv, hnul, h, liftE, hfit]

theorem dispatchO_float_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Float", .int n] st = (.ok (.float (intToFloat n)), st) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, floatConvE, strDeref, liftE]

theorem dispatchO_nil_to_a (mode : IntMode) (inv : String → List Value → St → Outcome Value) (st : St) :
    dispatchO mode inv .nil "to_a" [] st = allocO "Array" (.arr []) st := by
  simp [dispatchO, nilConvO]

theorem dispatchO_nil_to_h (mode : IntMode) (inv : String → List Value → St → Outcome Value) (st : St) :
    dispatchO mode inv .nil "to_h" [] st = allocO "Hash" (.hash [] .nil 0) st := by
  simp [dispatchO, nilConvO]

theorem dispatchO_array_nil (mode : IntMode) (inv : String → List Value → St → Outcome Value) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Array", .nil] st = allocO "Array" (.arr []) st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO]

theorem dispatchO_array_ary (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Array", .ref "Array" a] st = (.ok (.ref "Array" a), st) := by
  simp [dispatchO, convO, convKind, convUserObj, builtinClassNames, convToARecv, nilConvO]

/-- `Array(a..b)` は Range の `to_a`（`(a..b).to_a` と同じ本体の表のメソッド）。 -/
theorem dispatchO_array_range (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a b : Int) (x : Bool)
    (st : St) :
    dispatchO mode inv .nil "%conv" [.str "Array", .range a b x] st = inv (methodKey "Range" "to_a") [.range a b x] st := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, Value.className]

end SpinelSem
