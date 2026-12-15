import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntDigitsOpen
import SpinelSem.ExcLemmas
import SpinelSem.HeapLemmas
import SpinelSem.IntBitLemmas
import SpinelSem.IntQueryLemmas
import SpinelSem.ObjectLemmas
import SpinelSem.RangeLemmas
import SpinelSem.ReturnLemmas
import SpinelSem.StringLemmas

/-!
# tests/programs/int_digits_open.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntDigitsOpen.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntDigitsOpen.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntDigitsOpen.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntDigitsOpen

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_digits_open.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntDigitsOpen.program =
      { stdout := "[3, 0, 2, 1]\n[0]\n[15, 15]\n[807, 775, 854, 36, 372, 223, 9]\nout of domain\ninvalid radix 1\n0\n1\n8\n9\n0\n8\n63\n4\n-3\n-3\n2\ndivided by 0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Spinel の builtins/integer.rb の Integer#ceildiv・bit_length・digits

docs/roadmap.md の実証の候補。Spinel が Ruby で書いている `Integer#ceildiv`・`bit_length`・`digits` を、`class Integer` を開く形のまま
写したもの（`ceildiv`・`bit_length` は意味論の組み込みの名前なので `ceildiv_r`・`bit_length_r` にした。書き換えたところは
tests/programs/int_digits_open.rb の先頭）。示すのは次のこと。

- `ceildiv_send`・`ceildiv_send_builtin`: 0 でない整数 y について、`x.ceildiv_r(y)` は `-((-x).fdiv y)` を返し、意味論の組み込みの
  `x.ceildiv(y)` と同じ結果（Spinel の本体は `-(self.div(-other))` で、CRuby の組み込みと同じ値になること）。
  `ceildiv_send_spec`: 正の y なら、結果 q は `(q - 1) * y < x ≤ q * y`。`ceildiv_send_zero`・`ceildiv_send_type_error`: 0 と Integer でない値
- `bit_length_send`・`bit_length_send_builtin`: `x.bit_length_r` は組み込みの `x.bit_length` と同じ `intBitLength x` を返す
  （16 桁ずつずらす while と、8・4・2・1 桁の if の二分探索）。`bit_length_send_bounds`: 正の x なら `2^(r-1) ≤ x < 2^r`
- `digits_send`・`digits_send_zero`: 0 以上の x と 2 以上の基数 B について、`x.digits(B)` は新しい配列 `digitsOf B x`（0 なら `[0]`）を返す。
  `digitsOf_lt`・`digitsOf_value`: 各桁は B 未満で、桁から元の数に戻る（`Σ dᵢ·Bⁱ = x`）。`digits_send_domain_error`: 負の x は Math::DomainError

前提: 整数はモードの範囲に収まる（`Fits`。Spinel モードでは int64）。while の回る回数が上限 `c.fuel` より小さい
（`bit_length_r` はビットの数、`digits` は桁の数）。メソッド表 `ms` は、それぞれが `class Integer` で足したメソッドであることだけを前提にする。
-/

/-! #### ceildiv -/

abbrev ceildivM : MethodDef := ClassMember.toMethod "Integer" (.defn IntDigitsOpen.Integer.«ceildiv_r»)

/-- 割る数の符号を変えた床除算は、割られる数の符号を変えた床除算と同じ。 -/
theorem fdiv_neg_right (a b : Int) : a.fdiv (-b) = (-a).fdiv b := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [Int.fdiv_neg, Int.neg_fdiv]
    · by_cases hd : b ∣ a <;> simp [hd, hb]
    · exact hb

/-- **`x.ceildiv_r(y)` の値**: 0 でない y について、`-(x.div(-y))` は `-((-x).fdiv y)` を返し、状態を変えない
（-y、`(-x).fdiv y` とその符号を変えた値がモードの範囲に収まるとき）。 -/
theorem ceildiv_send (ms : Methods) (hms : ms.find? (methodKey "Integer" "ceildiv_r") = some ceildivM) (k : Nat)
    (x y : Int) (hy : y ≠ 0) (c : Ctx) (st : St) (hny : Fits c.mode (-y)) (hq : Fits c.mode ((-x).fdiv y))
    (hnq : Fits c.mode (-((-x).fdiv y))) :
    dispatch (table ms (k + 1)) (.int x) "ceildiv_r" [.int y] c st = (.ok (.int (-((-x).fdiv y))), st) := by
  rw [dispatch_int_open (f := "ceildiv_r") (hb := by decide)]
  have hp : ceildivM.params = [selfKey, "other"] := rfl
  have hny0 : -y ≠ 0 := by omega
  refine table_call_pure (m := ceildivM) { st with env := ceildivM.params.zip [.int x, .int y] } hms rfl ?_ rfl
  show denote _ IntDigitsOpen.Integer.«ceildiv_r».body _ _ = _
  rw [IntDigitsOpen.Code.Integer.«ceildiv_r_eq»]
  have hdiv := evalSend_div (m := c.mode) (a := x) hny0 (by rw [fdiv_neg_right]; exact hq)
  rw [fdiv_neg_right] at hdiv
  simp [IntDigitsOpen.Code.Integer.«ceildiv_r», hp, rubym, List.lookup, selfVal, evalSelf, selfKey, negM_run hny,
    dispatch_int, hdiv, liftE, negM_run hnq]

/-- **組み込みと同じ**: `x.ceildiv_r(y)` は、意味論の組み込みの `x.ceildiv(y)` と同じ結果。 -/
theorem ceildiv_send_builtin (ms : Methods) (hms : ms.find? (methodKey "Integer" "ceildiv_r") = some ceildivM) (k : Nat)
    (x y : Int) (hy : y ≠ 0) (c : Ctx) (st : St) (hny : Fits c.mode (-y)) (hq : Fits c.mode ((-x).fdiv y))
    (hnq : Fits c.mode (-((-x).fdiv y))) :
    dispatch (table ms (k + 1)) (.int x) "ceildiv_r" [.int y] c st =
      dispatch (table ms (k + 1)) (.int x) "ceildiv" [.int y] c st := by
  rw [ceildiv_send ms hms k x y hy c st hny hq hnq, dispatch_int (table ms (k + 1)) x "ceildiv" [.int y], evalSend_ceildiv hy hnq]
  rfl

/-- **`x.ceildiv_r(y)` の仕様**: 正の y について、結果 q は `(q - 1) * y < x ≤ q * y`（x 個を y 個ずつ入れる箱の数）。 -/
theorem ceildiv_send_spec (ms : Methods) (hms : ms.find? (methodKey "Integer" "ceildiv_r") = some ceildivM) (k : Nat)
    (x y : Int) (hy : 0 < y) (c : Ctx) (st : St) (hny : Fits c.mode (-y)) (hq : Fits c.mode ((-x).fdiv y))
    (hnq : Fits c.mode (-((-x).fdiv y))) :
    ∃ q, dispatch (table ms (k + 1)) (.int x) "ceildiv_r" [.int y] c st = (.ok (.int q), st) ∧
      (q - 1) * y < x ∧ x ≤ q * y :=
  ⟨_, ceildiv_send ms hms k x y (by omega) c st hny hq hnq, ceildiv_spec x y hy⟩

/-- **0 で割る**: `x.ceildiv_r(0)` は ZeroDivisionError で止まり、状態を変えない。 -/
theorem ceildiv_send_zero (ms : Methods) (hms : ms.find? (methodKey "Integer" "ceildiv_r") = some ceildivM) (k : Nat)
    (x : Int) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (.int x) "ceildiv_r" [.int 0] c st =
      (.error (.exc "ZeroDivisionError" "divided by 0"), st) := by
  rw [dispatch_int_open (f := "ceildiv_r") (hb := by decide)]
  have hp : ceildivM.params = [selfKey, "other"] := rfl
  have h0 : Fits c.mode (-0) := fits_of_nonneg (by omega) (by omega)
  rw [table_call_error (e := .exc "ZeroDivisionError" "divided by 0")
    (st2 := { st with env := ceildivM.params.zip [.int x, .int 0] }) hms rfl ?_]
  · rfl
  · show denote _ IntDigitsOpen.Integer.«ceildiv_r».body _ _ = _
    rw [IntDigitsOpen.Code.Integer.«ceildiv_r_eq»]
    simp [IntDigitsOpen.Code.Integer.«ceildiv_r», hp, rubym, List.lookup, selfVal, evalSelf, selfKey, negM_run h0,
      dispatch_int, evalSend_div_zero x "div" (by simp), liftE]

/-- **Integer でない引数**: `is_a?(Integer)` が偽の値 y について、`x.ceildiv_r(y)` は TypeError「not an integer」で止まる。 -/
theorem ceildiv_send_type_error (ms : Methods) (hms : ms.find? (methodKey "Integer" "ceildiv_r") = some ceildivM)
    (k : Nat) (x : Int) (y : Value) (hy : isAV y "Integer" = false) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (.int x) "ceildiv_r" [y] c st = (.error (.exc "TypeError" "not an integer"), st) := by
  rw [dispatch_int_open (f := "ceildiv_r") (hb := by decide)]
  have hp : ceildivM.params = [selfKey, "other"] := rfl
  rw [table_call_error (e := .exc "TypeError" "not an integer") (st2 := { st with env := ceildivM.params.zip [.int x, y] })
    hms rfl ?_]
  · rfl
  · show denote _ IntDigitsOpen.Integer.«ceildiv_r».body _ _ = _
    rw [IntDigitsOpen.Code.Integer.«ceildiv_r_eq»]
    simp [IntDigitsOpen.Code.Integer.«ceildiv_r», hp, rubym, hy, selfKey]

/-! #### bit_length -/

theorem natBitLength_shift (n j : Nat) (h : 2 ^ j ≤ n) : natBitLength n = natBitLength (n / 2 ^ j) + j := by
  have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hn : n ≠ 0 := by omega
  have hq : n / 2 ^ j ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hp (x := 1) (y := n)).2 (by simpa using h)
    omega
  simp only [natBitLength, hn, hq, ite_false]
  have hL := (Nat.le_log2 hn).2 h
  have e : (n / 2 ^ j).log2 = n.log2 - j := by
    rw [Nat.log2_eq_iff hq]
    have h1 := Nat.log2_self_le hn
    have h2 := (Nat.lt_log2_self (n := n))
    constructor
    · rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add]
      rw [Nat.sub_add_cancel hL]; exact h1
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
      have : n.log2 - j + 1 + j = n.log2 + 1 := by omega
      rw [this]; exact h2
  omega

theorem natBitLength_le (n : Nat) : natBitLength n ≤ n := by
  unfold natBitLength
  split
  · omega
  · have := (Nat.log2_lt (n := n) (k := n) (by assumption)).2 Nat.lt_two_pow_self
    omega

theorem intBitLength_shift (n : Int) (j : Nat) (h : 2 ^ j ≤ n) :
    (intBitLength n : Int) = intBitLength (n / 2 ^ j) + j := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by have : (0:Int) < 2 ^ j := Int.pow_pos (by decide); omega⟩
  have h' : 2 ^ j ≤ m := by exact_mod_cast h
  have e : (m : Int) / 2 ^ j = ((m / 2 ^ j : Nat) : Int) := by norm_cast
  rw [e]
  exact_mod_cast natBitLength_shift m j h'

theorem intBitLength_small (n : Int) (h0 : 0 ≤ n) (h1 : n < 2) : (intBitLength n : Int) = n := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem intBitLength_le (n : Int) (h0 : 0 ≤ n) : (intBitLength n : Int) ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  exact_mod_cast natBitLength_le m

/-- 負の数のビットの数は、反転（`~x = -x - 1`）した数のビットの数。 -/
theorem intBitLength_neg (x : Int) (h : x < 0) : intBitLength x = intBitLength (-x - 1) := by
  cases x with
  | ofNat m => exact absurd h (by simp)
  | negSucc m =>
    have : -Int.negSucc m - 1 = ((m : Nat) : Int) := by rw [Int.negSucc_eq]; omega
    rw [this]; rfl

theorem evalSend_int_not {m : IntMode} (n : Int) : evalSend m (.int n) "~" [] = .ok (.int (-n - 1)) := rfl

abbrev bitLenM : MethodDef := ClassMember.toMethod "Integer" (.defn IntDigitsOpen.Integer.«bit_length_r»)

/-- `bit_length_r` の本体を回している間のローカル変数: n は 0 以上、b と n のビットの数の和は X のビットの数。 -/
def BitInv (st : St) (X : Int) (lo : Int → Prop) (s : St) : Prop :=
  ∃ E n b, s = { st with env := E } ∧ E.lookup "n" = .int n ∧ E.lookup "b" = .int b ∧ 0 ≤ n ∧ lo n ∧ 0 ≤ b ∧
    b + intBitLength n = intBitLength X

def ifShift (call : Callee) (t j : Int) : RubyM Value := do
  if (← binop .ge (← var "n") (← lit t)).truthy then (do
      let _ ← assign "b" (← binop .add (← var "b") (← lit j))
      assign "n" (← dispatch call (← var "n") ">>" [← lit j])
    ) else (do
      pure .nil
    )

theorem ite_bind' {p : Prop} [Decidable p] {α β : Type} (a b : RubyM α) (f : α → RubyM β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl

theorem code_bit_length_r (call : Callee) : IntDigitsOpen.Code.Integer.«bit_length_r» call = (do
  let _ ← assign "n" (← (if (← binop .lt (← selfVal) (← lit 0)).truthy then (do dispatch call (← selfVal) "~" []) else (do selfVal)))
  let _ ← assign "b" (← lit 0)
  let _ ← whileM (do binop .ge (← var "n") (← lit 65536)) (do
    let _ ← assign "b" (← binop .add (← var "b") (← lit 16))
    assign "n" (← dispatch call (← var "n") ">>" [← lit 16])
  )
  let _ ← ifShift call 256 8
  let _ ← ifShift call 16 4
  let _ ← ifShift call 4 2
  let _ ← ifShift call 2 1
  binop .add (← var "b") (← var "n")) := by
  simp only [IntDigitsOpen.Code.Integer.«bit_length_r», ifShift, bind_assoc, ite_bind']

/-- `if n >= t then b += j; n = n >> j end`（t = 2^j）: n < t*t なら、終わった後は n < t。 -/
theorem ifShift_run (ms : Methods) (k : Nat) (c : Ctx) (st : St) (X t j : Int) (hj : 0 ≤ j) (ht : t = 2 ^ j.toNat)
    (htb : t ≤ 65536) (hfit : ∀ v, 0 ≤ v → v ≤ X → Fits c.mode v) (hblX : (intBitLength X : Int) ≤ X)
    (s : St) (h0 : BitInv st X (· < t * t) s) :
    ∃ v s', ifShift (table ms k) t j c s = (.ok v, s') ∧ BitInv st X (· < t) s' := by
  obtain ⟨E, n, b, rfl, hn, hb, hn0, hlo, hb0, hbl⟩ := h0
  have htp : (0 : Int) < t := by rw [ht]; exact Int.pow_pos (by decide)
  have hlt : Fits c.mode t := fits_of_nonneg (by omega) (by omega)
  have hsh : ∀ a : Int, evalSend c.mode (.int a) ">>" [.int j] = .ok (.int (a / t)) := fun a => by
    have := evalSend_int_shr (m := c.mode) a j.toNat
    rw [Int.toNat_of_nonneg hj] at this
    rw [this, ht]
  by_cases hge : t ≤ n
  · have hs := intBitLength_shift n j.toNat (by rw [← ht]; exact hge)
    rw [← ht] at hs
    have hq0 : 0 ≤ n / t := Int.ediv_nonneg hn0 (by omega)
    have hqt : n / t < t := by
      rw [Int.ediv_lt_iff_lt_mul htp]; exact hlo
    have hjb : (j.toNat : Int) = j := Int.toNat_of_nonneg hj
    have hbl2 : (intBitLength (n / t) : Int) ≥ 0 := by omega
    have hfb : Fits c.mode (b + j) := hfit _ (by omega) (by omega)
    have hfj : Fits c.mode j := hfit _ hj (by omega)
    refine ⟨.int (n / t), { st with env := (E.set "b" (.int (b + j))).set "n" (.int (n / t)) }, ?_,
      ⟨(E.set "b" (.int (b + j))).set "n" (.int (n / t)), n / t, b + j, rfl, by simp [rubym], by simp [rubym], hq0, hqt, by omega, by omega⟩⟩
    simp [ifShift, rubym, hn, hb, lit_run hlt, lit_run hfj, hge, evalBinOp_add hfb, hsh, liftE]
  · refine ⟨.nil, { st with env := E }, ?_, ⟨E, n, b, rfl, hn, hb, hn0, by omega, hb0, hbl⟩⟩
    simp [ifShift, rubym, hn, lit_run hlt, hge]

/-- `bit_length_r` の while（16 桁ずつずらす）。 -/
theorem bit_loop (ms : Methods) (k : Nat) (c : Ctx) (st : St) (X : Int) (E0 : Env)
    (hfit : ∀ v, 0 ≤ v → v ≤ X → Fits c.mode v) (hblX : (intBitLength X : Int) ≤ X)
    (h0 : BitInv st X (fun _ => True) { st with env := E0 }) (hfuel : intBitLength X < c.fuel) :
    ∃ s1, whileM (do binop .ge (← var "n") (← lit 65536)) (do
        let _ ← assign "b" (← binop .add (← var "b") (← lit 16))
        assign "n" (← dispatch (table ms k) (← var "n") ">>" [← lit 16])) c { st with env := E0 } = (.ok .nil, s1) ∧
      BitInv st X (· < 65536) s1 := by
  have hs16 : ∀ a : Int, evalSend c.mode (.int a) ">>" [.int 16] = .ok (.int (a / 65536)) := fun a => by
    simpa using evalSend_int_shr (m := c.mode) a 16
  generalize hW : whileM _ _ c _ = W
  have hres := whileM_inv_eq hW (BitInv st X (fun _ => True)) (BitInv st X (· < 65536))
    (fun s => match s.env.lookup "n" with | .int i => intBitLength i | _ => 0) ?step h0 ?fuel
  · obtain ⟨s1, rfl, h⟩ := hres
    exact ⟨s1, rfl, h⟩
  case fuel =>
    obtain ⟨E, n, b, he, hn, hb, hn0, -, hb0, hbl⟩ := h0
    rw [he]; simp only [hn]; omega
  case step =>
    rintro s ⟨E, n, b, rfl, hn, hb, hn0, -, hb0, hbl⟩
    refine ⟨.bool (decide (n ≥ 65536)), { st with env := E }, ?_, ?_, ?_⟩
    · simp [rubym, hn, lit_run (fits_of_nonneg (m := c.mode) (n := 65536) (by omega) (by omega))]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hsh := intBitLength_shift n 16 (by simpa using ht)
      simp only [show ((2 : Int) ^ 16) = 65536 by rfl] at hsh
      have hq0 : 0 ≤ n / 65536 := Int.ediv_nonneg hn0 (by omega)
      have hfb : Fits c.mode (b + 16) := hfit _ (by omega) (by omega)
      refine ⟨.int (n / 65536), { st with env := (E.set "b" (.int (b + 16))).set "n" (.int (n / 65536)) }, ?_,
        ⟨(E.set "b" (.int (b + 16))).set "n" (.int (n / 65536)), n / 65536, b + 16, rfl, by simp [rubym], by simp [rubym], hq0, trivial, by omega, by omega⟩, ?_⟩
      · simp [rubym, hn, hb, evalBinOp_add hfb, hs16, liftE,
          lit_run (fits_of_nonneg (m := c.mode) (n := 16) (by omega) (by omega))]
      · simp only [Env.lookup_set_self, hn]; omega
    · intro hf
      simp only [truthy_bool, decide_eq_false_iff_not] at hf
      exact ⟨E, n, b, rfl, hn, hb, hn0, by omega, hb0, hbl⟩

theorem bit_length_body (ms : Methods) (k : Nat) (x : Int) (c : Ctx) (st : St) (hx : Fits c.mode x) (hfuel : intBitLength x < c.fuel) :
    ∃ st2, denote (table ms k) bitLenM.body c { st with env := bitLenM.params.zip [.int x] } = (.ok (.int (intBitLength x)), st2) ∧
      st2.out = st.out ∧ st2.heap = st.heap := by
  show ∃ st2, denote _ IntDigitsOpen.Integer.«bit_length_r».body _ _ = _ ∧ _
  rw [IntDigitsOpen.Code.Integer.«bit_length_r_eq»]
  have hp : bitLenM.params = [selfKey] := rfl
  -- X: 符号を除いた数
  let X : Int := if x < 0 then -x - 1 else x
  have hX0 : 0 ≤ X := by simp only [X]; split <;> omega
  have hXbl : intBitLength x = intBitLength X := by
    simp only [X]; split
    · exact intBitLength_neg x (by assumption)
    · rfl
  have hfit : ∀ v, 0 ≤ v → v ≤ X → Fits c.mode v := by
    intro v h0 h1
    rcases hx with h | ⟨h2, h3⟩
    · exact .inl h
    · refine .inr ⟨by simp only [int64Min] at *; omega, ?_⟩
      simp only [X, int64Max, int64Min] at *; split at h1 <;> omega
  have hblX := intBitLength_le X hX0
  have hs16 : ∀ a : Int, evalSend c.mode (.int a) ">>" [.int 16] = .ok (.int (a / 65536)) := fun a => by
    simpa using evalSend_int_shr (m := c.mode) a 16
  rw [code_bit_length_r]
  simp [hp, rubym, List.lookup, selfVal, evalSelf, selfKey, evalSend_int_not]
  have hXe : (if x < 0 then -x - 1 else x) = X := rfl
  rw [hXbl]; rw [hXbl] at hfuel
  by_cases hx0 : x < 0 <;> simp only [hx0, ite_true, ite_false] <;>
    (first | rw [show -x - 1 = X by simp [X, hx0]] | rw [show Env.set [("self", Value.int x)] "n" (Value.int x) = Env.set [("self", Value.int x)] "n" (Value.int X) by simp [X, hx0]])
  all_goals
    obtain ⟨s1, hW, E1, n1, b1, rfl, hn1, hb1, hn10, hn1lo, hb10, hbl1⟩ := bit_loop ms k c st X ((Env.set [("self", Value.int x)] "n" (Value.int X)).set "b" (Value.int 0)) hfit hblX
      ⟨_, X, 0, rfl, by simp [rubym], by simp [rubym], hX0, trivial, by omega, by omega⟩ hfuel
    rw [hW, bindO_ok]
    have hI1 : BitInv st X (· < 256 * 256) { st with env := E1 } := ⟨E1, n1, b1, rfl, hn1, hb1, hn10, hn1lo, hb10, hbl1⟩
    obtain ⟨_, s2, h2, hI2⟩ := ifShift_run ms k c st X 256 8 (by omega) (by decide) (by omega) hfit hblX _ hI1
    rw [h2, bindO_ok]
    obtain ⟨_, s3, h3, hI3⟩ := ifShift_run ms k c st X 16 4 (by omega) (by decide) (by omega) hfit hblX _ hI2
    rw [h3, bindO_ok]
    obtain ⟨_, s4, h4, hI4⟩ := ifShift_run ms k c st X 4 2 (by omega) (by decide) (by omega) hfit hblX _ hI3
    rw [h4, bindO_ok]
    obtain ⟨_, s5, h5, E5, n5, b5, rfl, hn5, hb5, hn50, hn5lo, hb50, hbl5⟩ :=
      ifShift_run ms k c st X 2 1 (by omega) (by decide) (by omega) hfit hblX _ hI4
    rw [h5, bindO_ok]
    have hsm := intBitLength_small n5 hn50 hn5lo
    have hf : Fits c.mode (b5 + n5) := hfit _ (by omega) (by omega)
    refine ⟨{ st with env := E5 }, ?_, rfl, rfl⟩
    simp [rubym, hn5, hb5, evalBinOp_add hf]
    omega

/-- **`x.bit_length_r` の値**: 組み込みの `bit_length` と同じ `intBitLength x` を返し、状態を変えない
（x がモードの範囲に収まり、ビットの数が while の上限 `c.fuel` より小さいとき）。 -/
theorem bit_length_send (ms : Methods) (hms : ms.find? (methodKey "Integer" "bit_length_r") = some bitLenM) (k : Nat)
    (x : Int) (c : Ctx) (st : St) (hx : Fits c.mode x) (hfuel : intBitLength x < c.fuel) :
    dispatch (table ms (k + 1)) (.int x) "bit_length_r" [] c st = (.ok (.int (intBitLength x)), st) := by
  rw [dispatch_int_open (f := "bit_length_r") (hb := by decide)]
  exact table_call_pure' hms rfl (bit_length_body ms k x c st hx hfuel)

/-- **組み込みと同じ**: `x.bit_length_r` は、意味論の組み込みの `x.bit_length` と同じ結果。 -/
theorem bit_length_send_builtin (ms : Methods) (hms : ms.find? (methodKey "Integer" "bit_length_r") = some bitLenM)
    (k : Nat) (x : Int) (c : Ctx) (st : St) (hx : Fits c.mode x) (hfuel : intBitLength x < c.fuel) :
    dispatch (table ms (k + 1)) (.int x) "bit_length_r" [] c st = dispatch (table ms (k + 1)) (.int x) "bit_length" [] c st := by
  rw [bit_length_send ms hms k x c st hx hfuel, dispatch_int (table ms (k + 1)) x "bit_length" [], evalSend_int_bit_length]
  rfl

/-- **`x.bit_length_r` の仕様**: 正の x について、結果 r は `2^(r-1) ≤ x < 2^r`。 -/
theorem bit_length_send_bounds (ms : Methods) (hms : ms.find? (methodKey "Integer" "bit_length_r") = some bitLenM)
    (k : Nat) (x : Int) (hx0 : 0 < x) (c : Ctx) (st : St) (hx : Fits c.mode x) (hfuel : intBitLength x < c.fuel) :
    ∃ r : Nat, dispatch (table ms (k + 1)) (.int x) "bit_length_r" [] c st = (.ok (.int r), st) ∧
      2 ^ (r - 1) ≤ x ∧ x < 2 ^ r :=
  ⟨_, bit_length_send ms hms k x c st hx hfuel, (intBitLength_pos hx0).1, (intBitLength_pos hx0).2.1⟩

/-! #### digits -/

/-- n の b 進の桁を下の桁から並べたもの（n = 0 なら空。Ruby の `digits` は 0 に `[0]` を返す）。 -/
def digitsOf (b : Nat) (n : Nat) : List Nat :=
  if _h : n = 0 ∨ b < 2 then [] else n % b :: digitsOf b (n / b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem digitsOf_zero (b : Nat) : digitsOf b 0 = [] := by rw [digitsOf]; simp
theorem digitsOf_pos {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) : digitsOf b n = n % b :: digitsOf b (n / b) := by
  rw [digitsOf]; simp only [show ¬ (n = 0 ∨ b < 2) by omega, dite_false]

abbrev digitsM : MethodDef := ClassMember.toMethod "Integer" (.defn IntDigitsOpen.Integer.«digits»)

def DigInv (st : St) (x B : Nat) (fin : Nat → Prop) (s : St) : Prop :=
  ∃ (E : Env) (m : Nat) (ds : List Nat), s = { st with env := E, heap := st.heap ++ [.arr (ds.map fun d : Nat => Value.int (d : Int))] } ∧
    E.lookup "n" = .int (m : Int) ∧ E.lookup "result" = .ref "Array" st.heap.length ∧ E.lookup "base" = .int B ∧
    ds ++ digitsOf B m = digitsOf B x ∧ m ≤ x ∧ fin m

theorem dig_loop (ms : Methods) (k : Nat) (c : Ctx) (st : St) (x B : Nat) (hB : 2 ≤ B) (E0 : Env)
    (hx : Fits c.mode (x : Int)) (hBf : Fits c.mode (B : Int))
    (h0 : DigInv st x B (fun _ => True) { st with env := E0, heap := st.heap ++ [.arr []] })
    (hfuel : (digitsOf B x).length < c.fuel) :
    ∃ s1, whileM (do binop .gt (← var "n") (← lit 0)) (do
        let _ ← dispatch (table ms k) (← var "result") "<<" [← binop .mod (← var "n") (← var "base")]
        assign "n" (← binop .div (← var "n") (← var "base"))) c
        { st with env := E0, heap := st.heap ++ [.arr []] } = (.ok .nil, s1) ∧ DigInv st x B (· = 0) s1 := by
  have h0f : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  generalize hW : whileM _ _ c _ = W
  have hres := whileM_inv_eq hW (DigInv st x B (fun _ => True)) (DigInv st x B (· = 0))
    (fun s => match s.env.lookup "n" with | .int i => (digitsOf B i.toNat).length | _ => 0) ?step h0 ?fuel
  · obtain ⟨s1, rfl, h⟩ := hres
    exact ⟨s1, rfl, h⟩
  case fuel =>
    obtain ⟨E, m, ds, he, hn, -, -, hds, hm, -⟩ := h0
    rw [he]; simp only [hn, Int.toNat_natCast]
    have := congrArg List.length hds
    simp at this; omega
  case step =>
    rintro s ⟨E, m, ds, rfl, hn, hr, hb, hds, hm, -⟩
    refine ⟨.bool (decide ((m : Int) > 0)), { st with env := E, heap := st.heap ++ [.arr (ds.map fun d : Nat => Value.int (d : Int))] }, ?_, ?_, ?_⟩
    · simp [rubym, hn, lit_run h0f]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hm0 : 0 < m := by omega
      have hmod : Int.fmod (m : Int) (B : Int) = ((m % B : Nat) : Int) := (Int.ofNat_fmod m B).symm
      have hlt : m % B < B := Nat.mod_lt _ (by omega)
      have hfm : Fits c.mode ((m % B : Nat) : Int) := by
        rcases hBf with h | ⟨_, h2⟩
        · exact .inl h
        · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
      have hfmm : Fits c.mode (m : Int) := by
        rcases hx with h | ⟨_, h2⟩
        · exact .inl h
        · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
      have hdiv := evalBinOp_div_nat (m := c.mode) m (B : Int) (by omega) hfmm
      simp only [Int.toNat_natCast] at hdiv
      have hdm := digitsOf_pos hB hm0
      let s' : St := { st with env := E.set "n" (.int ((m / B : Nat) : Int)), heap := st.heap ++ [.arr ((ds ++ [m % B]).map fun d : Nat => Value.int (d : Int))] }
      refine ⟨.int ((m / B : Nat) : Int), s', ?_,
        ⟨E.set "n" (.int ((m / B : Nat) : Int)), m / B, ds ++ [m % B], rfl, by simp [rubym], ?_, ?_, ?_, ?_, trivial⟩, ?_⟩
      · simp [rubym, hn, hr, hb, evalBinOp_mod (show (B : Int) ≠ 0 by omega) (hmod ▸ hfm), hmod, hdiv,
          dispatch_array, arraySendO, liftE, St.setHeap, s']
      · rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hr
      · rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hb
      · rw [← hds, hdm]; simp
      · have := Nat.div_le_self m B; omega
      · show (match (E.set "n" (.int ((m / B : Nat) : Int))).lookup "n" with
          | .int i => (digitsOf B i.toNat).length | _ => 0) < _
        rw [Env.lookup_set_self]
        simp only [Int.toNat_natCast, hn, hdm, List.length_cons]
        omega
    · intro hf
      simp only [truthy_bool, decide_eq_false_iff_not] at hf
      exact ⟨E, m, ds, rfl, hn, hr, hb, hds, hm, by omega⟩

theorem digits_body (ms : Methods) (k : Nat) (x B : Nat) (hB : 2 ≤ B) (hx0 : 0 < x) (c : Ctx) (st : St)
    (hx : Fits c.mode (x : Int)) (hBf : Fits c.mode (B : Int)) (hfuel : (digitsOf B x).length < c.fuel) :
    ∃ st2, denote (table ms k) digitsM.body c { st with env := digitsM.params.zip [.int x, .int B] } =
      (.ok (.ref "Array" st.heap.length), st2) ∧ st2.out = st.out ∧ st2.frames = st.frames ∧
      st2.heap = st.heap ++ [.arr ((digitsOf B x).map fun d : Nat => Value.int (d : Int))] := by
  show ∃ st2, denote _ IntDigitsOpen.Integer.«digits».body _ _ = _ ∧ _
  rw [IntDigitsOpen.Code.Integer.«digits_eq»]
  have hp : digitsM.params = [selfKey, "base"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h2 : Fits c.mode 2 := fits_of_nonneg (by omega) (by omega)
  have hB0 : ¬ ((B : Int) < 0) := by omega
  have hB2 : ¬ ((B : Int) < 2) := by omega
  have hxn : ¬ ((x : Int) < 0) := by omega
  have hxz : ¬ ((x : Int) = 0) := by omega
  simp [IntDigitsOpen.Code.Integer.«digits», hp, rubym, List.lookup, selfVal, evalSelf, selfKey, lit_run h0, lit_run h2,
    hB0, hB2, hxn, arrLit, allocO, Env.set, show x ≠ 0 by omega]
  obtain ⟨s1, hW, E1, m, ds, rfl, hn, hr, hb, hds, hm, hm0⟩ := dig_loop ms k c st x B hB
    [("n", .int x), ("result", .ref "Array" st.heap.length), ("self", .int x), ("base", .int B)] hx hBf
    ⟨_, x, [], rfl, by simp [rubym], by simp [rubym], by simp [rubym], by simp, Nat.le_refl _, trivial⟩ hfuel
  subst hm0
  rw [digitsOf_zero, List.append_nil] at hds
  subst hds
  rw [hW, bindO_ok]
  exact ⟨{ st with env := E1, heap := st.heap ++ [.arr ((digitsOf B x).map fun d : Nat => Value.int (d : Int))] },
    by simp [hr], rfl, rfl, rfl⟩

/-- 各桁は基数より小さい。 -/
theorem digitsOf_lt (b : Nat) (hb : 2 ≤ b) : ∀ n, ∀ d ∈ digitsOf b n, d < b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitsOf_zero] at hd
    · rw [digitsOf_pos hb hn] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.mod_lt _ (by omega)
      · exact ih (n / b) (Nat.div_lt_self hn (by omega)) d hd

/-- 下の桁から `d₀ + b·(d₁ + b·(d₂ + …))` と組み立てると元の数に戻る（`Σ dᵢ·bⁱ = n`）。 -/
theorem digitsOf_value (b : Nat) (hb : 2 ≤ b) : ∀ n, (digitsOf b n).foldr (fun d acc => d + b * acc) 0 = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digitsOf_zero]
    · rw [digitsOf_pos hb hn, List.foldr_cons, ih (n / b) (Nat.div_lt_self hn (by omega))]
      exact Nat.mod_add_div n b

/-- **`x.digits(B)` の値**: 正の x と 2 以上の B について、`class Integer` で足した `digits` は新しい配列 `digitsOf B x` を返す
（ヒープの末尾に足す。x と B がモードの範囲に収まり、桁の数が while の上限 `c.fuel` より小さいとき）。 -/
theorem digits_send (ms : Methods) (hms : ms.find? (methodKey "Integer" "digits") = some digitsM) (k : Nat)
    (x B : Nat) (hB : 2 ≤ B) (hx0 : 0 < x) (c : Ctx) (st : St)
    (hx : Fits c.mode (x : Int)) (hBf : Fits c.mode (B : Int)) (hfuel : (digitsOf B x).length < c.fuel) :
    dispatch (table ms (k + 1)) (.int x) "digits" [.int B] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((digitsOf B x).map fun d : Nat => Value.int (d : Int))] }) := by
  rw [dispatch_int_open (f := "digits") (hb := by decide)]
  obtain ⟨st2, hb, ho, hf, hh⟩ := digits_body ms k x B hB hx0 c st hx hBf hfuel
  rw [table_call hms rfl hb]
  cases st2; simp_all

/-- **`0.digits(B)`**: 2 以上の B について、`[0]` を返す（本体の `return [0] if self == 0`）。 -/
theorem digits_send_zero (ms : Methods) (hms : ms.find? (methodKey "Integer" "digits") = some digitsM) (k : Nat)
    (B : Nat) (hB : 2 ≤ B) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (.int 0) "digits" [.int B] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [.int 0]] }) := by
  rw [dispatch_int_open (f := "digits") (hb := by decide)]
  have hp : digitsM.params = [selfKey, "base"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h2 : Fits c.mode 2 := fits_of_nonneg (by omega) (by omega)
  have hB0 : ¬ ((B : Int) < 0) := by omega
  have hB2 : ¬ ((B : Int) < 2) := by omega
  rw [table_call_ret (st2 := { st with env := digitsM.params.zip [.int 0, .int B], heap := st.heap ++ [.arr [.int 0]] })
    hms rfl ?_]
  show denote _ IntDigitsOpen.Integer.«digits».body _ _ = _
  rw [IntDigitsOpen.Code.Integer.«digits_eq»]
  simp [IntDigitsOpen.Code.Integer.«digits», hp, rubym, List.lookup, selfVal, evalSelf, selfKey, lit_run h0, lit_run h2,
    hB0, hB2, arrLit, allocO]

/-- **負の数の `digits`**: 2 以上の B と負の x について、`x.digits(B)` は Math::DomainError「out of domain」で止まる。 -/
theorem digits_send_domain_error (ms : Methods) (hms : ms.find? (methodKey "Integer" "digits") = some digitsM) (k : Nat)
    (x : Int) (hx : x < 0) (B : Nat) (hB : 2 ≤ B) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (.int x) "digits" [.int B] c st =
      (.error (.exc "Math::DomainError" "out of domain"), st) := by
  rw [dispatch_int_open (f := "digits") (hb := by decide)]
  have hp : digitsM.params = [selfKey, "base"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h2 : Fits c.mode 2 := fits_of_nonneg (by omega) (by omega)
  have hB0 : ¬ ((B : Int) < 0) := by omega
  have hB2 : ¬ ((B : Int) < 2) := by omega
  rw [table_call_error (e := .exc "Math::DomainError" "out of domain")
    (st2 := { st with env := digitsM.params.zip [.int x, .int B] }) hms rfl ?_]
  · rfl
  · show denote _ IntDigitsOpen.Integer.«digits».body _ _ = _
    rw [IntDigitsOpen.Code.Integer.«digits_eq»]
    simp [IntDigitsOpen.Code.Integer.«digits», hp, rubym, List.lookup, selfVal, evalSelf, selfKey, lit_run h0, lit_run h2,
      hB0, hB2, hx]

end SpinelSem.Specs.IntDigitsOpen
