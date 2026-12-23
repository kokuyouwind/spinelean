import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntBase
import SpinelSem.StringLemmas
import SpinelSem.BuiltinLemmas
import SpinelSem.LogicLemmas
import SpinelSem.WhileBreakLemmas

/-!
# tests/programs/int_base.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntBase.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntBase.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntBase.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntBase

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_base.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntBase.program =
      { stdout := "ff\n-1010\n0\n1y2p0ij32e8e7\n255\n-10\n1295\n1\n0\n-9223372036854775807\n123456789\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 実証: `Integer#to_s(base)` と `String#to_i(base)` の往復（docs/roadmap.md の L0）

`tests/programs/int_base.rb` は、Spinel では C で書かれている `to_s(base)`・`to_i(base)` を spinelean の Ruby で書いたもの。
ここでは、メソッドごとに Lean の仕様（`digitChar`・`digitValue`・`natToS`・`intToS`・`readB`・`readVal`・`strToIB`）を決めて、
Ruby のメソッドを意味論で評価した結果がその仕様どおりであることを示し（`*_call`）、仕様の上で往復を示す（`strToIB_intToS`）。
二つを合わせたものが `roundtrip_call`・`roundtrip_rb`（`str_to_i(int_to_s(n, base), base)` は n）。
`read_digits` の while は `break` で抜けるので、`WhileBreakLemmas.lean` の `whileM_inv_brk_eq` を使う。
-/

/-- 数字の表（`digit_char` の文字列リテラル）。 -/
def digitsTable : List Char := "0123456789abcdefghijklmnopqrstuvwxyz".toList
/-- `digit_char(d)` の仕様。 -/
def digitChar (d : Nat) : Char := digitsTable.getD d 'a'
/-- `digit_value(c)` の仕様（数字でなければ 36）。 -/
def digitValue (c : Char) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 87
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat - 55
  else 36

theorem digitValue_digitChar : ∀ d, d < 36 → digitValue (digitChar d) = d := by decide

theorem digitChar_inj (d e : Nat) (hd : d < 36) (he : e < 36) (h : digitChar d = digitChar e) : d = e := by
  rw [← digitValue_digitChar d hd, ← digitValue_digitChar e he, h]

/-- `nat_to_s(n, base)` の仕様（0 以上の n の base 進表記）。 -/
def natToS (b : Nat) (n : Nat) : List Char :=
  if _h : n < b ∨ b < 2 then [digitChar n] else natToS b (n / b) ++ [digitChar (n % b)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `read_digits` の while の仕様: 値 acc に続けて読む。数字の間の `_` は1つだけ読み飛ばす。 -/
def readB (b : Nat) (acc : Nat) : List Char → Nat
  | c :: r =>
    if digitValue c < b then readB b (acc * b + digitValue c) r
    else if c = '_' then
      match r with
      | d :: _ => if digitValue d < b then readB b acc r else acc
      | [] => acc
    else acc
  | [] => acc

theorem readB_append (b : Nat) (hb : b ≤ 36) : ∀ (xs : List Char) (acc : Nat) (r : List Char),
    (∀ c ∈ xs, digitValue c < b) →
    readB b acc (xs ++ r) = readB b (xs.foldl (fun a c => a * b + digitValue c) acc) r
  | [], acc, r, _ => rfl
  | c :: xs, acc, r, h => by
    simp -implicitDefEqProofs only [List.cons_append, readB, h c (by simp), ite_true, List.foldl_cons]
    exact readB_append b hb xs _ r (fun c hc => h c (by simp [hc]))

theorem natToS_eq (b n : Nat) (hb : 2 ≤ b) :
    natToS b n = if n < b then [digitChar n] else natToS b (n / b) ++ [digitChar (n % b)] := by
  rw [natToS]; by_cases h : n < b <;> simp [h]; omega

theorem natToS_valid (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) : ∀ c ∈ natToS b n, digitValue c < b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · intro c hc; simp at hc; subst hc; rw [digitValue_digitChar n (by omega)]; omega
  · intro c hc
    simp -implicitDefEqProofs only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | hc
    · exact ih (n / b) (Nat.div_lt_self (by omega) (by omega)) c hc
    · subst hc; rw [digitValue_digitChar _ (by have := Nat.mod_lt n (show b > 0 by omega); omega)]
      exact Nat.mod_lt n (by omega)

theorem natToS_foldl (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) :
    (natToS b n).foldl (fun a c => a * b + digitValue c) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · simp [digitValue_digitChar n (by omega)]
  · rw [List.foldl_append, ih (n / b) (Nat.div_lt_self (by omega) (by omega))]
    simp -implicitDefEqProofs only [List.foldl_cons, List.foldl_nil]
    rw [digitValue_digitChar _ (by have := Nat.mod_lt n (show b > 0 by omega); omega)]
    exact Nat.div_add_mod' n b

theorem readB_natToS (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) : readB b 0 (natToS b n) = n := by
  have := readB_append b hb' (natToS b n) 0 [] (natToS_valid b hb hb' n)
  rw [List.append_nil] at this
  rw [this, natToS_foldl b hb hb' n]; rfl

theorem natToS_ne_nil (b n : Nat) (hb : 2 ≤ b) : ∃ c r, natToS b n = c :: r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · exact ⟨_, _, rfl⟩
  · obtain ⟨c, r, h⟩ := ih (n / b) (Nat.div_lt_self (by omega) (by omega))
    exact ⟨c, r ++ [_], by rw [h]; rfl⟩

/-- **`to_s` の結果は先頭に 0 がない**（0 のときの "0" を除く）。 -/
theorem natToS_head (b n : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) : (natToS b n).head? = some '0' → n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · intro h; simp at h
    exact digitChar_inj n 0 (by omega) (by omega) h
  · intro h
    obtain ⟨c, r, hc⟩ := natToS_ne_nil b (n / b) hb
    rw [hc] at h
    have := ih (n / b) (Nat.div_lt_self (by omega) (by omega)) (by rw [hc]; simpa using h)
    have : n < b := by
      have := Nat.div_add_mod n b; rw [‹n / b = 0›] at this; have := Nat.mod_lt n (show b > 0 by omega); omega
    contradiction

/-- int_base.rb のメソッド定義（定義した順）。 -/
def defs : List MethodDef := [IntBase.«digit_char», IntBase.«digit_value», IntBase.«nat_to_s», IntBase.«int_to_s»,
  IntBase.«space?», IntBase.«skip_spaces», IntBase.«read_digits», IntBase.«str_to_i», IntBase.«roundtrip»]

/-- int_base.rb のメソッド表（後に定義したものが先頭）。 -/
def ms : Methods := [IntBase.«roundtrip», IntBase.«str_to_i», IntBase.«read_digits», IntBase.«skip_spaces»,
  IntBase.«space?», IntBase.«int_to_s»,
  IntBase.«nat_to_s», IntBase.«digit_value», IntBase.«digit_char»]

theorem fits_small {m : IntMode} {z : Int} (h0 : -1 ≤ z) (h1 : z ≤ 9223372036854775807) : Fits m z :=
  fits_of_le (by simp [int64Min]; omega) h1

theorem digit_char_call (d : Nat) (hd : d < 36) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "digit_char" [.int d] c st = (.ok (.str (String.singleton (digitChar d))), st) := by
  refine table_call_pure { st with env := [("d", .int d)] } (m := IntBase.«digit_char») rfl rfl ?_ rfl
  rw [IntBase.Code.«digit_char_eq»]
  have hp : IntBase.«digit_char».params = ["d"] := rfl
  have hi := strIndex_of_lt "0123456789abcdefghijklmnopqrstuvwxyz" d (by simpa using hd)
  have hd' : d < digitsTable.length := by simpa [digitsTable] using hd
  simp [rubym, IntBase.Code.«digit_char», hp, hi, digitChar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd']
  rfl

theorem digit_value_call (ch : Char) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "digit_value" [.str (String.singleton ch)] c st = (.ok (.int (digitValue ch)), st) := by
  refine table_call_pure { st with env := Env.set [("c", .str (String.singleton ch))] "o" (.int ch.toNat) }
    (m := IntBase.«digit_value») rfl rfl ?_ rfl
  rw [IntBase.Code.«digit_value_eq»]
  have hp : IntBase.«digit_value».params = ["c"] := rfl
  have hch : ch.toNat < 4294967296 := by show ch.val.toNat < _; exact ch.val.toNat_lt
  have hf : ∀ z : Int, -1 ≤ z → z ≤ 4294967296 → Fits c.mode z := fun z h0 h1 => fits_small h0 (by omega)
  simp [rubym, IntBase.Code.«digit_value», hp, evalSend_ord (s := String.singleton ch) (ch := ch) (cs := []) (by simp),
    lit_run (hf 48 (by omega) (by omega)), lit_run (hf 57 (by omega) (by omega)), lit_run (hf 97 (by omega) (by omega)),
    lit_run (hf 122 (by omega) (by omega)), lit_run (hf 65 (by omega) (by omega)), lit_run (hf 90 (by omega) (by omega)),
    lit_run (hf 87 (by omega) (by omega)), lit_run (hf 55 (by omega) (by omega)), lit_run (hf 36 (by omega) (by omega)),
    andM_run, evalBinOp_ge, evalBinOp_le]
  have hsub : ∀ b : Int, 0 ≤ b → b ≤ 87 → evalBinOp c.mode .sub (.int ch.toNat) (.int b) = .ok (.int (ch.toNat - b)) :=
    fun b h0 h1 => evalBinOp_sub (fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega))
  simp -implicitDefEqProofs only [digitValue, show ((48 : Int) ≤ ch.toNat) = (48 ≤ ch.toNat) from propext (by omega),
    show ((ch.toNat : Int) ≤ 57) = (ch.toNat ≤ 57) from propext (by omega),
    show ((97 : Int) ≤ ch.toNat) = (97 ≤ ch.toNat) from propext (by omega),
    show ((ch.toNat : Int) ≤ 122) = (ch.toNat ≤ 122) from propext (by omega),
    show ((65 : Int) ≤ ch.toNat) = (65 ≤ ch.toNat) from propext (by omega),
    show ((ch.toNat : Int) ≤ 90) = (ch.toNat ≤ 90) from propext (by omega)]
  by_cases h1 : 48 ≤ ch.toNat <;> by_cases h2 : ch.toNat ≤ 57 <;> by_cases h3 : 97 ≤ ch.toNat <;>
    by_cases h4 : ch.toNat ≤ 122 <;> by_cases h5 : 65 ≤ ch.toNat <;> by_cases h6 : ch.toNat ≤ 90 <;>
    simp [h1, h2, h3, h4, h5, h6, liftE, hsub] <;> omega


theorem nat_to_s_call (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) (k : Nat) (hk : n + 2 ≤ k) (c : Ctx)
    (hm : Fits c.mode (n : Int)) (st : St) :
    table ms k "nat_to_s" [.int n, .int b] c st = (.ok (.str (String.ofList (natToS b n))), st) := by
  induction n using Nat.strongRecOn generalizing k st with
  | ind n ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp : IntBase.«nat_to_s».params = ["n", "base"] := rfl
  refine table_call_pure { st with env := [("n", .int n), ("base", .int b)] } (m := IntBase.«nat_to_s») rfl rfl ?_ rfl
  rw [IntBase.Code.«nat_to_s_eq»]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [natToS_eq b n hb]
  by_cases hnb : n < b
  · have : (n : Int) < b := by omega
    simp [rubym, IntBase.Code.«nat_to_s», hp, this, hnb, digit_char_call n (by omega)]
  · have hnb' : ¬ (n : Int) < b := by omega
    have hfit : Fits c.mode ((n / b : Nat) : Int) := by
      rcases hm with h | ⟨_, h⟩
      · exact .inl h
      · have h' : (n : Int) ≤ 9223372036854775807 := h
        exact fits_of_nonneg (Int.natCast_nonneg _) (by have := Nat.div_le_self n b; omega)
    have hlt : n / b < n := Nat.div_lt_self (by omega) (by omega)
    have ih' := ih (n / b) hlt (k + 1) (by omega) hfit { st with env := [("n", .int n), ("base", .int b)] }
    push_cast at ih'
    have hmod : n % b < 36 := by have := Nat.mod_lt n (show b > 0 by omega); omega
    have hdc : ∀ st, table ms (k + 1) "digit_char" [.int ((n : Int) % b)] c st =
        (.ok (.str (String.singleton (digitChar (n % b)))), st) := fun st => by
      have := digit_char_call (n % b) hmod k c st; push_cast at this; exact this
    simp [rubym, IntBase.Code.«nat_to_s», hp, hnb', hnb, evalBinOp_div_nat n b (by omega) hm,
      evalBinOp_mod_nat n b (by omega) (by omega), ih', hdc]


/-- `int_to_s(n, base)` の仕様: 負なら `-` のあとに絶対値の表記。 -/
def intToS (b : Nat) (n : Int) : List Char :=
  if n < 0 then '-' :: natToS b n.natAbs else natToS b n.toNat

theorem int_to_s_call (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int) (k : Nat) (hk : n.natAbs + 3 ≤ k) (c : Ctx)
    (hm : Fits c.mode (n.natAbs : Int)) (st : St) :
    table ms k "int_to_s" [.int n, .int b] c st = (.ok (.str (String.ofList (intToS b n))), st) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp : IntBase.«int_to_s».params = ["n", "base"] := rfl
  refine table_call_pure { st with env := [("n", .int n), ("base", .int b)] } (m := IntBase.«int_to_s») rfl rfl ?_ rfl
  rw [IntBase.Code.«int_to_s_eq»]
  have h0 : Fits c.mode 0 := fits_small (by omega) (by omega)
  by_cases hn : n < 0
  · have hneg : evalNeg c.mode (.int n) = .ok (.int (n.natAbs : Int)) := by
      simp -implicitDefEqProofs only [evalNeg]; rw [show -n = (n.natAbs : Int) by omega]; exact checkArgs_of_fits hm _ _
    have hc := nat_to_s_call b hb hb' n.natAbs k (by omega) c hm { st with env := [("n", .int n), ("base", .int b)] }
    simp [rubym, IntBase.Code.«int_to_s», hp, hn, lit_run h0, neg, hneg, hc, intToS]
  · obtain ⟨n, rfl⟩ : ∃ n' : Nat, n = n' := ⟨n.toNat, by omega⟩
    have hc := nat_to_s_call b hb hb' n k (by simp at hk; omega) c (by simpa using hm)
      { st with env := [("n", .int n), ("base", .int b)] }
    simp [rubym, IntBase.Code.«int_to_s», hp, hn, lit_run h0, hc, intToS]


theorem singleton_eq_iff (ch : Char) (s : String) : (String.singleton ch = s) ↔ ([ch] = s.toList) := by
  constructor
  · intro h; subst h; simp
  · intro h; apply String.ext; simp [h]

theorem space_call (ch : Char) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "space?" [.str (String.singleton ch)] c st = (.ok (.bool (isRubySpace ch)), st) := by
  have hp : IntBase.«space?».params = ["c"] := rfl
  refine table_call_pure { st with env := [("c", .str (String.singleton ch))] } (m := IntBase.«space?») rfl rfl ?_ rfl
  rw [IntBase.Code.«space?_eq»]
  simp [rubym, IntBase.Code.«space?», hp, orM_run, evalBinOp_eq_str, singleton_eq_iff, isRubySpace]
  by_cases h1 : ch = ' ' <;> by_cases h2 : ch = '\t' <;> by_cases h3 : ch = '\n' <;> by_cases h4 : ch = '\x0b' <;>
    by_cases h5 : ch = '\x0c' <;> by_cases h6 : ch = '\r' <;> simp_all


/-- 符号の後ろの数字の並みの値（1文字目が数字でなければ 0）。 -/
def readVal (b : Nat) : List Char → Nat
  | c :: r => if digitValue c < b then readB b 0 (c :: r) else 0
  | [] => 0

/-- `str_to_i(s, base)` の仕様（`String#to_i(base)` の読み方。接頭辞 0x などは読まない）。 -/
def strToIB (b : Nat) (cs : List Char) : Int :=
  let p := splitSign (cs.dropWhile isRubySpace)
  if p.1 then -(readVal b p.2 : Int) else readVal b p.2

theorem readB_ge (b : Nat) (hb : 1 ≤ b) : ∀ (r : List Char) (acc : Nat), acc ≤ readB b acc r
  | [], acc => Nat.le_refl _
  | c :: r, acc => by
    simp -implicitDefEqProofs only [readB]
    split
    · have := readB_ge b hb r (acc * b + digitValue c)
      have : acc ≤ acc * b := Nat.le_mul_of_pos_right acc hb
      omega
    · split
      · split
        · rename_i d r' _
          split
          · exact readB_ge b hb _ acc
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _

theorem skip_spaces_call (s : String) (i0 : Nat) (hi0 : i0 ≤ s.length) (k : Nat) (c : Ctx)
    (hfuel : s.length < c.fuel) (hm : c.mode = .cruby ∨ s.length < 9223372036854775807) (st : St) :
    ∃ j : Nat, j ≤ s.length ∧ s.toList.drop j = (s.toList.drop i0).dropWhile isRubySpace ∧
      table ms (k + 2) "skip_spaces" [.str s, .int i0] c st = (.ok (.int j), st) := by
  let cs := s.toList
  have hcs : cs.length = s.length := String.length_toList
  have hfz : ∀ z : Int, -1 ≤ z → z ≤ s.length + 1 → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_small h0 (by omega)
  have hp : IntBase.«skip_spaces».params = ["s", "i"] := rfl
  suffices h : ∃ j : Nat, j ≤ s.length ∧ s.toList.drop j = (s.toList.drop i0).dropWhile isRubySpace ∧
      ∃ st', IntBase.Code.«skip_spaces» (table ms (k + 1)) c { st with env := [("s", .str s), ("i", .int i0)] } =
        (.ok (.int j), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) by
    obtain ⟨j, hj, hd, st', h, hst⟩ := h
    refine ⟨j, hj, hd, ?_⟩
    refine table_call_pure st' (m := IntBase.«skip_spaces») rfl rfl ?_ (congrArg Prod.fst hst) (congrArg Prod.snd hst)
    rw [IntBase.Code.«skip_spaces_eq»]; exact h
  simp -implicitDefEqProofs only [IntBase.Code.«skip_spaces», RubyM.bind_run]
  generalize hW : whileM _ _ c _ = W
  let D := (cs.drop i0).dropWhile isRubySpace
  let P : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "s" = .str s ∧
    ∃ j : Nat, j ≤ cs.length ∧ t.env.lookup "i" = .int j ∧ (cs.drop j).dropWhile isRubySpace = D
  let Q : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧
    ∃ j : Nat, j ≤ cs.length ∧ t.env.lookup "i" = .int j ∧ cs.drop j = D
  let μ : St → Nat := fun t => match t.env.lookup "i" with
    | .int j => cs.length - j.toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨rfl, by simp [rubym], i0, by omega, by simp [rubym], rfl⟩
  case μ0 => simp [μ, rubym]; omega
  case step =>
    clear hW
    rintro t ⟨hout, hs, j, hjL, hi, hD⟩
    by_cases hj : j < cs.length
    · have hidx := strIndex_of_lt s j hj
      have hsp := space_call cs[j] k c t
      refine ⟨.bool (isRubySpace cs[j]), t, ?_, ?_, ?_⟩
      · simp [rubym, hi, hs, andM_run, hidx, hsp, show (j : Int) < s.length by omega, cs]
      · intro hc
        simp -implicitDefEqProofs only [truthy_bool] at hc
        refine ⟨.int (j + 1), { t with env := t.env.set "i" (.int ((j : Int) + 1)) }, ?_, ?_, ?_⟩
        · simp [rubym, hi, evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega))]
        · refine ⟨hout, by simp [rubym, hs], j + 1, by omega, by simp [rubym], ?_⟩
          rw [← hD, List.drop_eq_getElem_cons hj, List.dropWhile_cons_of_pos hc]
        · simp -implicitDefEqProofs only [μ, hi, Env.lookup_set_self]; omega
      · intro hc
        simp -implicitDefEqProofs only [truthy_bool] at hc
        refine ⟨hout, j, hjL, hi, ?_⟩
        rw [← hD, List.drop_eq_getElem_cons hj, List.dropWhile_cons_of_neg (by simp [hc])]
    · have hjL' : j = cs.length := by omega
      refine ⟨.bool false, t, ?_, by simp, ?_⟩
      · simp [rubym, hi, hs, andM_run, show ¬ (j : Int) < s.length by omega]
      · intro _
        refine ⟨hout, j, hjL, hi, ?_⟩
        rw [← hD, hjL', List.drop_length]; rfl
  obtain ⟨t, rfl, hout, j, hjL, hi, hjD⟩ := hres
  exact ⟨j, by omega, hjD, t, by simp [rubym, hi], hout⟩

theorem readB_cons_valid (b acc : Nat) (ch : Char) (r : List Char) (h : digitValue ch < b) :
    readB b acc (ch :: r) = readB b (acc * b + digitValue ch) r := by simp [readB, h]

theorem digitValue_underscore : digitValue '_' = 36 := by decide

theorem read_digits_call (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (s : String) (i0 : Nat) (hi0 : i0 ≤ s.length)
    (k : Nat) (c : Ctx) (hfuel : s.length < c.fuel)
    (hm : c.mode = .cruby ∨ (readVal b (s.toList.drop i0) ≤ 9223372036854775807 ∧ s.length < 9223372036854775807))
    (st : St) :
    table ms (k + 2) "read_digits" [.str s, .int i0, .int b] c st = (.ok (.int (readVal b (s.toList.drop i0))), st) := by
  let cs := s.toList
  have hcs : cs.length = s.length := String.length_toList
  have hfz : ∀ z : Int, -1 ≤ z → z ≤ s.length + 1 → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | ⟨_, h⟩
    · exact .inl h
    · exact fits_small h0 (by omega)
  have hfR : ∀ z : Int, 0 ≤ z → z ≤ readVal b (cs.drop i0) → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | ⟨h, _⟩
    · exact .inl h
    · have h' : readVal b (cs.drop i0) ≤ 9223372036854775807 := h
      exact fits_small (by omega) (by omega)
  have hp : IntBase.«read_digits».params = ["s", "i", "base"] := rfl
  suffices h : ∃ st', IntBase.Code.«read_digits» (table ms (k + 1)) c
      { st with env := [("s", .str s), ("i", .int i0), ("base", .int b)] } =
        (.ok (.int (readVal b (cs.drop i0))), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) by
    obtain ⟨st', h, hst⟩ := h
    refine table_call_pure st' (m := IntBase.«read_digits») rfl rfl ?_ (congrArg Prod.fst hst) (congrArg Prod.snd hst)
    rw [IntBase.Code.«read_digits_eq»]; exact h
  by_cases hfirst : ∃ h : i0 < cs.length, digitValue cs[i0] < b
  · obtain ⟨hlt, hdv⟩ := hfirst
    have hidx := strIndex_of_lt s i0 hlt
    have hR : readVal b (cs.drop i0) = readB b 0 (cs.drop i0) := by
      rw [List.drop_eq_getElem_cons hlt]; simp [readVal, hdv]
    simp [IntBase.Code.«read_digits», rubym, lit_run (hfz 0 (by omega) (by omega)), andM_run,
      show (i0 : Int) < s.length by omega, hidx, digit_value_call]
    generalize hW : whileM _ _ c _ = W
    let R := readB b 0 (cs.drop i0)
    let Com : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "s" = .str s ∧
      t.env.lookup "base" = .int b
    let P : St → Prop := fun t => Com t ∧ ∃ j v : Nat, j ≤ cs.length ∧ t.env.lookup "i" = .int j ∧
      t.env.lookup "v" = .int v ∧ readB b v (cs.drop j) = R
    let Q : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "v" = .int R
    let μ : St → Nat := fun t => match t.env.lookup "i" with
      | .int j => cs.length - j.toNat
      | _ => 0
    have hres := whileM_inv_brk_eq hW P Q μ ?step ?p0 ?μ0
    case p0 => exact ⟨⟨rfl, by simp [rubym], by simp [rubym]⟩, i0, 0, by omega, by simp [rubym], by simp [rubym], rfl⟩
    case μ0 => simp [μ, rubym]; omega
    case step =>
      clear hW
      rintro t ⟨⟨hout, hs, hbase⟩, j, v, hjL, hi, hv, hRv⟩
      by_cases hj : j < cs.length
      · refine ⟨.bool true, t, by simp [rubym, hi, hs, show (j : Int) < s.length by omega], fun _ => ?_, by simp⟩
        have hidx := strIndex_of_lt s j hj
        have hdrop := List.drop_eq_getElem_cons hj
        have hRge : v ≤ R := hRv ▸ readB_ge b (by omega) _ v
        by_cases hd : digitValue cs[j] < b
        · left
          have hstep : readB b (v * b + digitValue cs[j]) (cs.drop (j + 1)) = R := by
            rw [← hRv, hdrop, readB_cons_valid b v _ _ hd]
          have hge := readB_ge b (by omega) (cs.drop (j + 1)) (v * b + digitValue cs[j])
          have hvb : v ≤ v * b := Nat.le_mul_of_pos_right v (by omega)
          refine ⟨.int ((j : Int) + 1), { t with env := ((t.env.set "d" (.int (digitValue cs[j]))).set "v"
            (.int ((v : Int) * b + digitValue cs[j]))).set "i" (.int ((j : Int) + 1)) }, ?_, ⟨⟨hout, ?_, ?_⟩, j + 1, v * b + digitValue cs[j], by omega, ?_, ?_, hstep⟩, ?_⟩
          · simp [rubym, hi, hs, hv, hbase, hidx, digit_value_call, hd,
              evalBinOp_mul (hfR ((v : Int) * b) (Int.mul_nonneg (by omega) (by omega)) (by rw [hR]; push_cast; omega)),
              evalBinOp_add (hfR ((v : Int) * b + digitValue cs[j]) (by have := Int.mul_nonneg (show (0:Int) ≤ v by omega) (show (0:Int) ≤ b by omega); omega) (by rw [hR]; push_cast; omega)),
              evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)), cs]
          · simp [rubym, hs]
          · simp [rubym, hbase]
          · simp [rubym]
          · simp [rubym]
          · simp -implicitDefEqProofs only [μ, hi, Env.lookup_set_self]; omega
        · have hdu : ∀ st, table ms (k + 1) "digit_value" [.str "_"] c st = (.ok (.int 36), st) := fun st => by
            have := digit_value_call '_' k c st
            rw [digitValue_underscore] at this
            exact this
          by_cases hu : cs[j] = '_' ∧ j + 1 < cs.length ∧ ∃ h : j + 1 < cs.length, digitValue cs[j + 1] < b
          · obtain ⟨hu, hj1, _h, hd1⟩ := hu
            have hidx1 := strIndex_of_lt s (j + 1) hj1
            push_cast at hidx1
            left
            refine ⟨.int ((j : Int) + 1), { t with env := (t.env.set "d" (.int (digitValue cs[j]))).set "i" (.int ((j : Int) + 1)) },
              ?_, ⟨⟨hout, ?_, ?_⟩, j + 1, v, by omega, ?_, ?_, ?_⟩, ?_⟩
            · simp [rubym, hi, hs, hbase, hidx, hidx1, digit_value_call, hdu, andM_run, evalBinOp_eq_str,
                hu, evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)),
                show (j : Int) + 1 < s.length by omega, hd1, cs, show ¬ (36 : Int) < b by omega, digitValue_underscore]
            · simp [rubym, hs]
            · simp [rubym, hbase]
            · simp [rubym]
            · simp [rubym, hv]
            · rw [← hRv, hdrop, hu, List.drop_eq_getElem_cons hj1]
              simp [readB, digitValue_underscore, hd1, show ¬ 36 < b by omega]
            · simp -implicitDefEqProofs only [μ, hi, Env.lookup_set_self]; omega
          · right
            have hQ : readB b v (cs.drop j) = v := by
              rw [hdrop]
              simp -implicitDefEqProofs only [readB, hd, ite_false]
              by_cases hu0 : cs[j] = '_'
              · simp -implicitDefEqProofs only [hu0, ite_true]
                by_cases hj1 : j + 1 < cs.length
                · rw [List.drop_eq_getElem_cons hj1]
                  simp only
                  have : ¬ digitValue cs[j + 1] < b := fun h => hu ⟨hu0, hj1, hj1, h⟩
                  simp [this]
                · rw [List.drop_eq_nil_of_le (by omega)]
              · simp [hu0]
            refine ⟨.nil, { t with env := t.env.set "d" (.int (digitValue cs[j])) }, ?_, hout, ?_⟩
            · by_cases hu0 : cs[j] = '_'
              · by_cases hj1 : j + 1 < cs.length
                · have hidx1 := strIndex_of_lt s (j + 1) hj1
                  push_cast at hidx1
                  have hd1 : ¬ digitValue cs[j + 1] < b := fun h => hu ⟨hu0, hj1, hj1, h⟩
                  have hd1' : ¬ (digitValue cs[j + 1] : Int) < b := by omega
                  simp [rubym, hi, hs, hbase, hidx, hidx1, digit_value_call, hdu, andM_run, evalBinOp_eq_str,
                    hu0, evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)),
                    show (j : Int) + 1 < s.length by omega, hd1', cs, show ¬ (36 : Int) < b by omega,
                    digitValue_underscore, breakM, RubyM.throw]
                · simp [rubym, hi, hs, hbase, hidx, hdu, andM_run, evalBinOp_eq_str,
                    hu0, evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)),
                    show ¬ (j : Int) + 1 < s.length by omega, cs, show ¬ (36 : Int) < b by omega,
                    digitValue_underscore, breakM, RubyM.throw]
              · simp [rubym, hi, hs, hbase, hidx, digit_value_call, hd, andM_run, evalBinOp_eq_str,
                  singleton_eq_iff, hu0, cs, breakM, RubyM.throw]
            · simp [rubym]; rw [hv, ← hRv, hQ]
      · refine ⟨.bool false, t, by simp [rubym, hi, hs, show ¬ (j : Int) < s.length by omega], by simp, fun _ => ?_⟩
        have : j = cs.length := by omega
        subst this
        refine ⟨hout, ?_⟩
        rw [hv, ← hRv, List.drop_length]; rfl
    obtain ⟨w, t, rfl, hout, hv⟩ := hres
    exact ⟨t, by simp [rubym, hv, hR, show digitValue s.toList[i0] < b from hdv]; rfl, by simpa using hout⟩
  · have hR0 : readVal b (cs.drop i0) = 0 := by
      by_cases hlt : i0 < cs.length
      · rw [List.drop_eq_getElem_cons hlt]
        have : ¬ digitValue cs[i0] < b := fun h => hfirst ⟨hlt, h⟩
        simp [readVal, this]
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
    rw [hR0]
    by_cases hlt : i0 < cs.length
    · have hidx := strIndex_of_lt s i0 hlt
      have : ¬ (digitValue cs[i0] : Int) < b := fun h => hfirst ⟨hlt, by omega⟩
      exact ⟨{ st with env := Env.set [("s", .str s), ("i", .int i0), ("base", .int b)] "v" (.int 0) },
        by simp [IntBase.Code.«read_digits», rubym, lit_run (hfz 0 (by omega) (by omega)), andM_run,
        show (i0 : Int) < s.length by omega, hidx, digit_value_call, this, cs], rfl⟩
    · exact ⟨{ st with env := Env.set [("s", .str s), ("i", .int i0), ("base", .int b)] "v" (.int 0) },
        by simp [IntBase.Code.«read_digits», rubym, lit_run (hfz 0 (by omega) (by omega)), andM_run,
        show ¬ (i0 : Int) < s.length by omega], rfl⟩

theorem splitSign_of_ne (ch : Char) (r : List Char) (h1 : ch ≠ '-') (h2 : ch ≠ '+') :
    splitSign (ch :: r) = (false, ch :: r) := by
  unfold splitSign; split <;> simp_all

theorem ex_ok {x : Outcome Value} {v : Value} {st : St} (h : x.1 = .ok v) (h2 : (x.2.out, x.2.heap) = (st.out, st.heap)) :
    ∃ st', x = (.ok v, st') ∧ (st'.out, st'.heap) = (st.out, st.heap) :=
  ⟨x.2, by rcases x with ⟨a, b⟩; simp only at h; rw [h], h2⟩

theorem str_to_i_call (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (s : String) (k : Nat) (c : Ctx)
    (hfuel : s.length < c.fuel)
    (hm : c.mode = .cruby ∨ (readVal b (splitSign (s.toList.dropWhile isRubySpace)).2 ≤ 9223372036854775807 ∧
      s.length < 9223372036854775807)) (st : St) :
    table ms (k + 3) "str_to_i" [.str s, .int b] c st = (.ok (.int (strToIB b s.toList)), st) := by
  let cs := s.toList
  have hcs : cs.length = s.length := String.length_toList
  have hmL : c.mode = .cruby ∨ s.length < 9223372036854775807 := by
    rcases hm with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  have hfz : ∀ z : Int, -1 ≤ z → z ≤ s.length + 1 → Fits c.mode z := fun z h0 h1 => by
    rcases hmL with h | h
    · exact .inl h
    · exact fits_small h0 (by omega)
  have hp : IntBase.«str_to_i».params = ["s", "base"] := rfl
  obtain ⟨j, hjL, hjD, hsk⟩ := skip_spaces_call s 0 (by omega) k c hfuel hmL
    { st with env := [("s", .str s), ("base", .int b)] }
  have hrd : ∀ i : Nat, i ≤ s.length → cs.drop i = (splitSign (cs.dropWhile isRubySpace)).2 → ∀ st',
      table ms (k + 2) "read_digits" [.str s, .int i, .int b] c st' = (.ok (.int (readVal b (cs.drop i))), st') :=
    fun i hi hd st' => read_digits_call b hb hb' s i hi k c hfuel (by rw [hd]; exact hm) st'
  rw [List.drop_zero] at hjD
  simp -implicitDefEqProofs only [Int.natCast_zero] at hsk
  let sp := splitSign (cs.dropWhile isRubySpace)
  have hneg : ∀ v : Nat, v ≤ readVal b sp.2 → evalNeg c.mode (.int (v : Int)) = .ok (.int (-(v : Int))) := by
    intro v hv
    simp -implicitDefEqProofs only [evalNeg]
    apply checkArgs_of_fits
    rcases hm with h | ⟨h, _⟩
    · exact .inl h
    · have h' : readVal b sp.2 ≤ 9223372036854775807 := h
      exact fits_of_le (by simp -implicitDefEqProofs only [int64Min]; omega) (by simp -implicitDefEqProofs only [int64Max]; omega)
  suffices h : ∃ st', IntBase.Code.«str_to_i» (table ms (k + 2)) c { st with env := [("s", .str s), ("base", .int b)] } =
      (.ok (.int (strToIB b cs)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) by
    obtain ⟨st', h, hst⟩ := h
    refine table_call_pure st' (m := IntBase.«str_to_i») rfl rfl ?_ (congrArg Prod.fst hst) (congrArg Prod.snd hst)
    rw [IntBase.Code.«str_to_i_eq»]; exact h
  have h0 : Fits c.mode 0 := fits_small (by omega) (by omega)
  by_cases hj : j < cs.length
  · have hidx := strIndex_of_lt s j hj
    have hdrop := List.drop_eq_getElem_cons hj
    by_cases hmi : cs[j] = '-'
    · have hsp : sp = (true, cs.drop (j + 1)) := by
        show splitSign _ = _
        rw [← hjD, hdrop, hmi]; rfl
      have hr := hrd (j + 1) (by omega) (by rw [show cs.dropWhile isRubySpace = _ from rfl]; exact (congrArg Prod.snd hsp).symm)
      push_cast at hr
      have hmi' : s.toList[j] = '-' := hmi
      have hv : readVal b (cs.drop (j + 1)) ≤ readVal b sp.2 := by rw [hsp]; exact Nat.le_refl _
      have hval : strToIB b cs = -(readVal b (cs.drop (j + 1)) : Int) := by
        show (if sp.1 then -(readVal b sp.2 : Int) else readVal b sp.2) = _
        rw [hsp]; rfl
      refine ex_ok ?_ ?_ <;>
        simp [IntBase.Code.«str_to_i», rubym, lit_run h0, hsk, andM_run, orM_run, show (j : Int) < s.length by omega,
          hidx, evalBinOp_eq_str, hmi', evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)),
          hr, neg, hneg _ hv, hval]
    by_cases hpl : cs[j] = '+'
    · have hsp : sp = (false, cs.drop (j + 1)) := by
        show splitSign _ = _
        rw [← hjD, hdrop, hpl]; rfl
      have hr := hrd (j + 1) (by omega) (by rw [show cs.dropWhile isRubySpace = _ from rfl]; exact (congrArg Prod.snd hsp).symm)
      push_cast at hr
      have hpl' : s.toList[j] = '+' := hpl
      have hval : strToIB b cs = (readVal b (cs.drop (j + 1)) : Int) := by
        show (if sp.1 then -(readVal b sp.2 : Int) else readVal b sp.2) = _
        rw [hsp]; rfl
      refine ex_ok ?_ ?_ <;>
        simp [IntBase.Code.«str_to_i», rubym, lit_run h0, hsk, andM_run, orM_run, show (j : Int) < s.length by omega,
          hidx, evalBinOp_eq_str, hpl', evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)),
          hr, hval]
    · have hsp : sp = (false, cs.drop j) := by
        show splitSign _ = _
        rw [← hjD, hdrop, splitSign_of_ne _ _ hmi hpl]
      have hr := hrd j (by omega) (by rw [show cs.dropWhile isRubySpace = _ from rfl]; exact (congrArg Prod.snd hsp).symm)
      have hmi' : ¬ s.toList[j] = '-' := hmi
      have hpl' : ¬ s.toList[j] = '+' := hpl
      have hval : strToIB b cs = (readVal b (cs.drop j) : Int) := by
        show (if sp.1 then -(readVal b sp.2 : Int) else readVal b sp.2) = _
        rw [hsp]; rfl
      refine ex_ok ?_ ?_ <;>
        simp [IntBase.Code.«str_to_i», rubym, lit_run h0, hsk, andM_run, orM_run, show (j : Int) < s.length by omega,
          hidx, evalBinOp_eq_str, singleton_eq_iff, hmi', hpl', hr, hval]
  · have hjL' : j = cs.length := by omega
    have hsp : sp = (false, cs.drop j) := by
      show splitSign _ = _
      rw [← hjD, hjL', List.drop_length]; rfl
    have hr := hrd j (by omega) (by rw [show cs.dropWhile isRubySpace = _ from rfl]; exact (congrArg Prod.snd hsp).symm)
    have hval : strToIB b cs = (readVal b (cs.drop j) : Int) := by
      show (if sp.1 then -(readVal b sp.2 : Int) else readVal b sp.2) = _
      rw [hsp]; rfl
    refine ex_ok ?_ ?_ <;>
      simp [IntBase.Code.«str_to_i», rubym, lit_run h0, hsk, andM_run, orM_run, show ¬ (j : Int) < s.length by omega,
        hr, hval]

/-! ### 往復（純粋な Lean の部分） -/

theorem digitValue_of_space (ch : Char) (h : isRubySpace ch = true) : digitValue ch = 36 := by
  simp -implicitDefEqProofs only [isRubySpace, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h <;> subst h <;> decide

theorem readVal_natToS (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) : readVal b (natToS b n) = n := by
  obtain ⟨ch, r, h⟩ := natToS_ne_nil b n hb
  have hv : digitValue ch < b := natToS_valid b hb hb' n ch (by rw [h]; simp)
  have := readB_natToS b hb hb' n
  rw [h] at this; rw [h]; simp [readVal, hv, this]

theorem natToS_head_ok (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (m : Nat) :
    ∃ ch r, natToS b m = ch :: r ∧ isRubySpace ch = false ∧ ch ≠ '-' ∧ ch ≠ '+' := by
  obtain ⟨ch, r, h⟩ := natToS_ne_nil b m hb
  have hv : digitValue ch < b := natToS_valid b hb hb' m ch (by rw [h]; simp)
  refine ⟨ch, r, h, ?_, ?_, ?_⟩
  · cases hs : isRubySpace ch
    · rfl
    · have := digitValue_of_space ch hs; omega
  · rintro rfl; have : digitValue '-' = 36 := by decide
    omega
  · rintro rfl; have : digitValue '+' = 36 := by decide
    omega

/-- `intToS` の結果を読むと、符号は `n < 0`、符号の後ろの数字の並びの値は `n` の絶対値。 -/
theorem splitSign_intToS (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int) :
    splitSign ((intToS b n).dropWhile isRubySpace) = (decide (n < 0), natToS b n.natAbs) := by
  by_cases hn : n < 0
  · simp [intToS, hn, isRubySpace, splitSign]
  · simp -implicitDefEqProofs only [intToS, hn, ite_false, decide_false]
    obtain ⟨ch, r, h, hs, h1, h2⟩ := natToS_head_ok b hb hb' n.toNat
    rw [h, List.dropWhile_cons_of_neg (by simp [hs]), splitSign_of_ne ch r h1 h2, ← h]
    congr 2; omega

/-- **往復（Lean の仕様の上で）**: 2 ≤ b ≤ 36 なら、`intToS` で文字列にして `strToIB` で読むと元の整数に戻る。 -/
theorem strToIB_intToS (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int) : strToIB b (intToS b n) = n := by
  show (if (splitSign _).1 then _ else _) = n
  rw [splitSign_intToS b hb hb', readVal_natToS b hb hb']
  by_cases hn : n < 0 <;> simp [hn] <;> omega

theorem natToS_length_le (b : Nat) (hb : 2 ≤ b) (n : Nat) : (natToS b n).length ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · simp
  · have := ih (n / b) (Nat.div_lt_self (by omega) (by omega))
    have : n / b ≤ n / 2 := Nat.div_le_div_left hb (by omega)
    have : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    simp; omega

theorem natToS_length_pow (b : Nat) (hb : 2 ≤ b) : ∀ (m n : Nat), n < 2 ^ m → (natToS b n).length ≤ m + 1 := by
  intro m
  induction m with
  | zero => intro n h; have := natToS_length_le b hb n; simp at h; omega
  | succ m ih =>
    intro n h
    rw [natToS_eq b n hb]
    split
    · simp
    · have h1 : n / b ≤ n / 2 := Nat.div_le_div_left hb (by omega)
      have h2 : n / 2 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
      have := ih (n / b) (by omega)
      simp; omega

theorem intToS_length (b : Nat) (hb : 2 ≤ b) (n : Int) : (intToS b n).length ≤ n.natAbs + 2 := by
  have := natToS_length_le b hb n.natAbs
  by_cases hn : n < 0
  · simp [intToS, hn]; omega
  · simp -implicitDefEqProofs only [intToS, hn, ite_false]; rw [show n.toNat = n.natAbs by omega]; omega

theorem intToS_length_int64 (b : Nat) (hb : 2 ≤ b) (n : Int) (h : n.natAbs ≤ 9223372036854775807) :
    (intToS b n).length ≤ 65 := by
  have := natToS_length_pow b hb 63 n.natAbs (by simp; omega)
  by_cases hn : n < 0
  · simp [intToS, hn]; omega
  · simp -implicitDefEqProofs only [intToS, hn, ite_false]; rw [show n.toNat = n.natAbs by omega]; omega

/-! ### 往復（Ruby のメソッド） -/

/-- `roundtrip(n, base)`（`str_to_i(int_to_s(n, base), base)`）の呼び出しは n を返し、状態を変えない
（2 ≤ base ≤ 36。Spinel モードでは n の絶対値が int64 に収まる）。 -/
theorem roundtrip_call (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int) (k : Nat) (hk : n.natAbs + 4 ≤ k) (c : Ctx)
    (hfuel : n.natAbs + 2 < c.fuel) (hm : c.mode = .cruby ∨ n.natAbs ≤ 9223372036854775807) (st : St) :
    table ms (k + 1) "roundtrip" [.int n, .int b] c st = (.ok (.int n), st) := by
  have hp : IntBase.«roundtrip».params = ["n", "base"] := rfl
  refine table_call_pure { st with env := [("n", .int n), ("base", .int b)] } (m := IntBase.«roundtrip») rfl rfl ?_ rfl
  rw [IntBase.Code.«roundtrip_eq»]
  have hfit : Fits c.mode (n.natAbs : Int) := by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by omega)
  have hi := int_to_s_call b hb hb' n k (by omega) c hfit { st with env := [("n", .int n), ("base", .int b)] }
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  have hlen : (String.ofList (intToS b n)).length = (intToS b n).length := by simp
  have hs := str_to_i_call b hb hb' (String.ofList (intToS b n)) k' c (by rw [hlen]; have := intToS_length b hb n; omega)
    (by
      rw [String.toList_ofList, splitSign_intToS b hb hb', readVal_natToS b hb hb', hlen]
      rcases hm with h | h
      · exact .inl h
      · have := intToS_length_int64 b hb n h; exact .inr ⟨h, by omega⟩)
    { st with env := [("n", .int n), ("base", .int b)] }
  rw [String.toList_ofList, strToIB_intToS b hb hb'] at hs
  simp [rubym, IntBase.Code.«roundtrip», hp, hi, hs]


/-- **`to_s` の結果は base の数字だけ**: 各文字は base 未満の数字（`digitChar d`、d < b）。 -/
theorem natToS_digits (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Nat) :
    ∀ ch ∈ natToS b n, ∃ d, d < b ∧ ch = digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [natToS_eq b n hb]
  split
  · intro ch hc; simp at hc; exact ⟨n, by omega, hc⟩
  · intro ch hc
    simp -implicitDefEqProofs only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | hc
    · exact ih (n / b) (Nat.div_lt_self (by omega) (by omega)) ch hc
    · exact ⟨n % b, Nat.mod_lt n (by omega), hc⟩

/-- **int_base.rb の `roundtrip(n, base)`（`str_to_i(int_to_s(n, base), base)`）は n を出力する**
（2 ≤ base ≤ 36。CRuby モードではどんな n でも、Spinel モードでは n の絶対値が int64 に収まるとき）。 -/
theorem roundtrip_rb (m : IntMode) (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int)
    (hm : m = .cruby ∨ n.natAbs ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgram defs [("roundtrip", [n, (b : Int)])]) =
        { stdout := toString n ++ "\n", error := none } := by
  have h := callsProgram_correct m defs [("roundtrip", [n, (b : Int)])] [.int n]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx
      rcases hx with rfl | rfl
      · rcases hm with h | h
        · exact .inl h
        · exact fits_of_le (by simp -implicitDefEqProofs only [int64Min]; omega) (by simp -implicitDefEqProofs only [int64Max]; omega)
      · exact fits_of_nonneg (by omega) (by omega))
    ⟨n.natAbs + 5, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact roundtrip_call b hb hb' n k' (by omega) _ (by simp; omega) hm st) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [expectedLines]

/-- **int_base.rb の `int_to_s(n, base)` は、Lean の仕様 `intToS` の文字列を出力する**
（その文字列は base の数字だけで先頭に 0 がなく、`strToIB` で読むと n に戻る。`natToS_digits`・`natToS_head`・`strToIB_intToS`）。 -/
theorem int_to_s_rb (m : IntMode) (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (n : Int)
    (hm : m = .cruby ∨ n.natAbs ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgram defs [("int_to_s", [n, (b : Int)])]) =
        expectedLines [.str (String.ofList (intToS b n))] := by
  have hfit : Fits m (n.natAbs : Int) := by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by omega)
  exact callsProgram_correct m defs [("int_to_s", [n, (b : Int)])] [.str (String.ofList (intToS b n))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx
      rcases hx with rfl | rfl
      · rcases hm with h | h
        · exact .inl h
        · exact fits_of_le (by simp -implicitDefEqProofs only [int64Min]; omega) (by simp -implicitDefEqProofs only [int64Max]; omega)
      · exact fits_of_nonneg (by omega) (by omega))
    ⟨n.natAbs + 3, fun k hk => .cons (fun st => int_to_s_call b hb hb' n k hk _ hfit st) .nil⟩

/-- **int_base.rb の `str_to_i(s, base)` は、Lean の仕様 `strToIB` の整数を出力する**
（s は ASCII の文字列。Spinel モードでは読んだ値と s の長さが int64 に収まる）。 -/
theorem str_to_i_rb (m : IntMode) (b : Nat) (hb : 2 ≤ b) (hb' : b ≤ 36) (s : String) (hs : isAscii s = true)
    (hm : m = .cruby ∨ (readVal b (splitSign (s.toList.dropWhile isRubySpace)).2 ≤ 9223372036854775807 ∧
      s.length < 9223372036854775807)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE defs [("str_to_i", [.str s, .int b])]) =
        { stdout := toString (strToIB b s.toList) ++ "\n", error := none } := by
  have h := callsProgramE_correct m defs [("str_to_i", [.str s, .int b])] [.int (strToIB b s.toList)]
    ⟨s.length + 4, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      refine .cons ⟨[.str s, .int b], fun call st => ?_, fun st => str_to_i_call b hb hb' s k' _ (by simp; omega) hm st⟩ .nil
      simp [denoteArgs_cons, denoteArgs_nil, denote_str, evalStr_of_ascii hs, liftE, denote_int,
        evalLit_of_fits (fits_of_nonneg (m := m) (n := (b : Int)) (by omega) (by omega))]⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [expectedLines]

/-! ### 10進の `str_to_i` と、意味論の組み込みの `String#to_i` -/

/-- `Char.isDigit` を文字コードで言い換える。 -/
theorem isDigit_iff (ch : Char) : ch.isDigit = true ↔ 48 ≤ ch.toNat ∧ ch.toNat ≤ 57 := by
  simp -implicitDefEqProofs only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
  rfl

theorem digitValue_lt_ten (ch : Char) : digitValue ch < 10 ↔ ch.isDigit = true := by
  rw [isDigit_iff]; unfold digitValue
  by_cases h1 : 48 ≤ ch.toNat ∧ ch.toNat ≤ 57
  · simp -implicitDefEqProofs only [h1, and_self, ite_true, iff_true]; omega
  · simp -implicitDefEqProofs only [h1, ite_false, iff_false]
    by_cases h2 : 97 ≤ ch.toNat ∧ ch.toNat ≤ 122
    · simp -implicitDefEqProofs only [h2, and_self, ite_true]; omega
    · simp -implicitDefEqProofs only [h2, ite_false]
      by_cases h3 : 65 ≤ ch.toNat ∧ ch.toNat ≤ 90
      · simp -implicitDefEqProofs only [h3, and_self, ite_true]; omega
      · simp -implicitDefEqProofs only [h3, ite_false]; omega

theorem digitValue_eq_digitVal (ch : Char) (h : ch.isDigit = true) : digitValue ch = digitVal ch := by
  have := (isDigit_iff ch).1 h
  simp [digitValue, digitVal, this]

theorem readB_ten (acc : Nat) : ∀ cs : List Char, readB 10 acc cs = readDec acc cs
  | [] => rfl
  | ch :: r => by
    rw [readB.eq_def, readDec.eq_def]; dsimp only
    by_cases hd : ch.isDigit = true
    · have h10 := (digitValue_lt_ten ch).2 hd
      simp -implicitDefEqProofs only [h10, ↓reduceIte]
      simp -implicitDefEqProofs only [hd, ↓reduceIte, digitValue_eq_digitVal ch hd]
      exact readB_ten _ r
    · have h10 : ¬ digitValue ch < 10 := fun h => hd ((digitValue_lt_ten ch).1 h)
      simp -implicitDefEqProofs only [h10, hd, ↓reduceIte, Bool.false_eq_true]
      by_cases hu : ch = '_'
      · simp -implicitDefEqProofs only [hu, ↓reduceIte]
        cases r with
        | nil => rfl
        | cons d r' =>
          by_cases hd' : d.isDigit = true
          · have h10' := (digitValue_lt_ten d).2 hd'
            simp -implicitDefEqProofs only [h10', hd', ↓reduceIte]
            rw [readB_ten acc (d :: r'), readDec.eq_def]; dsimp only
            simp -implicitDefEqProofs only [hd', ↓reduceIte]
          · have h10' : ¬ digitValue d < 10 := fun h => hd' ((digitValue_lt_ten d).1 h)
            simp -implicitDefEqProofs only [h10', hd', ↓reduceIte, Bool.false_eq_true]
      · simp -implicitDefEqProofs only [hu, ↓reduceIte]

theorem readVal_ten (cs : List Char) : readVal 10 cs = readDigits cs := by
  cases cs with
  | nil => rfl
  | cons ch r =>
    by_cases hd : ch.isDigit = true
    · have := (digitValue_lt_ten ch).2 hd
      have h' : digitVal ch < 10 := digitValue_eq_digitVal ch hd ▸ this
      simp [readVal, readDigits, h', hd, readB, readB_ten, digitValue_eq_digitVal ch hd]
    · have : ¬ digitValue ch < 10 := fun h => hd ((digitValue_lt_ten ch).1 h)
      simp [readVal, readDigits, this, hd]

/-- **10進では、Ruby で書いた `str_to_i(s, 10)` の仕様は、意味論の組み込みの `String#to_i` と同じ値**
（CRuby モード。`0d` の接頭辞のある文字列は、組み込みが読み飛ばし、`str_to_i` は読まないので除く）。 -/
theorem strToIB_ten (s : String) (h0d : has0dPrefix (splitSign (s.toList.dropWhile isRubySpace)).2 = false) :
    strToI .cruby s = .ok (.int (strToIB 10 s.toList)) := by
  simp -implicitDefEqProofs only [strToI, h0d, Bool.false_eq_true, ite_false, strToIB, readVal_ten]

end SpinelSem.Specs.IntBase
