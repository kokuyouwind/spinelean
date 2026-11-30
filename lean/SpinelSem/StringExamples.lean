import SpinelSem.StringLemmas
import SpinelSem.FromRuby.FizzBuzz
import SpinelSem.FromRuby.DigitsStr
import SpinelSem.FromRuby.Palindrome

/-!
# BalasRuby 段階2: String を使う Ruby のプログラムの定理

`tests/programs/fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb` を Ruby のまま書き、仕様をここで証明する。
流れは段階1（`BalasExamples.lean`）と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
計算には simp の集合 `rubym`（`SimpAttr.lean`）を使う。
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem.Balas

open SpinelSem.FromRuby

/-! ## FizzBuzz -/

/-- FizzBuzz の仕様: i 行目に出すべき文字列。 -/
def fizzSpec (i : Nat) : String :=
  if i % 15 = 0 then "FizzBuzz"
  else if i % 3 = 0 then "Fizz"
  else if i % 5 = 0 then "Buzz"
  else toString i

/-- 1 から n までの FizzBuzz の行。 -/
def fizzLines (n : Nat) : List String := (List.range n).map fun j => fizzSpec (j + 1)

theorem fizzLines_succ (n : Nat) : fizzLines (n + 1) = fizzLines n ++ [fizzSpec (n + 1)] := by
  simp [fizzLines, List.range_succ]

/-- fizzbuzz.rb のメソッド表（後に定義したものが先頭）。 -/
def fizzMethods : Methods := [FizzBuzz.«fizzbuzz_upto», FizzBuzz.«fizzbuzz»]

theorem putsLine_fizzSpec (i : Nat) : (Value.str (fizzSpec i)).putsLine = fizzSpec i := by
  unfold fizzSpec
  by_cases h15 : i % 15 = 0
  · simp [h15, Value.putsLine]
  · by_cases h3 : i % 3 = 0
    · simp [h15, h3, Value.putsLine]
    · by_cases h5 : i % 5 = 0
      · simp [h15, h3, h5, Value.putsLine]
      · simp only [h15, h3, h5, ite_false]
        exact putsLine_toString_nat i

/-- `fizzbuzz(i)` の呼び出しは `fizzSpec i` を返し、状態を変えない（どちらのモードでも、どんな i でも）。 -/
theorem fizzbuzz_call (i k : Nat) (c : Ctx) (st : St) :
    table fizzMethods (k + 1) "fizzbuzz" [.int i] c st = (.ok (.str (fizzSpec i)), st) := by
  refine table_call_pure { st with env := [("i", .int i)] } (m := FizzBuzz.«fizzbuzz») rfl rfl ?_ rfl
  rw [FizzBuzz.Code.«fizzbuzz_eq»]
  unfold fizzSpec
  by_cases h15 : i % 15 = 0
  · have : (i : Int) % 15 = 0 := by omega
    simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, this]
  · have h15' : ¬ (i : Int) % 15 = 0 := by omega
    by_cases h3 : i % 3 = 0
    · have : (i : Int) % 3 = 0 := by omega
      simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, this]
    · have h3' : ¬ (i : Int) % 3 = 0 := by omega
      by_cases h5 : i % 5 = 0
      · have : (i : Int) % 5 = 0 := by omega
        simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, h3', h5, this]
      · have h5' : ¬ (i : Int) % 5 = 0 := by omega
        simp [rubym, FizzBuzz.Code.«fizzbuzz», FizzBuzz.«fizzbuzz», h15, h15', h3, h3', h5, h5']

/-- `fizzbuzz_upto(n)` の本体は、1 から n までの FizzBuzz の行を出力して nil を返す。
Spinel モードでは `i + 1` が int64 に収まるよう n + 1 ≤ int64Max。while の上限は n より大きいこと。 -/
theorem fizzbuzz_upto_body (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n + 1 ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (st : St) :
    ∃ st', FizzBuzz.Code.«fizzbuzz_upto» (table fizzMethods (k + 1)) c { st with env := [("n", .int n)] } =
      (.ok .nil, st') ∧ (st'.out, st'.heap) = ((fizzLines n).reverse ++ st.out, st.heap) := by
  simp only [FizzBuzz.Code.«fizzbuzz_upto», RubyM.bind_run, bindO_ok, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1), assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ x : Nat, 1 ≤ x ∧ x ≤ n + 1 ∧ s.env.lookup "i" = .int x ∧
      s.env.lookup "n" = .int n ∧ (s.out, s.heap) = ((fizzLines (x - 1)).reverse ++ st.out, st.heap)
  let Q : St → Prop := fun s => (s.out, s.heap) = ((fizzLines n).reverse ++ st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) + 1 - x).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨1, Nat.le_refl _, by omega, by simp [rubym], by simp [rubym], by simp [fizzLines]⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨x, hx1, hxn, hi, hn, hout⟩
    refine ⟨.bool (decide ((x : Int) ≤ n)), s, by simp [rubym, hi, hn], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hxn' : x ≤ n := by exact_mod_cast hc
      have hadd : Fits c.mode ((x : Int) + 1) :=
        fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      refine ⟨.int ((x : Int) + 1),
        { s with env := s.env.set "i" (.int ((x : Int) + 1)), out := fizzSpec x :: s.out }, ?_, ?_, ?_⟩
      · simp [rubym, hi, fizzbuzz_call, putsLine_fizzSpec, evalBinOp_add hadd]
      · refine ⟨x + 1, by omega, by omega, by simp [rubym], by simp [rubym, hn], ?_⟩
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        simp only [Prod.mk.injEq] at hout
        simp [hout.1, hout.2, fizzLines_succ]
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_le] at hc
      have : x = n + 1 := by omega
      subst this
      simpa [Q] using hout
  obtain ⟨s', rfl, hq⟩ := hres
  exact ⟨s', rfl, hq⟩

/-- `fizzbuzz_upto(n)` の呼び出しは、1 から n までの FizzBuzz の行を出力して nil を返す（ローカル変数は元に戻る）。 -/
theorem fizzbuzz_upto_call (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n + 1 ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (st : St) :
    table fizzMethods (k + 2) "fizzbuzz_upto" [.int n] c st =
      (.ok .nil, { st with out := (fizzLines n).reverse ++ st.out }) := by
  obtain ⟨st', h, hout⟩ := fizzbuzz_upto_body n k c hm hfuel st
  rw [table_call (m := FizzBuzz.«fizzbuzz_upto») rfl rfl (by rw [FizzBuzz.Code.«fizzbuzz_upto_eq»]; exact h)]
  cases st'; simp_all

/-- 1 から n までの FizzBuzz の出力全体。 -/
def fizzOutput (n : Nat) : String := String.join ((fizzLines n).map (· ++ "\n"))

/-- **fizzbuzz.rb の `fizzbuzz_upto(n)` は、1 から n までの FizzBuzz を1行ずつ出力して正常終了する**
（CRuby モードではどんな n でも、Spinel モードでは n + 1 ≤ int64Max）。 -/
theorem fizzbuzz_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n + 1 ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callProgram [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [n]) =
        { stdout := fizzOutput n, error := none } := by
  have h := callProgram_correct m [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [(n : Int)]
    (fun x hx => by
      simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    (fizzLines n).reverse
    ⟨n + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact ⟨.nil, _, fizzbuzz_upto_call n k' { mode := m, fuel := k' + 2 } hm (by simp; omega) _, by simp⟩⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [outputLines, fizzOutput]

/-- fizzbuzz.rb そのものは `fizzbuzz_upto(20)` を呼ぶ形。 -/
theorem fizzbuzz_program_eq :
    FizzBuzz.program = callProgram [FizzBuzz.«fizzbuzz», FizzBuzz.«fizzbuzz_upto»] "fizzbuzz_upto" [20] := rfl

/-- **fizzbuzz.rb をそのまま実行すると、どちらのモードでも 1 から 20 までの FizzBuzz を出力して正常終了する。** -/
theorem fizzbuzz_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel FizzBuzz.program =
        { stdout := "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\n",
          error := none } := by
  have h := fizzbuzz_rb m 20 (.inr (by omega))
  have h20 : fizzOutput 20 =
      "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\n" := by
    decide
  rw [fizzbuzz_program_eq, ← h20]
  exact h

/-! ## digits_str.rb（再帰で10進表記を組み立てる） -/

/-- `digits_str(n)` の呼び出しは `n.to_s` と同じ文字列を返し、状態を変えない（n は 0 以上でモードの範囲に収まる）。 -/
theorem digits_call (n : Nat) (k : Nat) (hk : n + 1 ≤ k) (c : Ctx) (hm : Fits c.mode (n : Int)) (st : St) :
    table [DigitsStr.«digits_str»] k "digits_str" [.int n] c st = (.ok (.str (toString (n : Int))), st) := by
  induction n using Nat.strongRecOn generalizing k st with
  | ind n ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp : DigitsStr.«digits_str».params = ["n"] := rfl
  refine table_call_pure { st with env := [("n", .int n)] } (m := DigitsStr.«digits_str») rfl rfl ?_ rfl
  rw [DigitsStr.Code.«digits_str_eq»]
  by_cases h10 : n < 10
  · have : (n : Int) < 10 := by omega
    simp [rubym, DigitsStr.Code.«digits_str», hp, this]
  · have h10' : ¬ (n : Int) < 10 := by omega
    have hfit : Fits c.mode ((n / 10 : Nat) : Int) := by
      rcases hm with h | ⟨_, h⟩
      · exact .inl h
      · have h' : (n : Int) ≤ 9223372036854775807 := h
        exact fits_of_nonneg (Int.natCast_nonneg _) (by omega)
    have ih' := ih (n / 10) (by omega) k (by omega) hfit { st with env := [("n", .int n)] }
    push_cast at ih'
    simp [rubym, DigitsStr.Code.«digits_str», hp, h10', evalBinOp_div_nat n 10 (by decide) hm, ih']
    rw [show (n : Int) / 10 = ((n / 10 : Nat) : Int) by omega, show (n : Int) % 10 = ((n % 10 : Nat) : Int) by omega,
      repr_natCast, repr_natCast, Nat.repr_eq_repr_append_repr (n := n) (by omega)]

theorem expectedLines_digits (n : Nat) :
    expectedLines [.str (toString (n : Int))] = { stdout := toString (n : Int) ++ "\n", error := none } := by
  simp only [expectedLines, List.map_cons, List.map_nil, putsLine_toString_nat]
  simp

/-- **digits_str.rb の `digits_str(n)` は、0 以上の n に対して `n.to_s`（Integer#to_s）と同じ文字列を出力する**
（CRuby モードではどんな n でも、Spinel モードでは n ≤ int64Max）。 -/
theorem digits_str_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn DigitsStr.«digits_str», .expr (.puts [.call "digits_str" [.int n]])] =
        { stdout := toString (n : Int) ++ "\n", error := none } := by
  have hfit : Fits m (n : Int) := fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  rw [← expectedLines_digits]
  exact callsProgram_correct m [DigitsStr.«digits_str»] [("digits_str", [(n : Int)])] [.str (toString (n : Int))]
    (fun fx hfx x hx => by simp at hfx; subst hfx; simp at hx; subst hx; exact hfit)
    ⟨n + 1, fun k hk => .cons (fun st => digits_call n k hk { mode := m, fuel := k } hfit st) .nil⟩

/-! ## palindrome.rb（String#[] と length と while で文字列を逆にする） -/

/-- 小さい整数はどのモードでも範囲に収まる（`fits_of_le` の言い換え）。 -/
theorem fits_small {m : IntMode} {z : Int} (h0 : -1 ≤ z) (h1 : z ≤ 9223372036854775807) : Fits m z :=
  fits_of_le (by simp [int64Min]; omega) h1

/-- `reverse(s)` の本体は、s の文字を逆に並べた文字列を返し、出力しない。while の上限は s の長さより大きいこと。 -/
theorem reverse_body (s : String) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (call : Callee) (st : St) :
    ∃ st', Palindrome.Code.«reverse» call c { st with env := [("s", .str s)] } =
      (.ok (.str (String.ofList s.toList.reverse)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hlen : s.toList.length = s.length := String.length_toList
  have hfitz : ∀ z : Int, -1 ≤ z → z ≤ s.length → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_small h0 (by omega)
  have hsub : Fits c.mode ((s.length : Int) - 1) := hfitz _ (by omega) (by omega)
  simp only [Palindrome.Code.«reverse», RubyM.bind_run, bindO_ok, strLit_run (by decide : isAscii "" = true),
    assign_run, var_run, dispatch_str, evalSend_length, liftE_ok, lit_run (fits_small (by omega) (by omega) : Fits c.mode 1),
    binop_run, evalBinOp_sub hsub, Env.lookup_set_of_ne _ _ (show "s" ≠ "r" by decide), Env.lookup_cons, ite_true]
  generalize hW : whileM _ _ c _ = W
  let cs := s.toList
  have hcs : cs.length = s.length := hlen
  let P : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "s" = .str s ∧
    ∃ j : Int, -1 ≤ j ∧ j < cs.length ∧ t.env.lookup "i" = .int j ∧
      ∃ x : String, t.env.lookup "r" = .str x ∧ x.toList = (cs.drop (j + 1).toNat).reverse
  let Q : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧
    ∃ x : String, t.env.lookup "r" = .str x ∧ x.toList = cs.reverse
  let μ : St → Nat := fun t => match t.env.lookup "i" with
    | .int j => (j + 1).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [rubym], (s.length : Int) - 1, by omega, by omega, by simp [rubym], "", by simp [rubym], ?_⟩
    have : ((s.length : Int) - 1 + 1).toNat = cs.length := by simp [cs, hlen]
    rw [this, List.drop_length]; rfl
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro t ⟨hout, hs, j, hj1, hjn, hi, x, hr, hx⟩
    refine ⟨.bool (decide (j ≥ 0)), t, by simp [rubym, hi], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      obtain ⟨jn, rfl⟩ : ∃ jn : Nat, j = jn := ⟨j.toNat, by omega⟩
      have hjn' : jn < cs.length := by omega
      have hidx := strIndex_of_lt s jn hjn'
      refine ⟨.int ((jn : Int) - 1),
        { t with env := (t.env.set "r" (.str (x ++ String.singleton cs[jn]))).set "i" (.int ((jn : Int) - 1)) },
        ?_, ?_, ?_⟩
      · simp [rubym, hi, hr, hs, hidx, evalBinOp_sub (hfitz ((jn : Int) - 1) (by omega) (by omega)), cs]
      · refine ⟨hout, by simp [rubym, hs], (jn : Int) - 1, by omega, by omega, by simp [rubym],
          x ++ String.singleton cs[jn], by simp [rubym], ?_⟩
        rw [String.toList_append, String.toList_singleton, hx,
          show ((jn : Int) - 1 + 1).toNat = jn by omega, show ((jn : Int) + 1).toNat = jn + 1 by omega]
        conv => rhs; rw [List.drop_eq_getElem_cons hjn']
        rw [List.reverse_cons]
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      have : j = -1 := by omega
      subst this
      exact ⟨hout, x, hr, by simpa using hx⟩
  obtain ⟨t, rfl, hout, x, hr, hx⟩ := hres
  refine ⟨t, ?_, hout⟩
  simp only [bindO_ok, var_run, hr]
  congr
  apply String.ext
  simp [hx, cs]

/-- 文字列を逆にした文字列（仕様）。 -/
def revStr (s : String) : String := String.ofList s.toList.reverse

/-- palindrome.rb のメソッド表（後に定義したものが先頭）。 -/
def palMethods : Methods := [Palindrome.«palindrome?», Palindrome.«reverse»]

/-- `reverse(s)` の呼び出しは `revStr s` を返し、状態を変えない。 -/
theorem reverse_call (s : String) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (st : St) :
    table palMethods (k + 1) "reverse" [.str s] c st = (.ok (.str (revStr s)), st) := by
  obtain ⟨st', h, hout⟩ := reverse_body s c hm hfuel (table palMethods k) st
  refine table_call_pure st' (m := Palindrome.«reverse») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Palindrome.Code.«reverse_eq»]
  exact h

/-- `palindrome?(s)` の呼び出しは「s を逆にしても同じか」を返し、状態を変えない。 -/
theorem palindrome_call (s : String) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (st : St) :
    table palMethods (k + 2) "palindrome?" [.str s] c st = (.ok (.bool (decide (s.toList.reverse = s.toList))), st) := by
  have hp : Palindrome.«palindrome?».params = ["s"] := rfl
  refine table_call_pure { st with env := [("s", .str s)] } (m := Palindrome.«palindrome?») rfl rfl ?_ rfl
  rw [Palindrome.Code.«palindrome?_eq»]
  have hr := reverse_call s k c hm hfuel { st with env := [("s", .str s)] }
  simp only [Palindrome.Code.«palindrome?», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, hr, binop_run, evalBinOp_eq_str, liftE_ok]
  congr 3
  apply decide_eq_decide.mpr
  constructor
  · intro h
    have h' := congrArg String.toList h
    simp only [revStr, String.toList_ofList] at h'
    exact h'.symm
  · intro h; apply String.ext; simp [revStr, h]

/-- **palindrome.rb の `palindrome?(s)` は、s を逆にしても同じなら `true`、違えば `false` を出力する**
（s は ASCII の文字列。Spinel モードでは長さが int64 に収まる）。 -/
theorem palindrome_rb (m : IntMode) (s : String) (hs : isAscii s = true)
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("palindrome?", [.str s])]) =
        { stdout := if s.toList.reverse = s.toList then "true\n" else "false\n", error := none } := by
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»] [("palindrome?", [.str s])]
    [.bool (decide (s.toList.reverse = s.toList))]
    ⟨s.length + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact .cons ⟨[.str s], fun call st => denoteArgs_str hs call _ st,
        fun st => palindrome_call s k' { mode := m, fuel := k' + 2 } hm (by simp; omega) st⟩ .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases hp : s.toList.reverse = s.toList <;> simp [expectedLines, Value.toS, hp]

/-- **palindrome.rb の `reverse(s)` は、s の文字を逆に並べた文字列を出力する**
（s は ASCII で改行で始まらない文字列。改行で始まると、逆にした文字列が改行で終わり、`puts` が改行を足さない）。 -/
theorem reverse_rb (m : IntMode) (s : String) (hs : isAscii s = true) (hn : s.toList.head? ≠ some '\n')
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str s])]) =
        { stdout := revStr s ++ "\n", error := none } := by
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str s])]
    [.str (revStr s)]
    ⟨s.length + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons ⟨[.str s], fun call st => denoteArgs_str hs call _ st,
        fun st => reverse_call s k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st⟩ .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  have hl : (Value.str (revStr s)).putsLine = revStr s := by
    apply putsLine_str
    simpa [revStr, List.getLast?_reverse] using hn
  simp [expectedLines, hl]

/-- palindrome.rb そのものは、4つの呼び出しを `puts` する形。 -/
theorem palindrome_program_eq :
    Palindrome.program = callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»]
      [("reverse", [.str "BalasRuby"]), ("reverse", [.str ""]), ("palindrome?", [.str "level"]),
       ("palindrome?", [.str "spinel"])] := rfl

/-- **palindrome.rb をそのまま実行すると、どちらのモードでも `ybuRsalaB`、空行、`true`、`false` を出力して正常終了する。** -/
theorem palindrome_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Palindrome.program = { stdout := "ybuRsalaB\n\ntrue\nfalse\n", error := none } := by
  have hm : ∀ s : String, s.length ≤ 9 → m = .cruby ∨ s.length ≤ 9223372036854775807 := fun _ h => .inr (by omega)
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»]
    [("reverse", [.str "BalasRuby"]), ("reverse", [.str ""]), ("palindrome?", [.str "level"]),
     ("palindrome?", [.str "spinel"])]
    [.str (revStr "BalasRuby"), .str (revStr ""), .bool (decide ("level".toList.reverse = "level".toList)),
     .bool (decide ("spinel".toList.reverse = "spinel".toList))]
    ⟨12, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hf : ∀ s : String, s.length ≤ 9 → s.length < k' + 2 := fun _ h => by omega
      exact .cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => reverse_call "BalasRuby" (k' + 1) { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => reverse_call "" (k' + 1) { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => palindrome_call "level" k' { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => palindrome_call "spinel" k' { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩ .nil)))⟩
  rw [palindrome_program_eq]
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp only [expectedLines]
  congr 1

/-! ## Integer#to_s と String#to_i -/

/-- **`puts n.to_s.to_i` は、0 以上の n を出力する**（CRuby モードではどんな n でも、Spinel モードでは n ≤ int64Max）。
`strToI_toString_nat` を Ruby のコードの言葉にしたもの。 -/
theorem to_s_to_i_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.expr (.puts [.send (.send (.int n) "to_s" []) "to_i" []])] =
        { stdout := toString (n : Int) ++ "\n", error := none } := by
  have hfit : Fits m (n : Int) := fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  refine (runDenote_correct m _ _ (by simp)).2 ⟨0, fun k _ => ?_⟩
  rw [runDenote_eq]
  simp only [denoteTop_expr, denote_puts, denoteArgs_cons, denote_send, denote_int, evalLit_of_fits hfit, liftE_ok,
    bindO_ok, denoteArgs_nil, dispatchO_int, dispatchO_str, evalSend_to_s, evalSend_to_i, strToI_toString_nat n hm,
    puts_run (show [Value.int n].any Value.isObj = false by simp), denoteTop_nil]
  simp [toRunResult, RunResult.adjust, St.stdout]
