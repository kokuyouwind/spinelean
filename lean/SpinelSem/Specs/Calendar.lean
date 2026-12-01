import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Calendar
import SpinelSem.LogicLemmas

/-!
# tests/programs/calendar.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Calendar.Code.<メソッド名>`）と、
それが評価器と一致すること（`Calendar.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Calendar.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Calendar

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/calendar.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Calendar.program =
      { stdout := "true\nfalse\ntrue\ntrue\n30\n29\n0\n104\n366\n3\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階10: `&&`・`||`・`!`・複合代入・`case/when` を使う Ruby のプログラムの定理

`tests/programs/calendar.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-logic-case.md）。
流れは段階2（`Specs/FizzBuzz.lean・Specs/DigitsStr.lean・Specs/Palindrome.lean`）と同じで、翻訳した Lean のコード（`FromRuby/Calendar.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。

- `leap_call`: `leap?(y)`（`&&` と `||`）は `leapSpec y` を返す（0 以上のどんな y でも、どちらのモードでも）
- `common_year_call`: `common_year?(y)`（`!`）は `!leapSpec y`
- `days_call`: `days_in_month(y, m)`（Integer のパターンを並べた `case/when`）は `daysSpec y m`
- `day_of_year_call`: `day_of_year(y, m, d)`（while と `+=`）は `d + daysBefore y m`
- `count_vowels_call`: `count_vowels(s)`（String のパターンの `case/when` と `+=`）は `vowelCount s`
- `calendar_rb_program` / `calendar_rb_output`: ファイル全体の出力（両モード）
-/

/-- うるう年の仕様。 -/
def leapSpec (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- calendar.rb のメソッド表（後に定義したものが先頭）。 -/
def calMethods : Methods :=
  [Calendar.«count_vowels», Calendar.«day_of_year», Calendar.«days_in_month», Calendar.«common_year?», Calendar.«leap?»]

theorem leap_call (y k : Nat) (c : Ctx) (st : St) :
    table calMethods (k + 1) "leap?" [.int y] c st = (.ok (.bool (leapSpec y)), st) := by
  refine table_call_pure { st with env := [("y", .int y)] } (m := Calendar.«leap?») rfl rfl ?_ rfl
  rw [Calendar.Code.«leap?_eq»]
  simp [rubym, Calendar.Code.«leap?», Calendar.«leap?», evalBinOp_mod_nat y 4 (by decide) (by decide),
    evalBinOp_mod_nat y 100 (by decide) (by decide), evalBinOp_mod_nat y 400 (by decide) (by decide)]
  have e4 : ((y : Int) % 4 = 0) = (y % 4 = 0) := by apply propext; omega
  have e100 : ((y : Int) % 100 = 0) = (y % 100 = 0) := by apply propext; omega
  have e400 : ((y : Int) % 400 = 0) = (y % 400 = 0) := by apply propext; omega
  simp only [e4, e100, e400, leapSpec]
  by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;> simp [h4, h100, h400]

theorem common_year_call (y k : Nat) (c : Ctx) (st : St) :
    table calMethods (k + 2) "common_year?" [.int y] c st = (.ok (.bool (!leapSpec y)), st) := by
  refine table_call_pure { st with env := [("y", .int y)] } (m := Calendar.«common_year?») rfl rfl ?_ rfl
  rw [Calendar.Code.«common_year?_eq»]
  simp [rubym, Calendar.Code.«common_year?», Calendar.«common_year?», leap_call]

/-- 月の日数の仕様（1〜12 月以外は 0）。 -/
def daysSpec (y m : Nat) : Nat :=
  if m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 then 31
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else if m = 2 then (if leapSpec y then 29 else 28)
  else 0

theorem days_call (y m k : Nat) (c : Ctx) (st : St) :
    table calMethods (k + 2) "days_in_month" [.int y, .int m] c st = (.ok (.int (daysSpec y m)), st) := by
  refine table_call_pure { st with env := [("y", .int y), ("m", .int m)] } (m := Calendar.«days_in_month») rfl rfl ?_ rfl
  rw [Calendar.Code.«days_in_month_eq»]
  rcases Nat.lt_or_ge m 13 with hm | hm
  · obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m := m
    all_goals first
      | (exfalso; omega)
      | (simp [rubym, Calendar.Code.«days_in_month», Calendar.«days_in_month», leap_call, daysSpec]; done)
      | (simp [rubym, Calendar.Code.«days_in_month», Calendar.«days_in_month», leap_call, daysSpec]; split <;> rfl)
  · have hd : daysSpec y m = 0 := by
      simp only [daysSpec]
      repeat' split
      all_goals omega
    simp [rubym, Calendar.Code.«days_in_month», Calendar.«days_in_month», hd,
      show ¬ ((1 : Int) = ↑m) by omega, show ¬ ((2 : Int) = ↑m) by omega, show ¬ ((3 : Int) = ↑m) by omega, show ¬ ((4 : Int) = ↑m) by omega, show ¬ ((5 : Int) = ↑m) by omega, show ¬ ((6 : Int) = ↑m) by omega, show ¬ ((7 : Int) = ↑m) by omega, show ¬ ((8 : Int) = ↑m) by omega, show ¬ ((9 : Int) = ↑m) by omega, show ¬ ((10 : Int) = ↑m) by omega, show ¬ ((11 : Int) = ↑m) by omega, show ¬ ((12 : Int) = ↑m) by omega]

/-- 1 月から m - 1 月までの日数の和。 -/
def daysBefore (y m : Nat) : Nat := ((List.range (m - 1)).map fun j => daysSpec y (j + 1)).sum

theorem daysBefore_succ (y x : Nat) (hx : 1 ≤ x) : daysBefore y (x + 1) = daysBefore y x + daysSpec y x := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  simp [daysBefore, List.range_succ]

theorem daysSpec_le (y m : Nat) : daysSpec y m ≤ 31 := by
  simp only [daysSpec]; repeat' split
  all_goals omega

theorem daysBefore_le (y x : Nat) : daysBefore y x ≤ 31 * (x - 1) := by
  induction x with
  | zero => simp [daysBefore]
  | succ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [daysBefore]
    · rw [daysBefore_succ y x hx]; have := daysSpec_le y x; omega

/-- `day_of_year(y, m, d)` の本体は `d + daysBefore y m` を返し、出力しない。
Spinel モードでは途中の和と添字が int64 に収まるよう d + 31 * m ≤ int64Max。while の上限は m より大きいこと。 -/
theorem day_of_year_body (y m d k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ d + 31 * m ≤ 9223372036854775807)
    (hfuel : m < c.fuel) (st : St) :
    ∃ st', Calendar.Code.«day_of_year» (table calMethods (k + 2)) c { st with env := [("y", .int y), ("m", .int m), ("d", .int d)] } =
      (.ok (.int (d + daysBefore y m)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ d + 31 * m → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  simp only [Calendar.Code.«day_of_year», RubyM.bind_run, bindO_ok, var_run, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1),
    assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ x : Nat, 1 ≤ x ∧ x ≤ m + 1 ∧ (x ≤ m ∨ x = 1) ∧ s.env.lookup "i" = .int x ∧
      s.env.lookup "n" = .int (d + daysBefore y x) ∧ s.env.lookup "m" = .int m ∧ s.env.lookup "y" = .int y ∧
      (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "n" = .int (d + daysBefore y m) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((m : Int) + 1 - x).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨1, Nat.le_refl _, by omega, by omega, by simp [rubym], by simp [rubym, daysBefore], by simp [rubym],
      by simp [rubym], rfl⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨x, hx1, hxm, hxm', hi, hn, hmv, hy, hout⟩
    refine ⟨.bool (decide ((x : Int) < m)), s, by simp [rubym, hi, hmv], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hxm2 : x < m := by exact_mod_cast hc
      have hb := daysBefore_le y x
      have hds := daysSpec_le y x
      have hadd : Fits c.mode ((d : Int) + (daysBefore y x : Int) + (daysSpec y x : Int)) := hfit _ (by omega) (by omega)
      have hadd1 : Fits c.mode ((x : Int) + 1) := hfit _ (by omega) (by omega)
      refine ⟨.int ((x : Int) + 1), { s with env := (s.env.set "n" (.int ((d : Int) + (daysBefore y x : Int) + (daysSpec y x : Int)))).set "i" (.int ((x : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp [rubym, hi, hn, hy, days_call, evalBinOp_add hadd, evalBinOp_add hadd1]
      · refine ⟨x + 1, by omega, by omega, by omega, by simp [rubym], ?_, by simp [rubym, hmv], by simp [rubym, hy], hout⟩
        simp [rubym, daysBefore_succ y x hx1]; omega
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have : x = m ∨ (m = 0 ∧ x = 1) := by omega
      refine ⟨?_, hout⟩
      rcases this with rfl | ⟨rfl, rfl⟩
      · exact hn
      · simpa [daysBefore] using hn
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1], hq2⟩

/-- `day_of_year(y, m, d)` の呼び出しは `d + daysBefore y m` を返し、状態を変えない。 -/
theorem day_of_year_call (y m d k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ d + 31 * m ≤ 9223372036854775807)
    (hfuel : m < c.fuel) (st : St) :
    table calMethods (k + 3) "day_of_year" [.int y, .int m, .int d] c st = (.ok (.int (d + daysBefore y m)), st) := by
  obtain ⟨st', h, hout⟩ := day_of_year_body y m d k c hm hfuel st
  rw [table_call (m := Calendar.«day_of_year») rfl rfl (by rw [Calendar.Code.«day_of_year_eq»]; exact h)]
  cases st; cases st'; simp_all

/-! ## count_vowels（case/when に String のパターン） -/

/-- 母音（小文字の a・e・i・o・u）。 -/
def isVowel (ch : Char) : Bool := ch = 'a' || ch = 'e' || ch = 'i' || ch = 'o' || ch = 'u'

/-- 文字列の中の母音の数（仕様）。 -/
def vowelCount (s : String) : Nat := (s.toList.filter isVowel).length

/-- 1文字のリテラルと1文字の文字列が等しいのは、文字が等しいとき。 -/
theorem lit_eq_singleton {lit : String} {c0 : Char} (hl : lit.toList = [c0]) (ch : Char) :
    (lit = String.singleton ch) = (ch = c0) := by
  apply propext
  constructor
  · intro h
    have := congrArg String.toList h
    rw [hl] at this
    simp at this
    exact this.symm
  · rintro rfl
    rw [← String.toList_inj, hl]
    simp

theorem count_take_succ (cs : List Char) (x : Nat) (hx : x < cs.length) :
    ((cs.take (x + 1)).filter isVowel).length =
      ((cs.take x).filter isVowel).length + (if isVowel cs[x] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hx, Option.toList_some, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- `count_vowels(s)` の本体は、s の中の母音の数を返し、出力しない。
Spinel モードでは長さが int64 に収まること。while の上限は s の長さより大きいこと。 -/
theorem count_vowels_body (s : String) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (call : Callee) (st : St) :
    ∃ st', Calendar.Code.«count_vowels» call c { st with env := [("s", .str s)] } =
      (.ok (.int (vowelCount s)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hlen : s.toList.length = s.length := String.length_toList
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ s.length → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  simp only [Calendar.Code.«count_vowels», RubyM.bind_run, bindO_ok, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 0),
    assign_run]
  generalize hW : whileM _ _ c _ = W
  let cs := s.toList
  let P : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "s" = .str s ∧
    ∃ x : Nat, x ≤ cs.length ∧ t.env.lookup "i" = .int x ∧ t.env.lookup "n" = .int ((cs.take x).filter isVowel).length
  let Q : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "n" = .int (vowelCount s)
  let μ : St → Nat := fun t => match t.env.lookup "i" with
    | .int x => ((cs.length : Int) - x).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨rfl, by simp [rubym], 0, by omega, by simp [rubym], by simp [rubym]⟩
  case μ0 => simp only [μ, Env.lookup_set_self, cs]; omega
  case step =>
    clear hW
    rintro t ⟨hout, hs, x, hx, hi, hn⟩
    refine ⟨.bool (decide ((x : Int) < s.length)), t, by simp [rubym, hi, hs], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hx' : x < cs.length := by simp only [cs, hlen]; omega
      have hidx := strIndex_of_lt s x hx'
      have hadd1 : Fits c.mode ((x : Int) + 1) := hfit _ (by omega) (by omega)
      have hcnt : ((cs.take x).filter isVowel).length ≤ x := by
        have := List.length_filter_le isVowel (cs.take x); simp at this; omega
      have hn1 : Fits c.mode ((((cs.take x).filter isVowel).length : Int) + 1) := hfit _ (by omega) (by omega)
      have hsucc := count_take_succ cs x hx'
      have ea := lit_eq_singleton (by decide : "a".toList = ['a'])
      have ee := lit_eq_singleton (by decide : "e".toList = ['e'])
      have ei := lit_eq_singleton (by decide : "i".toList = ['i'])
      have eo := lit_eq_singleton (by decide : "o".toList = ['o'])
      have eu := lit_eq_singleton (by decide : "u".toList = ['u'])
      by_cases hv : isVowel cs[x] = true
      · refine ⟨.int ((x : Int) + 1), { t with env := ((t.env.set "n" (.int ((((cs.take x).filter isVowel).length : Int) + 1))).set "i" (.int ((x : Int) + 1))) }, ?_, ?_, ?_⟩
        · have hv' : cs[x] = 'a' ∨ cs[x] = 'e' ∨ cs[x] = 'i' ∨ cs[x] = 'o' ∨ cs[x] = 'u' := by
            simpa [isVowel, or_assoc] using hv
          rcases hv' with h | h | h | h | h <;>
            simp [rubym, hi, hn, hs, hidx, evalBinOp_add hadd1, evalBinOp_add hn1, cs, ea, ee, ei, eo, eu, h]
        · refine ⟨hout, by simp [rubym, hs], x + 1, by omega, by simp [rubym], ?_⟩
          simp [rubym, hsucc, hv]
        · simp only [μ, hi, Env.lookup_set_self]; omega
      · refine ⟨.int ((x : Int) + 1), { t with env := t.env.set "i" (.int ((x : Int) + 1)) }, ?_, ?_, ?_⟩
        · have hv' : cs[x] ≠ 'a' ∧ cs[x] ≠ 'e' ∧ cs[x] ≠ 'i' ∧ cs[x] ≠ 'o' ∧ cs[x] ≠ 'u' := by
            simpa [isVowel, and_assoc] using hv
          obtain ⟨ha, he, hi', ho, hu⟩ := hv'
          simp [rubym, hi, hn, hs, hidx, evalBinOp_add hadd1, cs, ea, ee, ei, eo, eu, ha, he, hi', ho, hu]
        · refine ⟨hout, by simp [rubym, hs], x + 1, by omega, by simp [rubym], ?_⟩
          simp [rubym, hsucc, hv, hn]
        · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have : x = cs.length := by simp only [cs, hlen] at hx ⊢; omega
      subst this
      refine ⟨hout, ?_⟩
      simpa [vowelCount, cs] using hn
  obtain ⟨t, rfl, hout, hn⟩ := hres
  exact ⟨t, by simp [rubym, hn], hout⟩

/-- `count_vowels(s)` の呼び出しは、s の中の母音の数を返し、状態を変えない。 -/
theorem count_vowels_call (s : String) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (st : St) :
    table calMethods (k + 1) "count_vowels" [.str s] c st = (.ok (.int (vowelCount s)), st) := by
  obtain ⟨st', h, hout⟩ := count_vowels_body s c hm hfuel (table calMethods k) st
  rw [table_call (m := Calendar.«count_vowels») rfl rfl (by rw [Calendar.Code.«count_vowels_eq»]; exact h)]
  cases st; cases st'; simp_all

/-! ## ファイル全体 -/

/-- calendar.rb の定義の並び（ファイルに書いた順）。 -/
def calDefs : List MethodDef :=
  [Calendar.«leap?», Calendar.«common_year?», Calendar.«days_in_month», Calendar.«day_of_year», Calendar.«count_vowels»]

theorem calendar_program_eq : Calendar.program = callsProgramE calDefs
    [("leap?", [.int 2024]), ("leap?", [.int 1900]), ("leap?", [.int 2000]), ("common_year?", [.int 2027]),
     ("days_in_month", [.int 2027, .int 4]), ("days_in_month", [.int 2028, .int 2]),
     ("days_in_month", [.int 2027, .int 13]), ("day_of_year", [.int 2027, .int 4, .int 14]),
     ("day_of_year", [.int 2028, .int 12, .int 31]), ("count_vowels", [.str "balasruby"]),
     ("count_vowels", [.str "rhythm"])] := rfl

theorem callReturns_ints (m : IntMode) (k : Nat) (f : String) (xs : List Int) (v : Value)
    (hx : ∀ x ∈ xs, Fits m x) (h : ∀ st, table calMethods k f (xs.map Value.int) { mode := m, fuel := k } st = (.ok v, st)) :
    CallReturns m calMethods k (f, xs.map Expr.int) v :=
  ⟨xs.map Value.int, fun _ _ => denoteArgs_ints xs hx, h⟩

/-- **calendar.rb をそのまま実行すると、どちらのモードでも仕様どおりの値を1行ずつ出力して正常終了する。**
出力の値は仕様（`leapSpec`・`daysSpec`・`daysBefore`・`vowelCount`）から計算したもの。 -/
theorem calendar_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Calendar.program =
      expectedLines [.bool (leapSpec 2024), .bool (leapSpec 1900), .bool (leapSpec 2000), .bool (!leapSpec 2027),
        .int (daysSpec 2027 4), .int (daysSpec 2028 2), .int (daysSpec 2027 13), .int (14 + daysBefore 2027 4),
        .int (31 + daysBefore 2028 12), .int (vowelCount "balasruby"), .int (vowelCount "rhythm")] := by
  rw [calendar_program_eq]
  refine callsProgramE_correct m calDefs _ _ ⟨20, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  have hf : ∀ x : Int, 0 ≤ x → x ≤ 3000 → Fits m x := fun x h0 h1 => fits_of_nonneg h0 (by omega)
  have hs : ∀ s : String, isAscii s = true → s.length ≤ 16 →
      CallReturns m calMethods (k + 3) ("count_vowels", [.str s]) (.int (vowelCount s)) := fun s ha hl =>
    ⟨[.str s], fun call st => denoteArgs_str ha call _ st,
      fun st => count_vowels_call s (k + 2) _ (.inr (by omega)) (by simp; omega) st⟩
  refine .cons (callReturns_ints m _ "leap?" [2024] _ (by simp [hf]) fun st => ?_) ?_
  · exact leap_call 2024 (k + 2) _ st
  refine .cons (callReturns_ints m _ "leap?" [1900] _ (by simp [hf]) fun st => ?_) ?_
  · exact leap_call 1900 (k + 2) _ st
  refine .cons (callReturns_ints m _ "leap?" [2000] _ (by simp [hf]) fun st => ?_) ?_
  · exact leap_call 2000 (k + 2) _ st
  refine .cons (callReturns_ints m _ "common_year?" [2027] _ (by simp [hf]) fun st => ?_) ?_
  · exact common_year_call 2027 (k + 1) _ st
  refine .cons (callReturns_ints m _ "days_in_month" [2027, 4] _ (by simp [hf]) fun st => ?_) ?_
  · exact days_call 2027 4 (k + 1) _ st
  refine .cons (callReturns_ints m _ "days_in_month" [2028, 2] _ (by simp [hf]) fun st => ?_) ?_
  · exact days_call 2028 2 (k + 1) _ st
  refine .cons (callReturns_ints m _ "days_in_month" [2027, 13] _ (by simp [hf]) fun st => ?_) ?_
  · exact days_call 2027 13 (k + 1) _ st
  refine .cons (callReturns_ints m _ "day_of_year" [2027, 4, 14] _ (by simp [hf]) fun st => ?_) ?_
  · exact day_of_year_call 2027 4 14 k _ (.inr (by omega)) (by simp; omega) st
  refine .cons (callReturns_ints m _ "day_of_year" [2028, 12, 31] _ (by simp [hf]) fun st => ?_) ?_
  · exact day_of_year_call 2028 12 31 k _ (.inr (by omega)) (by simp; omega) st
  refine .cons (hs "balasruby" (by decide) (by decide)) ?_
  refine .cons (hs "rhythm" (by decide) (by decide)) .nil

/-- 具体的な出力（仕様の値を計算したもの）。 -/
theorem calendar_rb_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Calendar.program =
      { stdout := "true\nfalse\ntrue\ntrue\n30\n29\n0\n104\n366\n3\n0\n", error := none } := by
  have h := calendar_rb_program m
  have he : expectedLines [.bool (leapSpec 2024), .bool (leapSpec 1900), .bool (leapSpec 2000), .bool (!leapSpec 2027),
        .int (daysSpec 2027 4), .int (daysSpec 2028 2), .int (daysSpec 2027 13), .int (14 + daysBefore 2027 4),
        .int (31 + daysBefore 2028 12), .int (vowelCount "balasruby"), .int (vowelCount "rhythm")] =
      { stdout := "true\nfalse\ntrue\ntrue\n30\n29\n0\n104\n366\n3\n0\n", error := none } := by
    simp only [expectedLines]
    congr 1
  rw [← he]
  exact h

end SpinelSem.Specs.Calendar
