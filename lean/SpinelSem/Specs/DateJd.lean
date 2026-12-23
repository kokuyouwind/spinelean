import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DateJd
import SpinelSem.LogicLemmas
import SpinelSem.HeapLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/date_jd.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DateJd.Code.<メソッド名>`）と、
それが評価器と一致すること（`DateJd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DateJd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DateJd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/date_jd.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DateJd.program =
      { stdout := "2461510\n[2027, 4, 14]\n[1582, 10, 15]\n[-4713, 11, 24]\n[-7451, 12, 28]\ntrue\nfalse\nfalse\n-123456789\n[-4713, 11, 24]\n[2024, 2, 29]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 実証: 暦の往復（docs/roadmap.md の L0）

`tests/programs/date_jd.rb` は、Spinel の `packages/date/date/core.rb` のグレゴリオ暦の計算（年月日と通日の変換）を spinelean の Ruby に写したもの。
ここでは、Ruby のメソッドと同じ計算をする Lean の仕様（`leapB`・`dim`・`Valid`・`g2jd`・`jd2g`）を決めて、

1. 仕様の上で往復を示す（`g2jd_jd2g`: 通日 → 年月日 → 通日、`jd2g_g2jd`: 有効な年月日 → 通日 → 年月日、`jd2g_valid`: 通日から作った年月日は有効）。
   omega 1回では通らないので、400 年（146097 日）・100 年（36524 日）・4 年（1461 日）・月（3 月始まりで 153 日ごとに 5 か月）の
   段ごとに、割り算の商と余りの範囲を補題に分けている
2. Ruby のメソッドを意味論で評価した結果が仕様どおりであることを示す（`*_call`）
3. 二つを合わせて、Ruby の `jd_roundtrip`・`civil_roundtrip` の往復を示す（`jd_roundtrip_call`・`civil_roundtrip_call`・`jd_roundtrip_rb`）

Ruby の `/` と `%` は床除算（`Int.fdiv`・`Int.fmod`）で、割る数がどれも正なので Lean の `/`・`%`（`Int.ediv`・`Int.emod`）と同じ。
-/

/-- `gregorian_leap?(y)` の仕様。 -/
def leapB (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- `days_in_month(y, m)` の仕様（1〜12 以外の m では 31）。 -/
def dim (y m : Int) : Int :=
  if m = 2 ∧ leapB y = true then 29 else if m = 2 then 28 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- `valid_civil?(y, m, d)` の仕様（グレゴリオ暦で有効な年月日）。 -/
def Valid (y m d : Int) : Prop := 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ dim y m

instance (y m d : Int) : Decidable (Valid y m d) := inferInstanceAs (Decidable (_ ∧ _))

/-- `gregorian_to_jd(y, m, d)` の仕様（Ruby のメソッドと同じ式）。 -/
def g2jd (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let m' := if m ≤ 2 then m + 12 else m
  let a := y' / 100
  let b := 2 - a + a / 4
  (1461 * (y' + 4716)) / 4 + (306001 * (m' + 1)) / 10000 + d + b - 1524

/-- `jd_to_gregorian(jd)` の仕様（Ruby のメソッドと同じ式。年・月・日の組）。 -/
def jd2g (jd : Int) : Int × Int × Int :=
  let a := jd + 32044
  let b := (4 * a + 3) / 146097
  let c := a - (146097 * b) / 4
  let d := (4 * c + 3) / 1461
  let e := c - (1461 * d) / 4
  let m := (5 * e + 2) / 153
  (100 * b + d - 4800 + m / 10, m + 3 - 12 * (m / 10), e - (153 * m + 2) / 5 + 1)

/-- 年月日の3つの整数の配列（`jd_to_gregorian` が返す `[year, mon, day]`）。 -/
def ymdArr (r : Int × Int × Int) : HeapObj := .arr [.int r.1, .int r.2.1, .int r.2.2]

/-! ### 暦の往復（純粋な Lean の部分） -/

/-- `jd2g` を途中の値の名前で書く。 -/
theorem jd2g_eq (jd a b c d e m : Int) (ha : a = jd + 32044) (hb : b = (4 * a + 3) / 146097)
    (hc : c = a - (146097 * b) / 4) (hd : d = (4 * c + 3) / 1461) (he : e = c - (1461 * d) / 4)
    (hm : m = (5 * e + 2) / 153) :
    jd2g jd = (100 * b + d - 4800 + m / 10, m + 3 - 12 * (m / 10), e - (153 * m + 2) / 5 + 1) := by
  subst ha hb hc hd he hm; rfl


/-- 0〜11 の整数の場合分け。 -/
theorem cases12 (M : Int) (h : 0 ≤ M ∧ M ≤ 11) : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 := by omega

/-- 月の日数の表（`306001 (M + 4) / 10000` と `(153 M + 2) / 5`）の差は、どの月でも 122。 -/
theorem monthK (M : Int) (hM : 0 ≤ M ∧ M ≤ 11) : (306001 * (M + 4)) / 10000 - (153 * M + 2) / 5 = 122 := by
  rcases cases12 M hM with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- 月の長さ: 3 月始まりの M 月の日 d（1 ≤ d ≤ その月の日数）の、年の初めからの日数 e = (153 M + 2) / 5 + d - 1 から、
`(5 e + 2) / 153` で M に戻る。e は 0〜365 で、365 になるのは 2 月 29 日だけ。 -/
theorem monthLen (M d : Int) (hM : 0 ≤ M ∧ M ≤ 11) (hd1 : 1 ≤ d)
    (hd2 : d ≤ (153 * (M + 1) + 2) / 5 - (153 * M + 2) / 5) (hd3 : M = 11 → d ≤ 29) :
    (5 * ((153 * M + 2) / 5 + d - 1) + 2) / 153 = M ∧ ((153 * M + 2) / 5 + d - 1 ≤ 364 ∨ (M = 11 ∧ d = 29)) ∧
      0 ≤ (153 * M + 2) / 5 + d - 1 ∧ (153 * M + 2) / 5 + d - 1 ≤ 365 := by
  rcases cases12 M hM with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> omega

/-- **年月日 → 通日 → 年月日（3 月始まりの年の形）**: 3 月始まりの年 Y、月 M（0 が 3 月、11 が翌年の 2 月）、日 d が
その月の中にあれば（2 月 29 日はうるう年だけ）、その通日から `jd2g` で年月日に戻る。
Y + 4800 を 100 年の数 b と余り q に分け、通日 + 32044 = 36524 b + b / 4 + (1461 q / 4 + 年の中の日) と書けることを示して、
`jd2g` の割り算が段ごとに b・q・M を取り出すことを確かめる。 -/
theorem g2jd_march_roundtrip (Y M d jd : Int) (hM : 0 ≤ M ∧ M ≤ 11) (hd1 : 1 ≤ d)
    (hd2 : d ≤ (153 * (M + 1) + 2) / 5 - (153 * M + 2) / 5) (hd3 : M = 11 → d ≤ 29)
    (hfeb : M = 11 → d = 29 → leapB (Y + 1) = true)
    (hjd : jd = (1461 * (Y + 4716)) / 4 + (306001 * (M + 4)) / 10000 + d + 2 - Y / 100 + Y / 100 / 4 - 1524) :
    jd2g jd = (Y + M / 10, M + 3 - 12 * (M / 10), d) := by
  have hK := monthK M hM
  obtain ⟨hmM, hlen, he0, he1⟩ := monthLen M d hM hd1 hd2 hd3
  obtain ⟨e, he⟩ : ∃ e, e = (153 * M + 2) / 5 + d - 1 := ⟨_, rfl⟩
  rw [← he] at hmM hlen he0 he1
  obtain ⟨b, hb⟩ : ∃ b, b = (Y + 4800) / 100 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Y + 4800) % 100 := ⟨_, rfl⟩
  have hYq : Y = 100 * b + q - 4800 := by omega
  have hq1 : 0 ≤ q ∧ q ≤ 99 := by omega
  have hleap : e = 365 → q % 4 = 3 ∧ (q = 99 → b % 4 = 3) := by
    intro h365
    have h' : M = 11 ∧ d = 29 := by omega
    have := hfeb h'.1 h'.2
    simp [leapB] at this
    omega
  obtain ⟨c, hc⟩ : ∃ c, c = 1461 * q / 4 + e := ⟨_, rfl⟩
  have hc1 : 0 ≤ c ∧ c ≤ 36524 := by omega
  have ha : jd + 32044 = c + 36524 * b + b / 4 := by
    have h1 : (1461 * (Y + 4716)) / 4 = 36525 * b + 1461 * q / 4 - 30681 := by omega
    have h2 : Y / 100 = b - 48 := by omega
    have h3 : (b - 48) / 4 = b / 4 - 12 := by omega
    rw [hjd, h1, h2, h3]; omega
  rw [jd2g_eq jd (jd + 32044) b c q e M rfl (by omega) (by omega) (by omega) (by omega) hmM.symm]
  simp only [Prod.mk.injEq]
  refine ⟨by rw [hYq], trivial, ?_⟩
  rw [he]; omega

/-- **通日 → 年月日 → 通日（段ごとの値の形）**: `jd2g` の途中の値（a・b・c・d・e・m）で書いた年月日を `g2jd` に戻すと jd。
c（100 年の中の日）は 0〜36524、d（100 年の中の年）は 0〜99、e（年の中の日）は 0〜365、m（月）は 0〜11 で、
m で 12 通りに分けると、月の日数の表の値（`monthK`）が合う。 -/
theorem g2jd_parts (jd a b c d e m : Int) (ha : a = jd + 32044) (hb : b = (4 * a + 3) / 146097)
    (hc : c = a - (146097 * b) / 4) (hd : d = (4 * c + 3) / 1461) (he : e = c - (1461 * d) / 4)
    (hm : m = (5 * e + 2) / 153) :
    g2jd (100 * b + d - 4800 + m / 10) (m + 3 - 12 * (m / 10)) (e - (153 * m + 2) / 5 + 1) = jd := by
  have hc0 : 0 ≤ c ∧ c ≤ 36524 := by omega
  have hab : a = c + 36524 * b + b / 4 := by omega
  have hd0 : 0 ≤ d ∧ d ≤ 99 := by omega
  have he0 : 0 ≤ e ∧ e ≤ 365 := by omega
  have hm0 : 0 ≤ m ∧ m ≤ 11 := by omega
  have hcd : c = 1461 * d / 4 + e := by omega
  have hY : (100 * b + d - 4800) / 100 = b - 48 := by omega
  have h1 : (1461 * (100 * b + d - 4800 + 4716)) / 4 = 36525 * b + 1461 * d / 4 - 30681 := by omega
  have h2 : (b - 48) / 4 = b / 4 - 12 := by omega
  simp only [g2jd]
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp (config := { decide := true }) <;> omega

/-- **通日 → 年月日 → 通日**: どんな整数の通日でも、`jd2g` で年月日にして `g2jd` で通日にすると元に戻る。 -/
theorem g2jd_jd2g (jd : Int) : g2jd (jd2g jd).1 (jd2g jd).2.1 (jd2g jd).2.2 = jd := by
  rw [jd2g_eq jd _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
  exact g2jd_parts jd _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl


/-- **年月日 → 通日 → 年月日**: 有効な年月日（`Valid`）なら、`g2jd` で通日にして `jd2g` で年月日にすると元に戻る。 -/
theorem jd2g_g2jd (y m d : Int) (h : Valid y m d) : jd2g (g2jd y m d) = (y, m, d) := by
  obtain ⟨hm1, hm2, hd1, hd2⟩ := h
  simp only [dim] at hd2
  by_cases hm : m ≤ 2
  · have hjd : g2jd y m d = (1461 * (y - 1 + 4716)) / 4 + (306001 * (m + 9 + 4)) / 10000 + d + 2 - (y - 1) / 100 +
        (y - 1) / 100 / 4 - 1524 := by
      simp only [g2jd, hm, ite_true]; rw [show m + 9 + 4 = m + 12 + 1 by omega]; omega
    have hfeb : m + 9 = 11 → d = 29 → leapB (y - 1 + 1) = true := by
      intro h h29
      have : m = 2 := by omega
      subst this h29
      rw [show y - 1 + 1 = y by omega]
      cases hl : leapB y
      · simp [hl] at hd2
      · rfl
    have hlen : d ≤ (153 * (m + 9 + 1) + 2) / 5 - (153 * (m + 9) + 2) / 5 ∧ (m + 9 = 11 → d ≤ 29) := by
      rcases (show m = 1 ∨ m = 2 by omega) with h | h <;> subst h
      · simp at hd2; omega
      · constructor
        · split at hd2 <;> omega
        · intro; split at hd2 <;> omega
    rw [g2jd_march_roundtrip (y - 1) (m + 9) d (g2jd y m d) (by omega) hd1 hlen.1 hlen.2 hfeb hjd]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, trivial⟩
  · have hjd : g2jd y m d = (1461 * (y + 4716)) / 4 + (306001 * (m - 3 + 4)) / 10000 + d + 2 - y / 100 +
        y / 100 / 4 - 1524 := by
      simp only [g2jd, hm, ite_false]; rw [show m - 3 + 4 = m + 1 by omega]; omega
    have hlen : d ≤ (153 * (m - 3 + 1) + 2) / 5 - (153 * (m - 3) + 2) / 5 := by
      rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 by omega) with
            h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp at hd2 ⊢ <;> omega
    rw [g2jd_march_roundtrip y (m - 3) d (g2jd y m d) (by omega) hd1 hlen (by omega) (by omega) hjd]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, trivial⟩

/-- `leapB` を命題で言い換える。 -/
theorem leapB_iff (y : Int) : leapB y = true ↔ (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by
  simp only [leapB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]

/-- `jd2g` の途中の値で年の中の日が 365（2 月 29 日）になるときの年は、うるう年。 -/
theorem leapB_of (b d : Int) (hd : 0 ≤ d ∧ d ≤ 99) (h1 : d % 4 = 3) (h2 : d = 99 → b % 4 = 3) :
    leapB (100 * b + d - 4800 + 1) = true := by
  rw [leapB_iff]
  by_cases h99 : d = 99
  · subst h99
    have hb := h2 rfl
    have : b = 4 * (b / 4) + 3 := by omega
    right
    rw [show 100 * b + 99 - 4800 + 1 = 400 * (b / 4 - 11) by omega]
    exact Int.mul_emod_right 400 _
  · left; omega

set_option maxHeartbeats 1000000 in
/-- **通日から作った年月日は有効**（月は 1〜12、日はその月の日数以下。2 月 29 日になるのはうるう年だけ）。 -/
theorem jd2g_valid (jd : Int) : Valid (jd2g jd).1 (jd2g jd).2.1 (jd2g jd).2.2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = jd + 32044 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (4 * a + 3) / 146097 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = a - (146097 * b) / 4 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (4 * c + 3) / 1461 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = c - (1461 * d) / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (5 * e + 2) / 153 := ⟨_, rfl⟩
  rw [jd2g_eq jd a b c d e m ha hb hc hd he hm]
  have hq4 : 146097 * b / 4 = 36524 * b + b / 4 := by omega
  have hc0 : 0 ≤ c ∧ c ≤ 36524 := by omega
  have hc36524 : c = 36524 → b % 4 = 3 := by omega
  have hd0 : 0 ≤ d ∧ d ≤ 99 := by omega
  have he0 : 0 ≤ e ∧ e ≤ 365 := by omega
  have he365 : e = 365 → d % 4 = 3 := by omega
  have hd99 : e = 365 → d = 99 → c = 36524 := by omega
  have hm0 : 0 ≤ m ∧ m ≤ 11 := by omega
  simp only [Valid, dim]
  rcases cases12 m hm0 with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp <;> try omega
  refine ⟨by omega, ?_⟩
  by_cases h365 : e = 365
  · have hl : leapB (100 * b + d - 4800 + 1) = true := by
      have := he365 h365; have := hd99 h365; have := hc36524
      simp [leapB]; omega
    simp only [hl, ite_true]; omega
  · split <;> omega

/-- `jd2g` の結果の大きさ（年は通日のおよそ 1/365、月は 1〜12、日は 1〜31）。 -/
theorem jd2g_bound (jd : Int) (h1 : -1000000000000000 ≤ jd) (h2 : jd ≤ 1000000000000000) :
    -10000000000000 ≤ (jd2g jd).1 ∧ (jd2g jd).1 ≤ 10000000000000 ∧ 1 ≤ (jd2g jd).2.1 ∧ (jd2g jd).2.1 ≤ 12 ∧
      1 ≤ (jd2g jd).2.2 ∧ (jd2g jd).2.2 ≤ 31 := by
  obtain ⟨a, ha⟩ : ∃ a, a = jd + 32044 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (4 * a + 3) / 146097 := ⟨_, rfl⟩
  obtain ⟨cc, hc⟩ : ∃ c, c = a - (146097 * b) / 4 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (4 * cc + 3) / 1461 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = cc - (1461 * d) / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (5 * e + 2) / 153 := ⟨_, rfl⟩
  rw [jd2g_eq jd a b cc d e m ha hb hc hd he hm]
  dsimp only
  have hc0 : 0 ≤ cc ∧ cc ≤ 36524 := by omega
  have hd0 : 0 ≤ d ∧ d ≤ 99 := by omega
  have he0 : 0 ≤ e ∧ e ≤ 365 := by omega
  have hm0 : 0 ≤ m ∧ m ≤ 11 := by omega
  have hm10 : (m ≤ 9 ∧ m / 10 = 0) ∨ (10 ≤ m ∧ m / 10 = 1) := by omega
  have hday : 1 ≤ e - (153 * m + 2) / 5 + 1 ∧ e - (153 * m + 2) / 5 + 1 ≤ 31 := by omega
  have hb0 : -100000000000 ≤ b ∧ b ≤ 100000000000 := by omega
  refine ⟨by omega, by omega, by omega, by omega, hday.1, hday.2⟩

/-! ### Ruby のメソッド -/

/-- date_jd.rb のメソッド定義（定義した順）。 -/
def defs : List MethodDef := [DateJd.«gregorian_leap?», DateJd.«days_in_month», DateJd.«valid_civil?»,
  DateJd.«gregorian_to_jd», DateJd.«jd_to_gregorian», DateJd.«jd_roundtrip», DateJd.«civil_roundtrip»]

/-- date_jd.rb のメソッド表（後に定義したものが先頭）。 -/
def ms : Methods := [DateJd.«civil_roundtrip», DateJd.«jd_roundtrip», DateJd.«jd_to_gregorian», DateJd.«gregorian_to_jd»,
  DateJd.«valid_civil?», DateJd.«days_in_month», DateJd.«gregorian_leap?»]

/-- 正の数での `/` は、Lean の `/`（`Int.ediv`）と同じ。 -/
theorem evalBinOp_div_pos {m : IntMode} {a b : Int} (hb : 0 < b) (h : Fits m (a / b)) :
    evalBinOp m .div (.int a) (.int b) = .ok (.int (a / b)) := by
  rw [← Int.fdiv_eq_ediv_of_nonneg a (by omega)] at h ⊢
  exact evalBinOp_div (by omega) h

/-- 正の数での `%` は、Lean の `%`（`Int.emod`）と同じ。 -/
theorem evalBinOp_mod_pos {m : IntMode} {a b : Int} (hb : 0 < b) (h : Fits m (a % b)) :
    evalBinOp m .mod (.int a) (.int b) = .ok (.int (a % b)) := by
  rw [← Int.fmod_eq_emod_of_nonneg a (by omega)] at h ⊢
  exact evalBinOp_mod (by omega) h

/-- 10^18 までの値は、どちらのモードでも int64 に収まる。 -/
theorem fits_small {m : IntMode} {z : Int} (h0 : -9000000000000000000 ≤ z) (h1 : z ≤ 9000000000000000000) : Fits m z :=
  fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)

theorem fits_of_cruby {m : IntMode} (h : m = .cruby) (z : Int) : Fits m z := .inl h

/-- `gregorian_leap?(y)` は `leapB y` を返す（どんな整数 y でも、どちらのモードでも）。 -/
theorem leap_call (y : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "gregorian_leap?" [.int y] c st = (.ok (.bool (leapB y)), st) := by
  refine table_call_pure { st with env := [("y", .int y)] } (m := DateJd.«gregorian_leap?») rfl rfl ?_ rfl
  rw [DateJd.Code.«gregorian_leap?_eq»]
  have hp : DateJd.«gregorian_leap?».params = ["y"] := rfl
  simp (disch := first | decide | omega | (apply fits_small <;> omega)) [rubym, DateJd.Code.«gregorian_leap?», hp,
    evalBinOp_mod_pos, leapB]
  by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;> simp [h4, h100, h400]


/-- `days_in_month(y, m)` は `dim y m` を返す。 -/
theorem days_call (y m : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 2) "days_in_month" [.int y, .int m] c st = (.ok (.int (dim y m)), st) := by
  refine table_call_pure { st with env := [("y", .int y), ("m", .int m)] } (m := DateJd.«days_in_month») rfl rfl ?_ rfl
  rw [DateJd.Code.«days_in_month_eq»]
  have hp : DateJd.«days_in_month».params = ["y", "m"] := rfl
  have hl := leap_call y k c
  by_cases h2 : m = 2
  · subst h2
    cases hy : leapB y <;>
      simp (disch := first | decide | omega | (apply fits_small <;> omega)) [rubym, DateJd.Code.«days_in_month», hp, hl, hy, dim]
  · by_cases h30 : m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11
    · rcases h30 with h | h | h | h <;> subst h <;>
        simp (disch := first | decide | omega | (apply fits_small <;> omega)) [rubym, DateJd.Code.«days_in_month», hp, dim]
    · simp (disch := first | decide | omega | (apply fits_small <;> omega)) [rubym, DateJd.Code.«days_in_month», hp, dim, h2, h30,
        show ¬ (2 : Int) = m by omega, show ¬ (4 : Int) = m by omega, show ¬ (6 : Int) = m by omega,
        show ¬ (9 : Int) = m by omega, show ¬ (11 : Int) = m by omega]


/-- `valid_civil?(y, m, d)` は、有効な年月日かどうか（`Valid y m d`）を返す。 -/
theorem valid_call (y m d : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 3) "valid_civil?" [.int y, .int m, .int d] c st = (.ok (.bool (decide (Valid y m d))), st) := by
  refine table_call_pure { st with env := [("y", .int y), ("m", .int m), ("d", .int d)] } (m := DateJd.«valid_civil?») rfl rfl ?_ rfl
  rw [DateJd.Code.«valid_civil?_eq»]
  have hp : DateJd.«valid_civil?».params = ["y", "m", "d"] := rfl
  have hd := days_call y m k c
  simp (disch := first | decide | omega | (apply fits_small <;> omega)) [rubym, DateJd.Code.«valid_civil?», hp, hd, Valid]
  by_cases h1 : 1 ≤ m <;> by_cases h2 : m ≤ 12 <;> by_cases h3 : 1 ≤ d <;> simp [h1, h2, h3]


set_option maxHeartbeats 1000000 in
/-- `gregorian_to_jd(y, m, d)` は `g2jd y m d` を返す（Spinel モードでは |y|・|m|・|d| ≤ 10^13）。 -/
theorem g2jd_call (y m d : Int) (k : Nat) (c : Ctx)
    (hb : c.mode = .cruby ∨ (-10000000000000 ≤ y ∧ y ≤ 10000000000000 ∧ -10000000000000 ≤ m ∧ m ≤ 10000000000000 ∧
      -10000000000000 ≤ d ∧ d ≤ 10000000000000)) (st : St) :
    table ms (k + 1) "gregorian_to_jd" [.int y, .int m, .int d] c st = (.ok (.int (g2jd y m d)), st) := by
  refine table_call_pure' (m := DateJd.«gregorian_to_jd») rfl rfl ?_
  rw [DateJd.Code.«gregorian_to_jd_eq»]
  have hp : DateJd.«gregorian_to_jd».params = ["y", "m", "d"] := rfl
  rcases hb with hc | ⟨h1, h2, h3, h4, h5, h6⟩ <;> by_cases hm2 : m ≤ 2 <;>
    simp (disch := first | decide | omega | exact fits_of_cruby hc _ | (apply fits_small <;> omega))
      [rubym, DateJd.Code.«gregorian_to_jd», hp, hm2, g2jd, evalBinOp_div_pos]


/-- 本体が値 `v` を返して状態 `R` の形で終わるなら、呼び出しも（ローカル変数を戻して）そうなる。 -/
theorem table_call_ex {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st R : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : ∃ st2, denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2) ∧
      { st2 with env := st.env, frames := st.frames } = R)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, R) := by
  obtain ⟨st2, h, hR⟩ := hb
  rw [table_call hf hl h hp, hR]

set_option maxRecDepth 20000 in
/-- `jd_to_gregorian(jd)` は、`jd2g jd` の年・月・日の配列を作って返す（Spinel モードでは |jd| ≤ 10^15）。 -/
theorem jd2g_call (jd : Int) (k : Nat) (c : Ctx)
    (hbd : c.mode = .cruby ∨ (-1000000000000000 ≤ jd ∧ jd ≤ 1000000000000000)) (st : St) :
    table ms (k + 1) "jd_to_gregorian" [.int jd] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [ymdArr (jd2g jd)] }) := by
  have hp : DateJd.«jd_to_gregorian».params = ["jd"] := rfl
  refine table_call_ex (m := DateJd.«jd_to_gregorian») rfl rfl ?_
  rw [DateJd.Code.«jd_to_gregorian_eq»]
  obtain ⟨a, ha⟩ : ∃ a, a = jd + 32044 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (4 * a + 3) / 146097 := ⟨_, rfl⟩
  obtain ⟨cc, hc⟩ : ∃ c, c = a - (146097 * b) / 4 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (4 * cc + 3) / 1461 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = cc - (1461 * d) / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (5 * e + 2) / 153 := ⟨_, rfl⟩
  rw [jd2g_eq jd a b cc d e m ha hb hc hd he hm]
  have hc0 : 0 ≤ cc ∧ cc ≤ 36524 := by omega
  have hd0 : 0 ≤ d ∧ d ≤ 99 := by omega
  have he0 : 0 ≤ e ∧ e ≤ 365 := by omega
  have hm0 : 0 ≤ m ∧ m ≤ 11 := by omega
  rcases hbd with hcr | ⟨h1, h2⟩
  · simp -implicitDefEqProofs (disch := first | decide | exact fits_of_cruby hcr _)
      [rubym, DateJd.Code.«jd_to_gregorian», hp, evalBinOp_div_pos, ymdArr, arrLit, allocO, ← ha, ← hb, ← hc, ← hd, ← he, ← hm]
  · have hb0 : -10000000000000 ≤ b ∧ b ≤ 10000000000000 := by omega
    simp -implicitDefEqProofs (disch := first | decide | omega | (apply fits_small <;> omega))
      [rubym, DateJd.Code.«jd_to_gregorian», hp, evalBinOp_div_pos, ymdArr, arrLit, allocO, ← ha, ← hb, ← hc, ← hd, ← he, ← hm]


/-- **`jd_roundtrip(jd)` は jd を返す**（通日 → 年月日 → 通日。途中で年月日の配列を1つ作る）。
Spinel モードでは |jd| ≤ 10^15（途中の値が int64 に収まる）。 -/
theorem jd_roundtrip_call (jd : Int) (k : Nat) (c : Ctx)
    (hbd : c.mode = .cruby ∨ (-1000000000000000 ≤ jd ∧ jd ≤ 1000000000000000)) (st : St) :
    table ms (k + 2) "jd_roundtrip" [.int jd] c st =
      (.ok (.int jd), { st with heap := st.heap ++ [ymdArr (jd2g jd)] }) := by
  have hp : DateJd.«jd_roundtrip».params = ["jd"] := rfl
  refine table_call_ex (m := DateJd.«jd_roundtrip») rfl rfl ?_
  rw [DateJd.Code.«jd_roundtrip_eq»]
  have hg := g2jd_call (jd2g jd).1 (jd2g jd).2.1 (jd2g jd).2.2 k c (by
    rcases hbd with h | ⟨h1, h2⟩
    · exact .inl h
    · have := jd2g_bound jd h1 h2; right; omega)
  have hlit : ∀ i : Int, 0 ≤ i → i ≤ 2 → Fits c.mode i := fun i h0 h1 => fits_small (by omega) (by omega)
  simp [rubym, DateJd.Code.«jd_roundtrip», hp, jd2g_call jd k c hbd, dispatch_array, arraySendO, ymdArr, arrIndex, normIndex,
    lit_run (hlit 0 (by omega) (by omega)), lit_run (hlit 1 (by omega) (by omega)), lit_run (hlit 2 (by omega) (by omega)),
    hg, g2jd_jd2g]

/-- **`civil_roundtrip(y, m, d)` は、有効な年月日なら `[y, m, d]` の配列を返す**（年月日 → 通日 → 年月日）。
Spinel モードでは |y| ≤ 10^12（途中の値が int64 に収まる）。 -/
theorem civil_roundtrip_call (y m d : Int) (hv : Valid y m d) (k : Nat) (c : Ctx)
    (hbd : c.mode = .cruby ∨ (-1000000000000 ≤ y ∧ y ≤ 1000000000000)) (st : St) :
    table ms (k + 2) "civil_roundtrip" [.int y, .int m, .int d] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [ymdArr (y, m, d)] }) := by
  have hp : DateJd.«civil_roundtrip».params = ["y", "m", "d"] := rfl
  refine table_call_ex (m := DateJd.«civil_roundtrip») rfl rfl ?_
  rw [DateJd.Code.«civil_roundtrip_eq»]
  have hdim : dim y m ≤ 31 := by
    simp only [dim]; repeat' split
    all_goals omega
  obtain ⟨hm1, hm2, hd1, hd2⟩ := hv
  have hg := g2jd_call y m d k c (by rcases hbd with h | h; exact .inl h; right; omega)
  have hj := jd2g_call (g2jd y m d) k c (by
    rcases hbd with h | ⟨h1, h2⟩
    · exact .inl h
    · right; simp only [g2jd]; split <;> omega)
  simp [rubym, DateJd.Code.«civil_roundtrip», hp, hg, hj, jd2g_g2jd y m d ⟨hm1, hm2, hd1, hd2⟩]

/-- **`jd_to_gregorian(jd)` の結果の年月日を `valid_civil?` に渡すと true**（`jd2g_valid` を Ruby のメソッドで言い直したもの）。 -/
theorem jd_to_gregorian_valid_call (jd : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 3) "valid_civil?" [.int (jd2g jd).1, .int (jd2g jd).2.1, .int (jd2g jd).2.2] c st = (.ok (.bool true), st) := by
  rw [valid_call]
  simp [jd2g_valid jd]

/-- **date_jd.rb の `valid_civil?(y, m, d)` は、有効な年月日かどうかを出力する**（どちらのモードでも、どんな整数でも）。 -/
theorem valid_civil_rb (m : IntMode) (y mo d : Int) (hm : m = .cruby ∨ (-1000000000000 ≤ y ∧ y ≤ 1000000000000 ∧
      -1000000000000 ≤ mo ∧ mo ≤ 1000000000000 ∧ -1000000000000 ≤ d ∧ d ≤ 1000000000000)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgram defs [("valid_civil?", [y, mo, d])]) = expectedLines [.bool (decide (Valid y mo d))] :=
  callsProgram_correct m defs [("valid_civil?", [y, mo, d])] [.bool (decide (Valid y mo d))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx
      rcases hm with h | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact .inl h
      · rcases hx with rfl | rfl | rfl <;> exact fits_small (by omega) (by omega))
    ⟨3, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      exact valid_call y mo d k' _ st) .nil⟩

/-! ### プログラム全体: 呼び出しがヒープにオブジェクトを作ってもよい版 -/

/-- `denoteTop_calls` の、呼び出しがヒープを変えてもよい版（出力と値だけを決める）。 -/
theorem denoteTop_calls_heap (mode : IntMode) (ms : Methods) (k : Nat) :
    ∀ (calls : List (String × List Int)) (vs : List Value) (st : St),
      (∀ fx ∈ calls, ∀ x ∈ fx.2, Fits mode x) → (∀ v ∈ vs, v.isObj = false) →
      Forall₂ (fun (fx : String × List Int) v => ∀ st, ∃ h : Heap,
          table ms k fx.1 (fx.2.map Value.int) { mode := mode, fuel := k } st = (.ok v, { st with heap := h }))
        calls vs →
      ∃ h : Heap, denoteTop k ms (calls.map fun fx => .expr (.puts [.call fx.1 (fx.2.map Expr.int)])) { mode := mode, fuel := k } st =
        (.ok (), { st with out := (vs.map (Value.putsLine · ++ "\n")).reverse ++ st.out, heap := h })
  | [], [], st, _, _, .nil => ⟨st.heap, by simp [denoteTop]⟩
  | fx :: calls, v :: vs, st, hl, ho, .cons hv hr => by
    obtain ⟨h1, hv1⟩ := hv st
    obtain ⟨h2, ih⟩ := denoteTop_calls_heap mode ms k calls vs
      { st with heap := h1, out := [v.putsLine ++ "\n"] ++ st.out }
      (fun gx hg => hl gx (by simp [hg])) (fun w hw => ho w (by simp [hw])) hr
    refine ⟨h2, ?_⟩
    simp only [List.map_cons, denoteTop_expr, denote_puts, denoteArgs_cons, denote_call,
      denoteArgs_ints (c := { mode := mode, fuel := k }) fx.2 (hl fx (by simp)), bindO_ok, hv1, denoteArgs_nil,
      puts_run (show [v].any Value.isObj = false by simp [ho v (by simp)])]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append] at ih ⊢
    rw [ih]
    simp

/-- `callsProgram_correct` の、呼び出しがヒープにオブジェクトを作ってもよい版。 -/
theorem callsProgram_correct_heap (mode : IntMode) (ds : List MethodDef) (calls : List (String × List Int))
    (vs : List Value) (hl : ∀ fx ∈ calls, ∀ x ∈ fx.2, Fits mode x)
    (hv : ∃ N, ∀ k, N ≤ k →
      Forall₂ (fun (fx : String × List Int) v => ∀ st, ∃ h : Heap,
        table ds.reverse k fx.1 (fx.2.map Value.int) { mode := mode, fuel := k } st = (.ok v, { st with heap := h }))
        calls vs)
    (ho : ∀ v ∈ vs, v.isObj = false := by simp) (hdefs : ds.all topDefOk = true := by decide +kernel)
    (hh : mode = .cruby ∨ ds.any MethodDef.hasHandler = false ∨ (callsProgram ds calls).hasBigLit = false := by
      first | exact .inr (.inl (by decide +kernel)) | exact .inr (.inr (by decide +kernel)) | exact .inl rfl) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel (callsProgram ds calls) = expectedLines vs := by
  refine (runDenote_correct mode _ _ (by simp [expectedLines])).2 ?_
  obtain ⟨N, hN⟩ := hv
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h, hd⟩ := denoteTop_calls_heap mode _ k calls vs _ hl ho (hN k hk)
  rw [← callsProgram_hasHandler ds calls, callsProgram] at hh
  rw [runDenote_eq, callsProgram, denoteTop_defs _ _ _ _ hdefs, List.append_nil, hd]
  simp only [toRunResult, RunResult.adjust_of_ok hh, expectedLines, St.stdout, List.reverse_reverse, Option.bind_none, ite_self,
    List.append_nil, Option.map_none]

/-- **date_jd.rb の `jd_roundtrip(jd)` は jd を出力する**（通日 → 年月日 → 通日。CRuby モードではどんな整数 jd でも、
Spinel モードでは |jd| ≤ 10^15）。 -/
theorem jd_roundtrip_rb (m : IntMode) (jd : Int)
    (hm : m = .cruby ∨ (-1000000000000000 ≤ jd ∧ jd ≤ 1000000000000000)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgram defs [("jd_roundtrip", [jd])]) = { stdout := toString jd ++ "\n", error := none } := by
  have h := callsProgram_correct_heap m defs [("jd_roundtrip", [jd])] [.int jd]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx
      rcases hm with h | ⟨h1, h2⟩
      · exact .inl h
      · exact fits_small (by omega) (by omega))
    ⟨2, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact ⟨_, jd_roundtrip_call jd k' _ hm st⟩) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp [expectedLines]

end SpinelSem.Specs.DateJd
