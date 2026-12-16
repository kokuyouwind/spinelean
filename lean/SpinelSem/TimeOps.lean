namespace SpinelSem

/-!
# Time（UTC）の暦の計算（docs/decisions/2026-12-16-time-utc.md）

意味論の Time は、エポック（1970-01-01 00:00:00 UTC）からの経過ナノ秒（`Int`）を持つ。このファイルは、その値から年月日・時分秒・
曜日・通算日を取り出す計算と、`Time.utc(年, 月, ...)` が逆に経過ナノ秒を作る計算、表示用の文字列を置く。
暦は先発グレゴリオ暦（CRuby の Time も同じ）。`Int` の `/`・`%` は割る数が正なら床除算・非負の余りなので、負の時刻もそのまま扱える。
-/

namespace TimeOps

/-- 1秒のナノ秒。 -/
def nsPerSec : Int := 1000000000

/-- エポックからの日数 → （年, 月, 日）。Howard Hinnant の `civil_from_days`。 -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

/-- （年, 月, 日）→ エポックからの日数。日が月の長さを超えても翌月以降に繰り越す（`Time.utc(2000, 4, 31)` は 5月1日）。 -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y % 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- 経過ナノ秒から取り出す各部分（UTC）。 -/
structure Parts where
  year : Int
  mon : Int
  day : Int
  hour : Int
  min : Int
  sec : Int
  /-- 0 = 日曜 -/
  wday : Int
  /-- 1月1日が 1 -/
  yday : Int
  /-- 秒未満のナノ秒（0 以上 10^9 未満） -/
  nsec : Int

def parts (ns : Int) : Parts :=
  let secs := ns / nsPerSec
  let days := secs / 86400
  let sod := secs % 86400
  let (y, m, d) := civilFromDays days
  { year := y, mon := m, day := d, hour := sod / 3600, min := sod % 3600 / 60, sec := sod % 60,
    wday := (days + 4) % 7, yday := days - daysFromCivil y 1 1 + 1, nsec := ns % nsPerSec }

/-- `Time.utc(年, 月, 日, 時, 分, 秒)` の経過ナノ秒（範囲の検査は呼ぶ側）。 -/
def fromCivil (y m d h mi s : Int) : Int := (daysFromCivil y m d * 86400 + h * 3600 + mi * 60 + s) * nsPerSec

/-- 0 を左に足して幅 `w` にした10進数（`n` は 0 以上）。 -/
def pad (w : Nat) (n : Int) (c : Char := '0') : String :=
  let s := toString n
  String.mk (List.replicate (w - s.length) c) ++ s

def wdayAbbr (i : Int) : String :=
  (["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].getD (i % 7).toNat "")

def monAbbr (i : Int) : String :=
  (["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].getD (i - 1).toNat "")

/-- 年が 0〜9999 に入るか（表示が `%04d` の形に収まる範囲。外は意味論の対象外にする）。 -/
def yearShown (p : Parts) : Bool := decide (0 ≤ p.year ∧ p.year ≤ 9999)

def dateStr (p : Parts) : String := pad 4 p.year ++ "-" ++ pad 2 p.mon ++ "-" ++ pad 2 p.day
def timeStr (p : Parts) : String := pad 2 p.hour ++ ":" ++ pad 2 p.min ++ ":" ++ pad 2 p.sec

/-- `Time#to_s`（UTC）。 -/
def toS (p : Parts) : String := dateStr p ++ " " ++ timeStr p ++ " UTC"

/-- 秒未満の10進の小数（9桁）の末尾の 0 を取ったもの。 -/
def fracTrim (nsec : Int) : String :=
  String.mk (((pad 9 nsec).toList.reverse.dropWhile (· == '0')).reverse)

/-- `Time#inspect`（UTC）: 秒未満があれば小数をつける。 -/
def inspectStr (p : Parts) : String :=
  dateStr p ++ " " ++ timeStr p ++ (if p.nsec = 0 then "" else "." ++ fracTrim p.nsec) ++ " UTC"

/-- `Time#ctime`・`asctime`: `Thu Jan  1 00:00:00 1970`。 -/
def ctimeStr (p : Parts) : String :=
  wdayAbbr p.wday ++ " " ++ monAbbr p.mon ++ " " ++ pad 2 p.day ' ' ++ " " ++ timeStr p ++ " " ++ pad 4 p.year

/-- `Time#xmlschema(n)`・`iso8601(n)`（UTC）: 小数は n 桁（切り捨て）。 -/
def xmlschemaStr (p : Parts) (n : Nat) : String :=
  let frac := (pad 9 p.nsec) ++ String.mk (List.replicate (n - 9) '0')
  dateStr p ++ "T" ++ timeStr p ++ (if n = 0 then "" else "." ++ String.mk (frac.toList.take n)) ++ "Z"

end TimeOps

end SpinelSem
