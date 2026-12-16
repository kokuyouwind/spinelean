import SpinelSem.TimeOps

/-!
# Time（UTC）の暦の計算の補題（docs/decisions/2026-12-16-time-utc.md）

`TimeOps.civilFromDays`（日数 → 年月日）と `daysFromCivil`（年月日 → 日数）が、広い範囲の日数で互いに逆になること、
エポックと閏日の具体値を `decide +kernel` で確かめる。
-/

namespace SpinelSem.TimeOps

/-- 日数 -500〜+1500（1968 年ごろから 1974 年ごろ。閏年の 1972 を含む）のどの日でも、年月日にして日数に戻すと元に戻る。 -/
theorem civil_roundtrip_range :
    (List.range 2000).all (fun i =>
      let z : Int := (i : Int) - 500
      let c := civilFromDays z
      daysFromCivil c.1 c.2.1 c.2.2 == z) = true := by
  decide +kernel

/-- エポックは 1970-01-01（木曜）。 -/
theorem parts_epoch :
    (parts 0).year = 1970 ∧ (parts 0).mon = 1 ∧ (parts 0).day = 1 ∧ (parts 0).wday = 4 ∧ (parts 0).yday = 1 := by
  decide +kernel

/-- 2024-02-29 13:45:59 UTC のナノ秒と、そこから取り出す値。 -/
theorem fromCivil_leap_day : fromCivil 2024 2 29 13 45 59 = 1709214359 * nsPerSec := by decide +kernel

theorem parts_leap_day :
    (parts (1709214359 * nsPerSec)).year = 2024 ∧ (parts (1709214359 * nsPerSec)).mon = 2 ∧
    (parts (1709214359 * nsPerSec)).day = 29 ∧ (parts (1709214359 * nsPerSec)).hour = 13 ∧
    (parts (1709214359 * nsPerSec)).min = 45 ∧ (parts (1709214359 * nsPerSec)).sec = 59 ∧
    (parts (1709214359 * nsPerSec)).wday = 4 ∧ (parts (1709214359 * nsPerSec)).yday = 60 := by
  decide +kernel

/-- 1秒前のエポックは 1969-12-31 23:59:59（負の時刻も床で分ける）。 -/
theorem parts_before_epoch :
    (parts (-nsPerSec)).year = 1969 ∧ (parts (-nsPerSec)).mon = 12 ∧ (parts (-nsPerSec)).day = 31 ∧
    (parts (-nsPerSec)).hour = 23 ∧ (parts (-nsPerSec)).min = 59 ∧ (parts (-nsPerSec)).sec = 59 := by
  decide +kernel

/-- `Time.utc(2000, 4, 31)` のように月の長さを超えた日は翌月に繰り越す（Ruby も 5月1日）。 -/
theorem fromCivil_day_overflow : fromCivil 2000 4 31 0 0 0 = fromCivil 2000 5 1 0 0 0 := by decide +kernel

end SpinelSem.TimeOps
