# グレゴリオ暦の年月日と通日（ユリウス通日、Julian Day Number）の変換を spinelean の Ruby で書いたもの
# （実証: 暦の往復。docs/roadmap.md の L0）。
# 出どころ: Spinel の packages/date/date/core.rb（commit 2814693f6e86b5c0427d9e7a0a7464eba462c64f、MIT ライセンス。
# ruby/date の pure Ruby 版、Feature #21264）の internal_gregorian_leap?・days_in_month_gregorian・
# internal_valid_civil?（グレゴリオ暦の枝）・gregorian_to_jd・jd_to_gregorian。
#
# 変えたところ:
# - Date のクラスメソッド（class << self の中）を、トップレベルのメソッドにした（名前の internal_ と _gregorian を外した）
# - days_in_month の定数 DAYS_IN_MONTH_GREGORIAN[m]（定数は L1）を case/when にした（1〜12 の月で同じ値）
# - valid_civil? は internal_valid_civil? のグレゴリオ暦の枝だけにした。元は is_a?(Numeric) と to_i（L1）、
#   負の月と負の日（末尾から数える）、改暦の境目 sg を扱うが、ここでは扱わない。true / false を返す（元は通日か nil）
# - jd_to_gregorian の x.div(n) を x / n にした（Integer どうしでは同じ床除算）
# - 往復を確かめる jd_roundtrip・civil_roundtrip を足した（元にはない）
#
# 仕様: lean/SpinelSem/Specs/DateJd.lean
# - 通日 → 年月日 → 通日: どんな整数の通日 jd でも gregorian_to_jd(*jd_to_gregorian(jd)) == jd
# - 年月日 → 通日 → 年月日: valid_civil?(y, m, d) なら jd_to_gregorian(gregorian_to_jd(y, m, d)) == [y, m, d]
# - jd_to_gregorian(jd) は有効な年月日（valid_civil? が true）
# Spinel モードでは値の大きさに前提を置く（途中の値が int64 に収まるように）。

def gregorian_leap?(y)
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
end

def days_in_month(y, m)
  if m == 2 && gregorian_leap?(y)
    29
  else
    case m
    when 2 then 28
    when 4, 6, 9, 11 then 30
    else 31
    end
  end
end

def valid_civil?(y, m, d)
  m >= 1 && m <= 12 && d >= 1 && d <= days_in_month(y, m)
end

# Gregorian civil (year, month, day) -> Julian Day Number
def gregorian_to_jd(y, m, d)
  if m <= 2
    y -= 1
    m += 12
  end
  a = y / 100
  b = 2 - a + a / 4
  (1461 * (y + 4716)) / 4 + (306001 * (m + 1)) / 10000 + d + b - 1524
end

# Gregorian JD -> (year, month, day)
def jd_to_gregorian(jd)
  a = jd + 32044
  b = (4 * a + 3) / 146097
  c = a - (146097 * b) / 4
  d = (4 * c + 3) / 1461
  e = c - (1461 * d) / 4
  m = (5 * e + 2) / 153
  day  = e - (153 * m + 2) / 5 + 1
  mon  = m + 3 - 12 * (m / 10)
  year = 100 * b + d - 4800 + m / 10
  [year, mon, day]
end

def jd_roundtrip(jd)
  ymd = jd_to_gregorian(jd)
  gregorian_to_jd(ymd[0], ymd[1], ymd[2])
end

def civil_roundtrip(y, m, d)
  jd_to_gregorian(gregorian_to_jd(y, m, d))
end

puts gregorian_to_jd(2027, 4, 14)
p jd_to_gregorian(2461510)
p jd_to_gregorian(2299161)
p jd_to_gregorian(0)
p jd_to_gregorian(-1000000)
puts valid_civil?(2000, 2, 29)
puts valid_civil?(1900, 2, 29)
puts valid_civil?(2027, 4, 31)
puts jd_roundtrip(-123456789)
p civil_roundtrip(-4713, 11, 24)
p civil_roundtrip(2024, 2, 29)
