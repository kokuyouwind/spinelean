# 時差を書いた Time の計算と strftime（docs/decisions/2026-12-25-time-values.md）。2月の最後の日は、3月1日の1日前。
# 仕様の証明: lean/SpinelSem/Specs/TimeLastDay.lean
def last_day(year) = (Time.new(year, 3, 1, 0, 0, 0, "+09:00") - 86_400).strftime("%d")

p last_day(2023)
p last_day(2024)
p last_day(1900)
p last_day(2000)
