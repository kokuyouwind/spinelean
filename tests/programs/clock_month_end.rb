# input: {}
# input: {"args": ["now"], "clock": [1835481599999999999]}
# input: {"args": ["now"], "clock": [1861919999999999999]}
# いま（UTC）の月の最後の日を、時計の値によらず正しく出す（docs/decisions/2026-12-25-current-time-input.md）

def month_end(now)
  year = now.month == 12 ? now.year + 1 : now.year
  Time.utc(year, now.month % 12 + 1, 1) - 86400
end

if ARGV.empty?
  puts "usage: clock_month_end now"
else
  now = Time.now.utc
  last = month_end(now)
  p last.month == now.month
  p last.day >= now.day
  p (last + 86400).day
end
