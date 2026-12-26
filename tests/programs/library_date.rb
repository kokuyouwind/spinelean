# require "date" の Date と、値として使う require のテスト（docs/decisions/2026-12-25-require-date.md）
require "date"

def due(from, months)
  day = from >> months
  day += 1 while day.saturday? || day.sunday?
  day
end

start = Date.new(2026, 1, 31)
[1, 2, 13].each { |n| puts due(start, n).to_s }
puts start.strftime("%Y/%m/%d %a"), (Date.new(2026, 3, 1) - start).to_i
puts Date.new(1582, 10, 4).next_day, Date.new(2024, -1, -1).yday, Date.new(2021, 1, 3).cweek
puts Date.valid_date?(2023, 2, 29), Date.leap?(2024), Date.parse("2024-02-29") == Date.new(2024, 2, 29)
begin
  Date.new(2023, 2, 29)
rescue Date::Error => e
  puts e.message
end
begin
  require "no_such_library"
rescue LoadError => e
  puts e.message
end
