# strftime・時差のある Time・端数のある秒・文字列から作る Time（docs/decisions/2026-12-25-time-values.md）
require "time"

t = Time.new(2024, 2, 29, 23, 59, 59.5, "+09:00")
puts t.strftime("%Y-%m-%d %H:%M:%S.%L %z %a %-d/%-m %j %I%p"), t.inspect, t.iso8601(3), t.utc_offset
puts (t + 1).inspect, (t - 86_400).to_s, (t + Rational(1, 3)).nsec, t.round.to_s
u = t.getutc
puts u, u == t, u.eql?(t), t.hash == u.hash, (t <=> u + 1), u.to_a.inspect
puts t.localtime("-03:30").to_s, t.hour

# 年の端・うるう年・エポックの前
[Time.utc(1900, 2, 28), Time.utc(2000, 2, 28), Time.utc(-1, 12, 31), Time.utc(9999, 12, 31), Time.at(-86_401).utc].each do |d|
  n = d + 86_400
  puts n.strftime("%F %G-W%V-%u %U %y %C"), n.yday
end
puts Time.at(-0.25).utc.inspect, Time.at(0, -1, :nsec).utc.inspect, Time.at(1.1).utc.nsec

puts Time.new("2024-12-31 23:59:59.25Z").inspect, Time.iso8601("2024-12-31T23:59:60+09:00"), Time.parse("2024-02-29 01:02:03 -0330").httpdate
puts Time.utc("2024", "Feb", "08").rfc2822

# 範囲の外
[[2024, 13], [2024, 1, 0], [2024, 1, 1, 25], [2024, 1, 1, 0, 60], [2024, 1, 1, 0, 0, 61], ["2024", "1x"]].each do |xs|
  puts Time.utc(*xs)
rescue ArgumentError => e
  puts "#{xs.inspect}: #{e.message}"
end
["+24:00", "+9:00", "Q1"].each do |z|
  puts Time.new(2024, 1, 1, 0, 0, 0, z)
rescue ArgumentError => e
  puts e.message
end

def kind(x)
  case x
  when Time then x.strftime("%H時")
  when Integer then "数"
  else "ほか"
  end
end
puts kind(Time.at(0, in: "+09:00")), kind(3), kind(nil), t.class, t.is_a?(Comparable)

case Time.utc(2024, 5, 6, 7)
in { year:, month: 5 => m, hour: }
  p [year, m, hour]
end
