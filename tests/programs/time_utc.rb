# Time（UTC）の作り方・取り出し・算術・比較・表示（docs/decisions/2026-12-16-time-utc.md）
t = Time.at(0).utc
p t
puts t
p t.year
p t.month
p t.day
p t.hour
p t.min
p t.sec
p t.wday
p t.yday
p t.utc?
p t.zone
p t.to_i
p t.usec
p t.nsec
p t.thursday?
p t.sunday?
p t.ctime
p t.iso8601
p t.xmlschema(3)
p t.to_a

u = Time.utc(2024, 2, 29, 13, 45, 59)
p u
p u.to_i
p u.wday
p u.yday
p u.ctime
puts "#{u}"
p Time.gm(2000, 1, 1).to_i
p Time.utc(1969, 12, 31, 23, 59, 59).to_i
p Time.utc(1969, 12, 31, 23, 59, 59).year
p Time.utc(2000).to_a

v = u + 86400
p v
p v - u
p u - v
p v - 3600
p u < v
p u == Time.utc(2024, 2, 29, 13, 45, 59)
p u <=> v
p v <=> u
p u <=> u
p u.eql?(Time.utc(2024, 2, 29, 13, 45, 59))
p u.between?(u, v)
p u.clamp(v, v)

w = Time.at(1, 500000).utc
p w
p w.usec
p w.nsec
p w.round
p w.floor
p w.ceil
p w.round(1)
p Time.at(5, 1500, :millisecond).utc
p w.to_f
p (w + 1) - w
p Time.at(1_000_000_000).utc
p Time.at(-1).utc
p Time.at(86399).utc.hour
