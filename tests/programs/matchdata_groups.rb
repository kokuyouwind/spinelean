# MatchData の組の取り出し: values_at の名前・Range・何個でもの引数、[] の Range、deconstruct_keys
def report
  p yield
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end

m = /(?<yr>\d+)-(?<mo>\d+)(?<day>-\d+)?/.match("on 2026-12.")
p m.values_at(:yr, "mo", 0, -1, 7)
p m.values_at
p m.values_at(1..2, 0, 2.., ..1, 2...2)
p m.values_at(1..9)
p m.values_at(1.9, 2..2.5)
report { m.values_at(-9..1) }
report { m.values_at(0, :nosuch) }
report { m.values_at(nil) }
report { m.values_at(2**70) }

p m[1..2], m[1...3], m[..1], m[2..], m[-2..], m[4..], m[9..], m[-9..]
p m[1, 2], m[4, 1], m[5, 1], m[-9, 1], m[1, -1]
p m[1.5], m["yr"], m[:day]
report { m[true] }
report { m[2**70] }
report { m[-(2**70)] }

p m.deconstruct_keys(nil)
p m.deconstruct_keys([:mo, :yr])
p m.deconstruct_keys([:mo, :nosuch, :yr])
p m.deconstruct_keys([:mo, :nosuch, :yr, :day])
p m.deconstruct_keys([])
report { m.deconstruct_keys([:mo, "yr"]) }
report { m.deconstruct_keys("mo") }
report { m.deconstruct_keys(1) }
p(/a/.match("a").deconstruct_keys(nil))

case m
in { yr:, mo: "12" => month } then p [yr, month]
end

case /(\w)(\w)/.match("hi")
in [a, b] then p [a, b]
end
