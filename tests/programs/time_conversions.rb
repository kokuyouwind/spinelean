# Time を数にする Kernel の関数（docs/decisions/2026-12-25-time-values.md）。代わりのクラスで読む

t = Time.at(3.5).utc
puts t.strftime("%s")
[t, 2].each { |x| p Float(x) }
p Integer("12"), format("%d %s", 5, t.to_i), "%s|%05.1f" % [t.year, t.to_f]
n = t - Time.at(1).utc
puts "%.2f" % n
puts format("%<a>d", a: 3)
