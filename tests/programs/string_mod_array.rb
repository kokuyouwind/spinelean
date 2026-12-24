# 配列を渡す String#%（docs/decisions/2026-12-24-binary-keys-symbols.md）
s = +"<%s>"
s << "%05d"
p s % ["a", 3]
p "%d-%d" % [1, 2]
a = [1.5, +"q"]
p "%.2f %s" % a
p "x%%" % []
p("%d %d" % [1]) rescue p $!.class
p("%s" % [nil])
p("%-5s|" % ["ab"])
