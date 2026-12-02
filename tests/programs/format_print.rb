# 段階49: format・sprintf・printf・String#% と print（docs/decisions/2026-12-03-format-print.md）
def row(name, qty, price)
  format("%-8s|%4d|%8.2f", name, qty, price)
end

def hex(n)
  "%04x" % n
end

puts row("apple", 3, 1.5)
puts row("melon", 12, 10.125)
puts row("kiwi", -2, 0.005)
puts hex(255)
puts hex(4096)
puts "%d/%d = %.3f" % [22, 7, 22.0 / 7]
puts sprintf("%+05d %+05d % d", 42, -42, 7)
puts format("%5.1f%%", 12.345)
puts format("[%5s][%-5s][%.2s]", "ab", "ab", "abc")
puts format("%b %o %X %x", 10, 64, 48879, 48879)
puts format("%.0f %.0f %.0f %.0f", 0.5, 1.5, 2.5, 3.5)
puts format("%.2f %.2f %.2f", 2.675, 1.005, 0.125)
puts format("%d %d", 3.99, -3.99)
puts format("%s %s %s", nil, true, 1.5)
puts format("100%%")

print "a", 1, nil, 2.5, "\n"
print "no newline", " then "
puts "puts"
print "x\n", "y\n"
printf("%03d|%s\n", 7, "seven")
i = 0
while i < 3
  print i, (i < 2 ? "," : "\n")
  i += 1
end
