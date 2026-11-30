# 段階10: && / || / ! / and / or / not（短絡評価と truthy の判定。docs/decisions/2026-12-01-logic-case.md）
def f(x)
  puts "f#{x}"
  x
end

puts(f(1) && f(2))
puts(f(nil) && f(2))
puts(f(false) && f(2))
puts(f(false) || f(3))
puts(f(4) || f(5))
puts(f(nil) || f(nil))
puts(!f(1))
puts(!nil)
puts(!0)
puts(not(true))
puts(false && (1 / 0))
puts(true || (1 / 0))
a = 10 and puts "and"
b = (nil or 9)
puts b
puts(1 < 2 && 3 > 4)
puts((x = 5) && x)
puts("s" && "t")
puts(nil || "default")
puts(!!"str")
