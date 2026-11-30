# 段階10: case/when（Integer と String のリテラルのパターン。docs/decisions/2026-12-01-logic-case.md）
def g(x)
  puts "g#{x}"
  x
end

def kind(n)
  case n
  when 0 then "zero"
  when 1, 2, 3 then "small"
  when -1 then "minus one"
  when "x" then "str"
  else "big"
  end
end

puts kind(0)
puts kind(2)
puts kind(-1)
puts kind(9)
puts kind("x")
puts kind(nil)
puts kind(2.0)
puts kind(true)
puts kind("2")
r = case g(5)
    when 1 then "one"
    when 5 then "five"
    end
puts r
r2 = case 3
     when 1 then "a"
     end
puts r2

def word(s)
  case s
  when "a", "b"
    1
  when "c"
    2
  else
    3
  end
end

puts word("b") + word("c") + word("zz") + word(1)
i = 0
while i < 3
  case i % 2
  when 0 then puts "even"
  else puts "odd"
  end
  i += 1
end
puts(case 7 when 7 then end)
