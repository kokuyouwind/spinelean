# 既定引数（段階39。docs/decisions/2026-12-02-raise-rescue-defaults.md）
def add(a, b = 10, c = a + b)
  a + b + c
end

def greet(name, greeting = "hello")
  "#{greeting}, #{name}"
end

def count_down(n, acc = 0)
  if n == 0
    acc
  else
    count_down(n - 1, acc + n)
  end
end

puts add(1)
puts add(1, 2)
puts add(1, 2, 3)
puts greet("miku")
puts greet("miku", "hi")
puts count_down(10)

begin
  add
rescue ArgumentError => e
  puts e.message
end

begin
  add(1, 2, 3, 4)
rescue ArgumentError => e
  puts e.message
end
