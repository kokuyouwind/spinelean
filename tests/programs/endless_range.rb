# 段階99: 始まりが Integer で終わりが Float の Range のブロックなしの sum・count・size・first(n) と、
# 端のない Range（1..・..5）（docs/decisions/2026-12-05-endless-range.md）

# 1..2.5 のブロックなしの sum・count・size・first(n)
r = 1..2.5
p r.sum
p r.sum(10)
p r.count
p r.size
p r.first(1)
p r.first(5)
p r.first(0)
p (1...3.0).sum
p (1...3.0).size
p (1...3.5).count
p (3..2.5).sum
p (3..2.5).size
p (3..2.5).first(2)
p (-2..-0.5).sum
p (-2..-0.5).size
p (0..1.0e3).sum
p (0..1.0e3).size

# Integer の Range の first(n)（段階99 で入れた）
p (1..5).first(2)
p (1..5).first(10)
p (5..1).first(2)
p (5..1).first
p (1...1).first(3)
begin
  p (1..3).first(-1)
rescue ArgumentError
  puts "ArgumentError"
end

# 始まりが Float の Range は繰り返せない
begin
  p (1.0..3).sum
rescue TypeError => e
  puts "TypeError: #{e.message}"
end
begin
  p (1.0..3).first(0)
rescue TypeError => e
  puts "TypeError: #{e.message}"
end

# 終わりのない Range
en = (1..)
p en
puts en.to_s
p en.first
p en.first(3)
p (3...).first(2)
p en.begin
p en.end
p en.min
p en.size
p en.count
p en.include?(5)
p en.cover?(0)
p en === 100
p en.exclude_end?
s = 0
en.each do |i|
  break if i > 4
  s += i
end
p s
p en.find { |i| i * i > 50 }
p en.take(2)
x = (1..).each_with_index { |a, i| break a * 10 if i == 3 }
p x
t = 0
(1..).step(3) do |i|
  break if i > 10
  t += i
end
p t
p (1..) == (1..)
p (1..) == (1...)
p (1.5..).count
p (1.5..).first
begin
  p en.to_a
rescue RangeError => err
  puts "RangeError: #{err.message}"
end
begin
  p en.max
rescue RangeError => err
  puts "RangeError: #{err.message}"
end
begin
  p en.last
rescue RangeError => err
  puts "RangeError: #{err.message}"
end

# 始まりのない Range
b = (..3)
p b
p b.begin
p b.end
p b.cover?(-100)
p b.include?(3)
p (...3) === 3
p (..3.5).cover?(3)
p b.max
p (...3).max
begin
  p (...3.5).max
rescue TypeError => err
  puts "TypeError: #{err.message}"
end
p b.count
begin
  p b.min
rescue RangeError => err
  puts "RangeError: #{err.message}"
end
begin
  p b.first
rescue RangeError => err
  puts "RangeError: #{err.message}"
end
begin
  p b.sum
rescue TypeError => err
  puts "TypeError: #{err.message}"
end

# case/when の端のない範囲
def grade(n)
  case n
  when ..59 then "F"
  when 60...80 then "B"
  when 80.. then "A"
  end
end
p grade(95)
p grade(70)
p grade(10)
