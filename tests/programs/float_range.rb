# 段階97: Float の Range（docs/decisions/2026-12-05-float-range.md）

INF = 1.0 / 0
NAN = 0.0 / 0

r = 1.0..2.0
q = 0.5...3
m = 1..2.5
puts r
p q
p m
puts "#{r} #{q.inspect}"
p [r, q]

# include?・member?・cover?・===
p r.include?(1.5)
p r.include?(2.0)
p (1.0...2.0).include?(2.0)
p r.member?(1)
p r.cover?(2)
p r.cover?(3)
p r === 1.25
p q.include?(2.999)
p q.include?(3)
p m.include?(2.5)
p m.include?(2.6)
p r.include?("a")
p r.include?(nil)
p (1.0..INF).include?(1e300)
p (-INF..0.0).include?(-1)
p (0.0..1.0).include?(-0.0)

# begin・end・first・last・exclude_end?・min・max
p r.begin
p r.end
p r.first
p r.last
p (0.5...3).last
p q.exclude_end?
p r.min
p r.max
p m.min
p m.max
p (1.0..2).max
p (2.0..1.0).min
p (2.0..1.0).max
p (1.0...1.0).min
p (1.0..1.0).min
p (3.0...1.0).max
p (1.0...1).max
begin
  p (1.0...2.0).max
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p (0.5...1).max
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end

# ==・!=
p r == (1.0..2.0)
p r == (1..2)
p (1..2) == r
p r == (1.0...2.0)
p r != (1.0...2.0)
p (0.0..1.0) == (-0.0..1.0)
p r == 1.0
p 1.0 == r

# NaN の端
begin
  x = NAN..1.0
  p x
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  x = 1..NAN
  p x
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end

# step
r.step(0.5) { |x| p x }
(0.0...1.0).step(0.25) { |x| p x }
(1.0..2.0).step(1) { |x| p x }
(1..2.5).step(0.5) { |x| p x }
(2.0..1.0).step(-0.5) { |x| p x }
(1.0..2.0).step(-0.5) { |x| p x }
p r.step(0.5) { |x| x }
p (0.1..0.5).step(0.1).to_a
p (1.0..2.0).step(0.5).map { |x| x * 2 }
p (1.0..2.0).step(0.5).size
p (1.0..2.0).step(0.5).uniq
p ((0.0..1.0) % 0.25).to_a
begin
  r.step(0.0) { |x| p x }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end

# 繰り返すメソッドは TypeError
begin
  r.each { |x| p x }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.map { |x| x }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.to_a
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.uniq
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.sum
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.count
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.size
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.first(2)
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.select { |x| x > 1 }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.find { |x| x > 1 }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.tally
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  p r.inject { |a, b| a + b }
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end

# case/when の Float の範囲
[-1, 0, 0.25, 0.5, 1, 1.5, 2.5, 3].each do |v|
  case v
  when -0.5...0.5 then puts "low"
  when 0.5..1 then puts "mid"
  when 1...2.5 then puts "high"
  when 2.5..2.5 then puts "top"
  else puts "out"
  end
end
