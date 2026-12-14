# Kernel の変換関数 Integer・Float・String・Array と、nil の to_a・to_h・nil?（docs/decisions/2026-12-14-kernel-conversions.md）
def show(v)
  p v
rescue TypeError => e
  puts "TypeError: " + e.message
end

def ti(v)
  p(Integer(v))
rescue TypeError => e
  puts "TypeError: " + e.message
rescue ArgumentError => e
  puts "ArgumentError: " + e.message
rescue FloatDomainError => e
  puts "FloatDomainError: " + e.message
end

def tf(v)
  p(Float(v))
rescue TypeError => e
  puts "TypeError: " + e.message
end

[1, -7, 2.5, -2.5, "12", " 0x1F ", "0o17", "1_000", nil, true, false, :sym, [1, 2], { a: 1 }, 1..3].each { |v| ti(v) }
[0.0 / 0, 1.0 / 0, 1e3].each { |v| ti(v) }
[1, -3, 2.5, nil, true, :sym, [1], { a: 1 }, 1..2].each { |v| tf(v) }
["12", "z"].each do |s|
  p(Integer(s, 36))
end
begin
  Integer(12, 8)
rescue ArgumentError => e
  puts e.message
end
begin
  Integer("12", 1)
rescue ArgumentError => e
  puts e.message
end
p(Integer(12, 0))
[1, 2.5, "s", nil, true, :sym, [1, [2]], { a: 1 }, 1..3, 1...1].each { |v| p(String(v)) }
s = +"ab"
t = String(s)
t << "c"
p s
[nil, [1], { a: 1, b: 2 }, 1..3, 1...1, 5, 2.5, "ab", :sym, true].each { |v| p(Array(v)) }
a = [1]
b = Array(a)
b << 2
p a
p nil.to_a, nil.to_h
x = nil.to_a
x << 1
p x, nil.to_a
[nil, 0, false, "", [], :nil].each { |v| p v.nil? }
p :abc.intern
