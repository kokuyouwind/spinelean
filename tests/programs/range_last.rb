# 段階100: Range#last(n)（rb_int_range_last）・Integer の Range の first(n)・Array#first(n)・last(n)
p (1..10).last(3)
p (1...10).last(3)
p (1..4).last(50)
p (1..10).last(0)
p (5..1).last(2)
p (-3..-1).last(5)
p (..5).last(3)
p (...5).last(3)
p (1..2.5).last(2)
p (1..3).last
p (1...3).last
x = 10
p (1..x).last(2)
r = (1..3).last(2)
r << 7
p r
p (1..10).first(3)
p (1..4).first(50)
p (1...4).first(50)
p (5..1).first(3)
p (1..3).first(0)
a = [1, 2, 3, 4]
p a.first(2)
p a.last(2)
p a.last(9)
p a.first(0)
b = a.last(2)
b << 5
p a
p b
begin
  p (1..3).last(-1)
rescue ArgumentError => e
  puts e.message
end
begin
  p (1..).last(2)
rescue RangeError => e
  puts e.message
end
begin
  p (1.0..3).last(2)
rescue TypeError => e
  puts e.message
end
begin
  p (..2.5).last(2)
rescue TypeError => e
  puts e.message
end
begin
  p a.last(-1)
rescue ArgumentError => e
  puts e.message
end
