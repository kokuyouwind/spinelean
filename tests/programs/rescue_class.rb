# rescue とクラス・lambda・引数の数のエラー（段階39）
class Acc
  attr_reader :n
  def initialize(n)
    raise ArgumentError, "negative" if n < 0
    @n = n
  end
  def add(k)
    @n += k
    raise RangeError, "too big" if @n > 10
    @n
  rescue RangeError => e
    @n = 10
    e.message
  end
end
a = Acc.new(1)
puts a.add(3)
puts a.add(30)
puts a.n
begin
  Acc.new(-1)
rescue ArgumentError => e
  puts e.message
end
pr = lambda { |x| raise TypeError, "lam #{x}" }
begin
  pr.call(1)
rescue TypeError => e
  puts e.message
end
def run_proc
  q = proc { |x| x * 2 }
  q.call(3)
end
puts run_proc
def lam_arity
  l = lambda { |x, y| x }
  l.call(1)
rescue ArgumentError => e
  e.message
end
puts lam_arity
def arity2(a, b = 1)
  a
end
begin
  arity2(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
x = 10
y = begin
  x = 20
  raise "r"
rescue
  x
end
puts y
