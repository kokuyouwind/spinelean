# 段階10: 複合代入（x op= e・x ||= e・x &&= e。ローカル変数・インスタンス変数・attr_accessor・配列の要素）
class Counter
  attr_accessor :n

  def initialize
    @n = 0
    @hits = nil
  end

  def bump(k)
    @n += k
    @hits ||= 0
    @hits += 1
    @hits
  end
end

c = Counter.new
c.bump(3)
puts c.bump(4)
puts c.n
c.n *= 2
puts c.n
puts(c.n -= 1)
a = [1, 2, 3]
i = 1
a[i] += 10
a[0] -= 5
puts a[1]
puts a[0]
puts(a[2] *= 2)
x = 7
x /= 2
puts x
x %= 2
puts x
y = nil
y ||= 7
puts y
y ||= 8
puts y
z = 5
z &&= z + 1
puts z
w = nil
w &&= 3
puts w
s = "a"
s += "b"
puts s
t = 0
[1, 2, 3].each { |v| t += v }
puts t
f = proc { |v| t += v }
f.call(10)
puts t
