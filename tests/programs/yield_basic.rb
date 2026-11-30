# 段階5: yield の細かい挙動（引数の数、値、入れ子、ブロックの変数の範囲、each の中の yield）
class Box
  def initialize(v)
    @v = v
  end

  def two
    yield 1, 2
  end

  def one_arr
    yield [5, 6]
  end

  def twice
    a = yield(@v)
    b = yield(a)
    a + b
  end

  def nested
    yield(yield(1))
  end

  def via_each(xs)
    xs.each { |x| yield x * @v }
    nil
  end

  def no_args
    yield
  end

  def ignore
    7
  end
end

bx = Box.new(10)
bx.two { |a| puts a }
bx.two { |a, b, c| puts a; puts b; puts c == nil }
bx.one_arr { |a| puts a.size }
puts bx.twice { |x| x + 1 }
puts bx.nested { |x| x + 10 }
x = 100
bx.two { |x| puts x }
puts x
s = 0
bx.via_each([1, 2, 3]) { |y| s = s + y }
puts s
puts bx.no_args { 42 }
puts bx.no_args { |q| q == nil }
puts bx.ignore { puts "never" }
k = 0
bx.twice { |z| k = k + z; z * 2 }
puts k
