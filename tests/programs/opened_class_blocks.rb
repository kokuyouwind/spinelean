# 開いた Integer・Float・String に足したメソッドを、ブロックつきで呼ぶ形。受け手は、同じ名前のメソッドを持つ
# クラスのオブジェクトにも、メソッドを持たない値にもなる
class Integer
  def walk(k = 1)
    return to_enum(:walk, k) unless block_given?
    i = 0
    while i < k
      yield i, self
      i += 1
    end
    :done
  end

  def add_two(a, b) = a + b

  def pairs
    walk(2) { |i, s| yield i + s }
  end
end

class Float
  def walk(k = 1) = yield(self * k)
end

class String
  def walk = yield(self + "!")

  def fill(k)
    self << yield(k)
    self
  end
end

class Walker
  def walk(k = 9) = yield(k, :own)
end

def visit(o)
  o.walk { |x, y| p [x, y]; x }
end

[3, 2.5, Walker.new].each do |o|
  p visit(o)
  p o.walk(2) { next 5 }
  p o.walk { |x| p x; break 77 }
end
p visit("a")
p 4.pairs { |z| p z }

def report
  yield
rescue ArgumentError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end
report { 4.add_two(1) { 2 } }
report { p 4.add_two(1, 2) { 3 } }
report { nil.walk { 1 } }
report { [1].walk { 1 } }
report { :a.walk { 1 } }

# 受け手、引数の順に1回ずつ評価する
x = 0
p((x += 1).walk(x += 1) { |i, s| p [i, s] })

# 本体の return は、呼び出したメソッドから抜ける
def leave = 4.walk { return 12 }
p leave

# 書き換えできる String は、同じオブジェクトのまま渡る
s = +"ab"
t = s
p s.fill(3) { |k| "#{k}" }, t, s.equal?(t)
