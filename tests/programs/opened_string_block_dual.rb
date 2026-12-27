# 開いた String・Integer のブロックを呼ぶメソッドと、同じ名前で &b を受け取るクラス。受け手のクラスで、ブロックの渡し方が分かれる
class String
  def pass(a) = yield(a, self)
end

class Integer
  def pass(a) = yield(a + self, self)
end

class Own
  def pass(*a, **k, &b) = [:own, a, k, b.nil?]
end

s = +"rr"
r = "a".pass(s) do |v, _|
  Integer("q")
rescue ArgumentError
  v
end
r << "1"
p s, r.equal?(s)
p(Own.new.pass(1) { |a, b| [a, b] })
p(3.pass(1) { |a, b| [a, b] })
