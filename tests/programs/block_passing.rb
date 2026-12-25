# & で渡す値と、組み込みのメソッドと同じ名前の自作のメソッドに渡すブロック（docs/decisions/2026-12-25-block-passing.md）
class Own
  def tap(&blk) = [:tap, blk.call(1, 2)]
  def size(&blk) = blk ? blk.call : 0
  def eql?(other, &b) = b ? b.call(other) : false
end

p Own.new.tap { |a| a }
5.tap { |x| p x }
[1, 2].tap { |a| p a }
[Own.new, [1, 2], "abc", { a: 1 }].each { |v| p(v.size { 7 }) }
def pass_eql(r, a, &b) = r.eql?(a, &b)
p [Own.new, 2, 2.0, nil].map { |x| pass_eql(x, 2) { |v| v * 2 } }

# 引数が2つの lambda は、Hash の map ではキーと値を分けて受け取る
pair = ->(k, v) { [v, k] }
p({ a: 1 }.map(&pair))

# Hash の min・max・inject
def least(h, &b) = h.min(&b)
def most(h, n, &b) = h.max(n, &b)
h = { a: 3, b: 1, c: 2 }
p least(h) { |x, y| x[1] <=> y[1] }, most(h, 2) { |x, y| x[1] <=> y[1] }, least(h)
p({ 1 => 1, 2 => 3 }.inject(&:concat))
