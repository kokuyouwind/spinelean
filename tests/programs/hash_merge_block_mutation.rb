# merge!・update・merge のブロックと、Hash の each の途中で、受け手の Hash を書き換える（docs/decisions/2026-12-27-merge-block-mutation.md）
class Tag
  attr_reader :n

  def initialize(n) = @n = n
  def hash = @n.hash
  def eql?(other) = other.is_a?(Tag) && @n == other.n
  def inspect = "T#{@n}"
end

def try(h)
  r = yield h
  p r
rescue => e
  puts "#{e.class}: #{e.message}"
ensure
  p h
end

# 新しいキーは足せない。いまのキーを消すと、ブロックの値は入らない
try({ a: 1 }) { |h| h.update({ a: 2 }) { |_, _, _| h[:z] = 5; 3 } }
try({ a: 1, c: 1 }) { |h| h.update({ a: 2 }) { |_, _, _| h[:c] = 5; 3 } }
try({ a: 1 }) { |h| h.merge!({ a: 2, c: 4 }) { |_, _, _| h.delete(:a); 3 } }
try({ a: 1 }) { |h| h.merge!({ a: 2, c: 4 }) { |_, _, _| h.clear; 3 } }
try({ a: 1, b: 2 }) { |h| h.update({ a: 2, c: 4 }) { |_, _, _| h.shift; 3 } }
try({ a: 1 }) { |h| h.update({ a: 2, c: 4 }) { |_, _, _| h.replace({ b: 1 }); 3 } }
try({ a: 1, b: 2 }) { |h| h.update({ a: 2, b: 4 }) { |_, _, _| h.rehash; 5 } }
try({ a: 1, b: 2 }) { |h| h.update({ a: 2, b: 4 }) { |_, a, b| h.freeze; a + b } }
try({ a: 1, b: 2 }) { |h| h.update({ a: 2, b: 4 }) { |_, _, _| h.merge!({ a: 7 }) { 8 }; 5 } }
try({ a: 1, b: 2 }) { |h| h.update({ a: 2, b: 4 }) { |_, _, _| h.select! { |x, _| x == :b }; 5 } }
try({ a: 1, b: nil }) { |h| h.update({ a: 2, b: 4 }) { |k, _, _| h.compact!; k } }

# 引数の Hash の書き換え
others = { a: 2, b: 4 }
try({ a: 1, b: 2 }) { |h| h.merge(others) { |_, a, b| others.delete(:b); [a, b] } }
p others

# hash と eql? を定義したキー
try({ Tag.new(1) => 1, Tag.new(2) => 2 }) { |h| h.merge!({ Tag.new(2) => 5, Tag.new(3) => 6 }) { |k, a, b| [k, a, b] } }

# each の途中
try({ a: 1, b: 2, c: 3 }) { |h| h.each { |k, _| p k; h.shift } }
try({ a: 1, b: 2 }) { |h| h.each { h.clear } }
try({ a: 1, b: 2 }) { |h| h.each { h.update({ b: 5 }, { a: 7 }) } }
try({ a: 1, b: 2 }) { |h| h.each { h.merge!({ b: 5, z: 7, a: 9 }) } }
try({ a: 1, b: 2 }) { |h| h.each { h.replace(h) } }
try({ a: 1, b: 2, c: 3 }) { |h| h.each { |k, _| h.reject! { |x, _| x == k } } }

# transform_keys! のブロックで凍結しても、いまのキーは消える
try({ a: 1, b: 2 }) { |h| h.transform_keys! { |k| h.freeze; k.to_s } }

# 引数が受け手自身のとき、そこまで足した後の中身を読む
try({ a: 1 }) { |h| h.update({ a: 2 }, h) }
try({ a: 1 }) { |h| h.each { h.update({ a: 2 }, h) } }

# select! の仲間のブロックで凍結しても、何も消さなければ nil
try({ a: 1, b: 2 }) { |h| h.select! { h.freeze; true } }

# 書き換えた Array のキーは見つからないので、transform_keys! で消えずに残る
try({ [1] => 7 }) { |h| h.transform_keys! { |k| k << 2; h.freeze; :x } }

# ブロックが受け手を入れ替えると、いまのキーは eql? で探して消す
try({ b: 5, a: 8, Tag.new(2) => 5 }) { |h| h.transform_keys! { |k| h.replace({ Tag.new(2) => 2, b: 5 }); k } }
