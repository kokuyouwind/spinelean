# メソッドの値について聞く形: 比べる・上のクラスのメソッド・合成・見つからない名前と合わない引数
module Loud
  def say(s) = "#{s}!"
end

class Base
  include Loud
  def cost(n) = n * 2
end

class Shop
  def cost(n) = n
end

# 後で定義するクラスのオブジェクトから呼ばれると、method(:quote) はそのクラスのメソッド
class Item
  def quote(n) = :item
end

class Fruit < Item
  def quote(n) = :fruit
  def above = [method(:quote).super_method.unbind].first
end

class Apple < Fruit
  def quote(n) = :apple
end

p Apple.new.above.bind_call(Apple.new, 1), Fruit.new.above.bind_call(Fruit.new, 1)

class Sale < Base
  def cost(n) = n - 1
  def tag(name, len: 3) = name[0, len]
  alias price cost
end

s = Sale.new
t = s.method(:tag)

# 比べる
p s.method(:cost) == s.method(:cost), s.method(:cost) == s.method(:tag), Sale.instance_method(:cost) == Base.instance_method(:cost)
h = { s.method(:cost) => 1 }
p h[s.method(:cost)]

# 上のクラスのメソッド
c = s.method(:cost)
p c.owner, c.super_method.call(5), c.super_method.owner, c.super_method.super_method
p s.method(:say).owner, s.method(:price).name, s.method(:price).original_name

# 合成とブロック
p (c >> 5.method(:+)).call(10), (c << 5.method(:+)).call(10), [1, 2].map(&c), c.curry[9]
p c.is_a?(Method), c.unbind.is_a?(UnboundMethod), c.unbind.class

# 見つからない名前・数の違い・合わないクラス
[-> { s.method(:nope) }, -> { c.call }, -> { t.call("a", foo: 1) },
 -> { c.unbind.bind(3) }, -> { c.unbind.call(1) }].each do |f|
  f.call
rescue NameError, ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

# 開き直した String でも、組み込みのメソッドの Method が作れる
class String
  def pad(n) = n + length
end

padded = String.instance_method(:pad).bind(["ab", 3].first)
loud = "abc".method(:upcase)
p padded.call(5), loud.call
