# クラスの値の new・比較・superclass・include?（docs/decisions/2026-12-23-class-hooks.md）

class Vec
  attr_reader :n

  def initialize(n) = @n = n
  def twin = self.class.new(n + 1)
  def same_kind?(o) = o.class == self.class
end

class Vec2 < Vec; end

x = Vec2.new(1).twin
p x.class, x.n, x.same_kind?(Vec2.new(9)), x.same_kind?(Vec.new(9))

# 変数・配列に入れたクラスから作る
p [Vec, Vec2].map { |k| k.new(3).n }
k = Vec2
begin
  k.new
rescue ArgumentError => e
  puts e.message
end

# 組み込みのクラス
a = [1, 2].class.new
a << 3
p a, "s".class.new, { a: 1 }.class.new
begin
  3.class.new
rescue NoMethodError => e
  puts e.message
end

# 例外のクラス
class AppError < StandardError; end
class DeepError < AppError; end

[AppError, DeepError, ArgumentError].each do |c|
  begin
    raise c, "m"
  rescue AppError => e
    puts "app #{e.class} #{e.message}"
  rescue => e
    puts "other #{e.class}"
  end
end
p DeepError.new.message, DeepError.new("z").message
begin
  raise "first"
rescue => e
  f = e.class.new("again")
  p f.message, f.class
end

# Struct と Data
P2 = Struct.new(:a, :b)
D1 = Data.define(:x)
p P2.new(1, 2).class.new(3, 4), D1.new(x: 1).class.new(2)

# 比較。関係がなければ nil
p Vec2 < Vec, Vec < Vec2, Vec <= Vec, Vec < Vec, Vec > Vec2, Vec >= Vec2, Vec < AppError, Vec <=> Vec2, Vec2 <=> Vec, Vec <=> Vec, Vec <=> 3
begin
  Vec < 3
rescue TypeError => e
  puts e.message
end
p Integer < Numeric, Integer < Comparable, Integer <=> String, Object > Integer, BasicObject > Object, Object < BasicObject
p Numeric < Comparable, String < Enumerable, Array < Enumerable, Array <= Kernel, Object <=> Kernel
p DeepError < StandardError, ArgumentError <= StandardError, KeyError < IndexError, StopIteration > ClosedQueueError
p Vec2.superclass, Vec.superclass, Object.superclass, BasicObject.superclass, DeepError.superclass, Integer.superclass
p Vec2.superclass.superclass.superclass.superclass
p Array.include?(Enumerable), String.include?(Enumerable), Vec.include?(Kernel)
