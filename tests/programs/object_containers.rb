# ユーザーのクラスのオブジェクトを、配列や Hash の inspect・join・キー・dig に使う形（docs/decisions/2026-12-26-object-order.md）
class Tag
  attr_reader :name

  def initialize(name)
    @name = name
  end

  def inspect = "<#{name}>"
end

class Shelf
  def initialize(rows)
    @rows = rows
  end

  def dig(key, *rest)
    v = @rows[key]
    rest.empty? || v.nil? ? v : v.dig(*rest)
  end
end

t = Tag.new("a")
u = Tag.new("b")

p [t, u], { t => u }, { list: [t, { k: u }] }
puts [t, [u, 1]].to_s, "#{[t]} #{{ u: u }}"
puts [Tag, [nil, /x/], RuntimeError.new("bad"), 2].join("-")

# `hash` を定義しないクラスのオブジェクトは、同じ中身でも別のキー
h = { t => 1, Tag.new("a") => 2 }
h[t] += 10
p h, h.size, h.key?(t), h.key?(Tag.new("a"))
p [t, u, t].tally, [t, t, u].uniq

# dig は、自作の dig も呼ぶ
s = Shelf.new([[10, { deep: 20 }], nil])
p s.dig(0, 1, :deep), s.dig(1, 5), [0, s].dig(1, 0, 0), { s: s }.dig(:s, 0, 0)

# 自作の add が、受け取ったオブジェクトをそのまま Set に入れる
class Guests
  def initialize
    @seen = Set.new
  end

  def add(v)
    @seen.add(v)
  end

  def count
    @seen.size
  end
end

class Guest
  attr_reader :age

  def initialize(age)
    @age = age
  end
end

guests = Guests.new
3.times { |i| guests.add(Guest.new(i / 2)) }
p guests.count

# 番地に見える文字列は、オブジェクトの既定の表示とは区別する
puts ["0x0000000000000000"].inspect

# 配列を返す自作の size
class Sized
  def initialize(parts) = @parts = parts
  def size = @parts
  def inspect = "Sized"
end
puts Sized.new([Sized.new(1), 2]).size.inspect
puts "#{Sized.new([Sized.new(1)]).size}"
