# 受け取った引数とブロックを渡し直すメソッドと、`*r` の後ろの必須の引数（docs/decisions/2026-12-23-splat-arguments.md）
def collect(xs, *a, &b) = xs.map(*a, &b)
def head(xs, *a, &b) = xs.first(*a, &b)
p collect([1, 2]) { |v| v * 2 }
p head([1, 2]), head([1, 2], 1)

def apply(*a, &b)
  b ? b.call(a.size) : a
end

def outer(...) = apply(...)
def star(*) = apply(*)
p outer(1, 2) { |n| n + 1 }, outer(3), star(4, 5)

# `*r` と既定値の後ろの必須の引数
def last_one(a, *r, z) = [a, r, z]
def lead(a = 1, b) = [a, b]
def mixed(a, b = 2, *r, c) = [a, b, r, c]
xs = [7, 8, 9]
p last_one(1, 2), last_one(1, 2, 3, 4), last_one(*xs), last_one(0, *xs, 5)
p lead(3), lead(3, 4), lead(*[5]), lead(*[5, 6])
p mixed(1, 3), mixed(1, 5, 3), mixed(*xs), mixed(*xs, *xs)
begin
  last_one(*[1])
rescue ArgumentError => e
  puts e.message
end

class Base
  def go(name, *args)
    r = block_given? ? yield(*args) : args
    [name, r]
  end

  def list(a, *r) = [a, r]
end

class Sub < Base
  def list(a, *r)
    super
  end
end
p Base.new.go(:a, 1, 2) { |q, w| q + w }
p Base.new.go(:b, *xs)
p Sub.new.list(*xs), Sub.new.list(1)
