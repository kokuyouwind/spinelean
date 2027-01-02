# spinel-bug: reports/2026-12-28-hash-new-lambda-arity.md
# ほかのクラスが new を定義していても、Hash.new に渡す lambda の引数の数は確かめる
class Box
  def self.new
    yield 1
  end
end

class Bag
  class << self
    def new = 2
  end
end

p Box.new { |x| x + 1 }, Bag.new

begin
  Hash.new(&lambda { |a, &q| a })
rescue TypeError => e
  puts e.message
end
k = ->(a, b, c) { a }
begin
  Hash.new(&k)
rescue TypeError => e
  puts e.message
end
h = Hash.new(&->(hash, key) { hash[key] = key.to_s })
p h[:x], h
