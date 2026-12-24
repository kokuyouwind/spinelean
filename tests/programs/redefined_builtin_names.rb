# 組み込みのメソッドが中で呼びうる名前の定義し直し（docs/decisions/2026-12-24-implicit-callers.md）。
# このファイルで使う組み込みのメソッドが中で呼ばないものは、文面に書いた呼び出しだけが新しい定義を呼ぶ
class Integer
  def to_s(base = 10) = base == 10 ? "I" : "I/2"
  def <(other) = :lt
end

class Array
  def size = 100
  def each
    yield :only
    self
  end
end

class Hash
  def fetch(key, other = :none) = [:fetched, key, other]
end

class Tag
  def to_s = "tag"
end

xs = [1, [2, nil], "s", Tag.new]
puts xs
puts 7, nil
print 3, "\n"
puts "a#{1}b#{nil}#{:c}#{Tag.new}#{"lit"}#{2.5}"
puts [1, nil, "s"].join("-")
puts String(5) + 5.to_s + 5.to_s(2)
p 1.to_s, 3 < 2, 3 > 2
p xs.size, xs.length
[4, 5].each { |x| p x }
p [4, 5].map { |x| x + 1 }
p({ a: 1 }.fetch(:a), { a: 1 }.fetch(:b, 0), { a: 1 }[:a])
