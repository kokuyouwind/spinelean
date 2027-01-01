# 呼ばれたことを記録する `hash`・`eql?` を持つキー（docs/decisions/2027-01-01-object-show-order-keys.md）
$log = []
class K
  attr_reader :n
  def initialize(n) = @n = n
  def hash
    $log << "h#{@n}"
    7
  end
  def eql?(o)
    $log << "e#{@n}#{o.n}"
    @n == o.n
  end
end
a = K.new(1)
h = { a => :a }
p $log
p h[K.new(1)], h.key?(a), h[K.new(2)], $log
h.delete(a)
p h.size, $log
$log.clear
big = {}
9.times { |i| big[i + 10] = i }
big[a] = :a
p big[K.new(1)], big.size, $log

# 組み込みの値のキーと一緒に入れても、`eql?` は `hash` が同じ自作のキーにだけ呼ばれる
class N
  attr_reader :n
  def initialize(n) = @n = n
  def hash = @n
  def eql?(o)
    puts "eql? #{@n} #{o.n}"
    @n == o.n
  end
end
mixed = { N.new(7) => 1, "x" => 2, 7 => 3, [1] => 4 }
p mixed[N.new(8)], mixed[N.new(7)], mixed[7], mixed.size
mixed[N.new(9)] = 5
p mixed.size, mixed[N.new(9)]
