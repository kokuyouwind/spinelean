# spinel-bug: reports/2026-12-24-to-ary-operands.md
# to_ary が入れ子の配列や nil を返すオブジェクトを Array のメソッドに渡す（docs/decisions/2026-12-24-implicit-conversions.md）
class Pair
  def initialize(a, b)
    @a = a
    @b = b
  end

  def to_ary
    puts "to_ary"
    [@a, @b]
  end
end

class Never
  def to_ary = nil
end

def try
  p yield
rescue TypeError, FrozenError => e
  puts "#{e.class}: #{e.message}"
end

try { [0].replace(Pair.new(1, [2])) }
[Never.new, Pair.new(1, 2)].each { |x| try { [0] + x } }
try { [0].freeze.concat(Pair.new(1, 2)) }
