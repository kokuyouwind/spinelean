# 既定値を作るブロックを持つ Hash
groups = Hash.new { |h, k| h[k] = [] }
%w[apple avocado banana].each { |w| groups[w[0]] << w }
p groups, groups.key?("z"), groups.size
p groups["z"], groups.size

fib = Hash.new { |h, n| h[n] = n < 2 ? n : h[n - 1] + h[n - 2] }
p fib[30]

double = Hash.new { |_, k| k * 2 }
p double[4], double, double.fetch(4, nil)
double[4] += 1
p double

class Counter
  def initialize
    @seen = Hash.new { |h, k| h[k] = 0 }
  end

  def add(k)
    @seen[k] += 1
    self
  end

  def seen = @seen
end

p Counter.new.add(:a).add(:b).add(:a).seen

copy = double.merge({ 1 => 1 })
p copy[10], copy == double, copy.size
copy[10] ||= 5
copy[4] &&= nil
p copy

def lookup(table, key) = table[key]
p lookup(double, "ab"), lookup([1, 2], 1), lookup("xyz", 2), lookup({ q: 1 }, :r)

strict = Hash.new { |_, k| raise KeyError, "no #{k}" }
begin
  strict[:x]
rescue KeyError => e
  puts e.message
end
