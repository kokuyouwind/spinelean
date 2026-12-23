# モジュールとクラスの関数に渡すブロックと、受け取ったブロックをほかのメソッドに渡す形
module Walk
  def self.each_pair_sum(xs)
    i = 0
    while i + 1 < xs.size
      yield xs[i] + xs[i + 1]
      i += 1
    end
    xs
  end

  def self.sums(xs)
    out = []
    each_pair_sum(xs) { |s| out << s }
    out
  end

  def self.apply(x, &f) = f.call(x)
  def self.twice(x, &f) = apply(x, &f) + apply(x + 1, &f)
end

p Walk.sums([1, 2, 3, 4])
p(Walk.each_pair_sum([5, 6, 7]) { |s| break s if s > 10 })
p Walk.twice(3) { |v| v * 10 }

class Report
  def self.build(title)
    lines = [title]
    yield lines
    lines.join("/")
  end
end

puts Report.build("t") { |ls| ls << "a" << "b" }

def minmax(xs) = return xs.min, xs.max
lo, hi = minmax([3, 1, 2])
p lo, hi
