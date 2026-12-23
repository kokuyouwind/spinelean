# 同じに動く書き方に直してから読むもの（docs/decisions/2026-12-23-source-rewrite.md）
def forward(&) = pick(&)
def pick(&f) = f.call(3)
puts forward { |x| x + 1 }

p [1, 2, 3].map { _1 * 2 }
p [[1, 2], [3, 4]].map { _1 + _2 }

p 5.then { |x| x + 1 }
p [3, 1].tap { |xs| puts xs.size }.sort
p 7.itself
GC.start

p [1, 2, 3].inject(:+), [2, 3].reduce(10, :*), [9, 2].inject(&:-)

first, *middle, last = [1, 2, 3, 4]
p first, middle, last
head, *others = 5
p head, others

xs = [1, 2]
p [0, *xs, 9], [*xs]
h = { a: 1 }
p({ b: 0, **h, c: 2 })

grid = [[1, 2], [3, 4]]
grid[1][0] += 10
grid[xs.size - 1][1] *= 2
p grid

Cell = Struct.new(:n)
cells = [Cell.new(1)]
cells[0].n += 5
p cells[0].n

n = 3
p :"k#{n}"

@total = 1
@total += 2
p @total

class Counter
  @@made = 0

  class << self
    def made = @@made
    def build = new
  end

  def initialize
    @@made += 1
  end
end
Counter.build
Counter.new
p Counter.made

def twice(x) = x * 2
p send(:twice, 4)
p({ a: 1 }.merge(b: 2))
