# 受け取った Proc を & で渡す形の続き: 渡る値の数が場所で変わる each、Hash に渡す lambda、
# Enumerator、chunk など
class Mixed
  def each
    yield 1
    yield [2, 3]
    yield 4, 5
  end

  def pass(*xs)
    yield
    yield(*xs)
  end
end

def each_of(v, f) = v.each(&f)
def map_of(v, f) = v.map(&f)
def pass_of(v, f) = v.pass(6, 7, &f)

each_of(Mixed.new, proc { |x| p x })
each_of(Mixed.new, proc { |x, y| p [x, y] })
pass_of(Mixed.new, proc { |x| p x })
pass_of(Mixed.new, proc { |x, y| p [x, y] })

stock = { apple: 3, plum: 5 }
p map_of(stock, proc { |k, v| [k, v] })
p map_of(stock, lambda { |pair| pair })
p map_of([[1, 2], [3, 4]].each, proc { |x, y| x * y })

def chunk_of(v, f) = v.chunk(&f).to_a
def slice_of(v, f) = v.slice_when(&f).to_a
def grep_of(v, f) = v.grep(1..3, &f)

p chunk_of([1, 3, 2, 4, 5], proc { |x| x.odd? })
p chunk_of([1, 3, 2, 4, 5], :even?)
p slice_of([1, 2, 5, 6], proc { |a, b| b > a + 1 })
p grep_of([1, 5, 2], proc { |x| x * 2 })
p grep_of([1, 5, 2], nil)
