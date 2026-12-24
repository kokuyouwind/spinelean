# to_proc を定義し直した値を `&x` で渡す形（docs/decisions/2026-12-24-implicit-callers.md）
class Integer
  def to_proc
    n = self
    proc { |x| x * n }
  end
end

class Array
  def to_proc
    xs = self
    proc { |i| xs[i] }
  end
end

def twice(x, &b) = b ? b.call(b.call(x)) : :no_block

n = 3
p twice(2, &n)
p twice(2, &nil)
p twice(0, &[1, 5])
p twice(1, &proc { |x| x + 1 })
begin
  twice(1, &true)
rescue TypeError => e
  puts e.class
end
