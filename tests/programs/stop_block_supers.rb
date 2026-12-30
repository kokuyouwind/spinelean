# 計算のある引数と、受け取ったブロックを渡す super（docs/decisions/2026-12-30-block-and-file-stops.md）

class Top
  def m(n, k = 0)
    yield n, k
  end
end
class Mid < Top
  def m(n, k = 1)
    super
  end
end
class Low < Mid
  def one(x) = yield(x)
  def m(n)
    super(n * 2, one(4) { |x| x + 1 })
  end
end

p Low.new.m(3) { |x, y| [x, y] }
p Mid.new.m(5) { |x, y| [x, y] }
