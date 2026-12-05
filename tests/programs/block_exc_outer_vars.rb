# 段階92: ブロックが例外を起こしたとき、それまでにブロックが書き換えた呼び出し元の変数が残ること
# 組み込みの Enumerable の本体（group_by・find・min_by・uniq）と、メソッドの中で書いたブロックから yield する each の両方。
# 段階91 までの意味論は、例外のときに frames を入ったときのものに戻していたので、書き換えが消えていた
# （docs/decisions/2026-12-05-uniq-receiver-mut.md）。

def count_group_by(xs)
  calls = 0
  begin
    xs.group_by { |x| calls += 1; raise "stop" if calls == 2; x }
  rescue RuntimeError
    calls
  end
end

def count_find(lo, hi)
  calls = 0
  begin
    (lo..hi).find { |x| calls += 1; raise "stop" if calls == 3; false }
  rescue RuntimeError
    calls
  end
end

def count_min_by(xs)
  calls = 0
  begin
    xs.min_by { |x| calls += 1; raise "stop" if x < 0; x }
  rescue RuntimeError
    calls
  end
end

class Box
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
  end
end

def count_box_each(b)
  calls = 0
  begin
    b.each { |x| calls += 1; raise "stop" if calls == 2 }
  rescue RuntimeError
    calls
  end
end

def count_box_map(b)
  seen = 0
  begin
    b.map { |x| seen += x; raise "stop" if x == 0; x }
  rescue RuntimeError
    seen
  end
end

p count_group_by([1, 2, 3])
p count_find(1, 5)
p count_min_by([3, 1, -1, 2])
p count_box_each(Box.new([4, 5, 6]))
p count_box_map(Box.new([4, 5, 0, 6]))
