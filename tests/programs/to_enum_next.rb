# to_enum(:m) の Enumerator を next・peek で1つずつ取る（docs/decisions/2026-12-24-to-enum.md）
class Countdown
  def initialize(from)
    @from = from
  end

  def each
    return to_enum(:each) unless block_given?

    i = @from
    while i > 0
      yield i
      i -= 1
    end
  end
end

e = Countdown.new(3).each
p e.next, e.peek, e.next, e.next
begin
  e.next
rescue StopIteration
  puts "stop"
end
e.rewind
p e.next

# 2つの Enumerator を並べて進める
def merge(a, b)
  out = []
  loop do
    out << [a.next, b.next]
  end
  out
end
p merge(Countdown.new(3).each, Countdown.new(5).each)
