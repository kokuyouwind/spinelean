# spinel-bug: reports/2026-12-24-enumerable-block-value.md
# ブロックが真を返すまで回す each。to_a と count のブロックの値は nil なので、最後まで回る
class Asker
  include Enumerable
  def initialize(n) = @n = n

  def each
    i = 0
    while i < @n
      i += 1
      return i if yield(i)
    end
    nil
  end
end

def asked(n) = Asker.new(n).to_a

p asked(3)
p Asker.new(4).count
p Asker.new(5).each { |i| i * i > 10 }
