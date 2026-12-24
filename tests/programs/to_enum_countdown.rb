# ブロックがなければ `return to_enum(:each)` で Enumerator を返す each。
# どんな自然数 n でも、`Countdown.new(n).each.to_a` が n から 1 まで並んだ配列になることを証明する（lean/SpinelSem/Specs/ToEnumCountdown.lean）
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
    self
  end
end

def countdown(n)
  Countdown.new(n).each.to_a
end

p countdown(5)
p countdown(1)
p countdown(0)
