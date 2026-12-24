# `case` は、比べる値を最初に1度だけ読む。パターンの `===` が呼ぶ `==` や、パターンの式が元の変数を書き換えても、後のパターンは
# 最初の値と比べる（docs/decisions/2026-12-24-number-case-equality.md）
class Shifty
  def ==(other)
    @subject = 2
    false
  end

  def run(n, m)
    @subject = self
    case @subject
    when n then "first"
    when m then "second"
    else "none"
    end
  end
end

class Bump
  def initialize
    @subject = 1
  end

  def change
    @subject = 2
    5
  end

  def run
    case @subject
    when change then "five"
    when 2 then "changed"
    when 1 then "kept"
    end
  end
end

puts Shifty.new.run(1, 2)
puts Bump.new.run
