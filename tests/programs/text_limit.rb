# 仕様の例: 文字列と自作のオブジェクトの `<=>`。`text <=> limit` は `limit <=> text` を呼び、符号を逆にする。
# 定理は lean/SpinelSem/Specs/TextLimit.lean（over? は、文字の数が上限を超えるときだけ真）。
class Limit
  attr_reader :size

  def initialize(size)
    @size = size
  end

  def <=>(other)
    size <=> other.size
  end
end

def over?(text, limit)
  (text <=> limit) == 1
end

puts over?("tweet", Limit.new(4))
puts over?("tweet", Limit.new(5))
puts over?("日本", Limit.new(3))
