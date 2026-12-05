# bin/spinelean add --by-spec の確認用（harness/spinelean_add_check.rb）。組み込みのメソッドへのブロックつきの呼び出し
# （`pair(3).each { ... }`）と、`&` で Proc を渡す呼び出し（`twice(10, &add)`・`&f` を受け取るメソッドへのブロック・
# `Box.new(5).apply(&add)`）も、文の中の呼び出しごとの仕様（Call<i>_<j>）から文の仕様が自動で出る（段階32）。
# ひな形を埋めた例は tests/spinelean_add/SpineleanBlocks.hand.lean

class Box
  def initialize(v)
    @v = v
  end

  def apply(&f)
    f.call(@v)
  end
end

def pair(x)
  [x, x + 1]
end

def twice(x, &f)
  f.call(x)
  f.call(x + 1)
end

pair(3).each { |v| puts v * 10 }
total = 0
add = proc { |v| total = total + v }
twice(10, &add)
twice(20) { |v| total = total + v * 2 }
Box.new(5).apply(&add)
puts total
