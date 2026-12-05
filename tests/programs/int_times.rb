# Integer#times の Ruby の定義を spinelean の Ruby で書いたもの（実証: Integer#times の裏づけ。docs/roadmap.md の L0）。
# 出どころ: CRuby 4.0.4 の numeric.rb（https://github.com/ruby/ruby/blob/v4.0.4/numeric.rb）の Integer#times:
#
#   def times
#     Primitive.attr! :inline_block
#     unless defined?(yield)
#       return Primitive.cexpr! 'SIZED_ENUMERATOR(self, 0, 0, int_dotimes_size)'
#     end
#     i = 0
#     while i < self
#       yield i
#       i = i.succ
#     end
#     self
#   end
#
# 変えたところは3つ: 受け手 self を引数 n にした（組み込みクラスを開く形は L1）、ブロックなしで Enumerator を返す枝を除いた
# （Enumerator と Primitive は意味論の外）、i.succ を i + 1 にした（意味論に succ がない。Integer では同じ値）。
# 仕様: lean/SpinelSem/Specs/IntTimes.lean
# - 意味論の組み込みの n.times { ... } と int_times(n) { ... } は、どんなブロックでも同じ結果
#   （出力・break・next・ブロックの中の return・例外を含む。ブロックの引数は0個か1個）
# - 系: ブロックが受け手の変数を書き換えても、回数は呼んだときの値で決まる

def int_times(n)
  i = 0
  while i < n
    yield i
    i = i + 1
  end
  n
end

# ブロックの中の return は、ブロックを書いたメソッドから戻る
def first_square_over(limit)
  int_times(limit) { |i| return i if i * i > limit }
  nil
end

int_times(3) { |i| puts i }
p int_times(0) { |i| puts i }
p int_times(-2) { |i| puts i }
r = int_times(5) do |i|
  next if i.odd?
  puts i * 10
end
p r
p int_times(10) { |i| break i * 100 if i == 4 }
p first_square_over(30)
p first_square_over(0)
n = 3
c = 0
int_times(n) do |i|
  n = 10
  c += 1
end
p [n, c]
