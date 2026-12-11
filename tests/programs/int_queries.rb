# Integer の問い合わせ（positive?・negative?・nonzero?・integer?・finite?・infinite?）と、
# 1つ隣（succ・pred）・割り算の仲間（div・modulo・remainder・ceildiv）。docs/decisions/2026-12-11-int-queries.md

# per 個ずつ入れるときの箱の数（per > 0）
def pages(n, per)
  n.ceildiv(per)
end

# 符号: 1・-1・0
def sign_of(x)
  if x.positive?
    1
  elsif x.negative?
    -1
  else
    0
  end
end

# 0 なら d、ほかは x
def or_default(x, d)
  x.nonzero? || d
end

# 割り算の恒等式: a.div(b) * b + a.modulo(b) は a に戻る
def div_mod_back(a, b)
  a.div(b) * b + a.modulo(b)
end

# 0 の方へ切り捨てる割り算の余り（符号は a と同じ）
def trunc_rem(a, b)
  a.remainder(b)
end

[7, -7, 0].each do |x|
  p x.positive?
  p x.negative?
  p x.nonzero?
  p x.succ
  p x.pred
  p x.integer?
  p x.finite?
  p x.infinite?
  [3, -3].each do |y|
    p x.div(y)
    p x.modulo(y)
    p x.remainder(y)
    p x.ceildiv(y)
  end
end
puts pages(10, 3)
puts pages(9, 3)
puts pages(0, 4)
puts sign_of(-5)
puts sign_of(0)
puts sign_of(12)
puts or_default(0, 9)
puts or_default(4, 9)
puts div_mod_back(-17, 5)
puts trunc_rem(-17, 5)
begin
  7.div(0)
rescue ZeroDivisionError => e
  puts e.message
end
begin
  7.remainder(0)
rescue ZeroDivisionError => e
  puts e.message
end
begin
  7.ceildiv("a")
rescue TypeError
  puts "TypeError"
end
