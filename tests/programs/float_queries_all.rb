# Float の問い合わせと割り算の仲間を、0.0・-0.0・無限大・NaN・非正規化数で呼ぶ（tests/programs/float_queries.rb の関数と同じ）。
# 定理の対象の float_queries.rb は全体の出力をカーネルで計算するので小さくし、広く呼ぶのはこちら。docs/decisions/2026-12-11-float-queries.md

# x の符号（NaN は nil）。x <=> 0.0 と同じ向き
def sign_of(x)
  if x.nan?
    nil
  elsif x.positive?
    1
  elsif x.negative?
    -1
  else
    0
  end
end

# 有限・NaN・無限大の分類
def kind(x)
  if x.finite?
    :finite
  elsif x.nan?
    :nan
  else
    :infinite
  end
end

# 割る数が 0 なら nil、そうでなければ床の商
def safe_div(x, y)
  if y.zero?
    nil
  else
    x.div(y)
  end
end

inf = 1.0 / 0
nan = 0.0 / 0
[2.5, -2.5, 0.0, -0.0, inf, -inf, nan, 5.0e-324].each do |x|
  p x.abs
  p x.magnitude
  p x.zero?
  p x.positive?
  p x.negative?
  p x.nonzero?
  p x.integer?
  p x.finite?
  p x.infinite?
  p x.nan?
  p x.abs2
  p x.next_float
  p x.prev_float
  p sign_of(x)
  p kind(x)
end

[[7.5, 2.0], [-7.5, 2.0], [7.5, -2], [-7.5, -2.0], [5.0, inf], [-5.0, inf], [0.5, 0.25]].each do |a, b|
  p a.fdiv(b)
  p a.quo(b)
  p a.modulo(b)
  p a.div(b)
  p a.remainder(b)
  p safe_div(a, b)
end

p 2.75.to_int
p -2.75.to_int
p safe_div(1.0, 0.0)
p safe_div(1.0, -0.0)
begin
  p 1.5.div(0)
rescue ZeroDivisionError
  puts "ZeroDivisionError"
end
begin
  p nan.div(2.0)
rescue FloatDomainError
  puts "FloatDomainError"
end
begin
  p inf.to_int
rescue FloatDomainError
  puts "FloatDomainError"
end
begin
  p 1.5.modulo(nil)
rescue TypeError
  puts "TypeError"
end
