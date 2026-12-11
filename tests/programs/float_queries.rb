# Float の問い合わせと割り算の仲間（abs・magnitude・zero?・positive?・negative?・nonzero?・integer?・finite?・infinite?・
# nan?・abs2・to_int・next_float・prev_float・fdiv・quo・modulo・div・remainder）。docs/decisions/2026-12-11-float-queries.md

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

p sign_of(-2.5)
p sign_of(0.0 / 0)
p kind(1.0 / 0)
p kind(-0.0)
p safe_div(7.5, 2.0)
p safe_div(1.0, -0.0)
