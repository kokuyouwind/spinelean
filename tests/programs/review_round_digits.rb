# 桁が C の int・long に入らない round(half:)（docs/decisions/2026-12-25-numeric-conversions.md）
[1, 1.5].each do |x|
  [2147483647, 2147483648, 9223372036854775807, 9223372036854775808, -9223372036854775808, -9223372036854775809, 2147483648.0, 9223372036854775808.0, -9223372036854775808.0, 1e19, -1e100].each do |d|
    p x.round(d, half: :even)
  rescue RangeError => e
    puts e.message
  end
end
