# `slice!(i, n)` は、`i + n` が 64 ビットの整数からあふれると ArgumentError。あふれなければ長さを配列の端で切る
# （Spinel のテスト test/slice_bang_frozen_huge.rb で見つかった食い違い）
def cut(xs, i, n)
  p xs.slice!(i, n)
  p xs
rescue ArgumentError => e
  puts "#{e.class}: #{e.message}"
  p xs
end

big = 9223372036854775807
cut([1, 2, 3], 0, big)
cut([1, 2, 3], 1, big - 1)
cut([1, 2, 3], 1, big)
cut([1, 2, 3], 2, big - 1)
cut([1, 2, 3], 3, big)
cut([1, 2, 3], 4, big)
cut([1, 2, 3], -1, big)
cut([1, 2, 3], -3, big)
cut([1, 2, 3], -4, big)
cut([1, 2, 3], 1, 2)
f = [1, 2, 3].freeze
begin
  f.slice!(1, big)
rescue FrozenError => e
  puts e.message
end
p [1, 2, 3].slice(1, big)
