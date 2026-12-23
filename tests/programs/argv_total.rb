# 引数を整数に読んで合計する。任意の引数の列について出力を証明する（docs/decisions/2026-12-23-argv-theorems.md）
# argv:
# argv: 3 -x
# argv: -5 1_000 0x1f z9 ''
def total(xs)
  xs.sum { |x| x.to_i }
end

puts total(ARGV)
puts ARGV.size
