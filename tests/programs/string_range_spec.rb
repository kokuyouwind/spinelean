# 段階118: String の Range の each の仕様の例（lean/SpinelSem/Specs/StringRangeSpec.lean。docs/decisions/2026-12-06-string-range.md）

# 1文字どうしの Range の文字を順につないだ文字列
def letters(a, b)
  s = ""
  (a..b).each { |ch| s += ch }
  s
end

# 数字だけの端の Range の要素の数（rb_str_upto_each は数として数える）
def count_nums(a, b)
  n = 0
  (a..b).each { |t| n += 1 }
  n
end

p letters("a", "e")
p letters("e", "a")
p letters("A", "F")
p letters("x", "x")
p count_nums("1", "100")
p count_nums("08", "11")
p count_nums("10", "9")
p count_nums("007", "7")
