# 段階119: String の Range の step の仕様の例（lean/SpinelSem/Specs/StringRangeStepSpec.lean。docs/decisions/2026-12-06-string-range-step.md）

# String の Range の要素を k 個ごとに取ってつないだ文字列
def join_step(a, b, k)
  s = ""
  (a..b).step(k) { |ch| s += ch }
  s
end

# String の Range の要素を k 個ごとに取った個数
def count_step(a, b, k)
  n = 0
  (a..b).step(k) { |t| n += 1 }
  n
end

p join_step("a", "k", 3)
p join_step("a", "e", 1)
p join_step("e", "a", 2)
p join_step("az", "bc", 2)
p count_step("08", "20", 4)
p count_step("1", "100", 7)
p count_step("a", "zz", 26)
