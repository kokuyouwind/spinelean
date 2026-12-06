# spinel-bug: reports/2026-12-06-string-range-step.md
# 段階120: String の Range の String の幅の step の仕様の例（lean/SpinelSem/Specs/StringPlusStepSpec.lean。
# docs/decisions/2026-12-06-string-plus-step.md）。CRuby 4.0.4 は始まりに幅を `+` でつないで進む。
# Spinel は String の幅を Integer に変えようとして TypeError になる（T30）

# String の幅で進んだ値の個数
def count_plus(a, b, t)
  n = 0
  (a..b).step(t) { |w| n += 1 }
  n
end

# String の幅で進んだ値の長さの合計
def total_len(a, b, t)
  n = 0
  (a..b).step(t) { |w| n += w.length }
  n
end

p count_plus("a", "aaaa", "a")
p count_plus("ab", "ab", "x")
p count_plus("b", "a", "a")
p count_plus("a", "aaaa", "aa")
p count_plus("a", "ab", "c")
p total_len("x", "xyzyzyz", "yz")
p total_len("", "ababab", "ab")
