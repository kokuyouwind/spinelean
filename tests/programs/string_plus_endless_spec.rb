# spinel-bug: reports/2026-12-06-string-range-step.md
# 段階121: 終わりのない String の Range の String の幅の step を break で抜ける仕様の例
# （lean/SpinelSem/Specs/StringPlusEndlessSpec.lean。docs/decisions/2026-12-07-string-plus-endless.md）。
# CRuby 4.0.4 は始まりに幅を `+` でつないで止まらずに進む。Spinel は String の幅を Integer に変えようとして TypeError になる（T30）

# 長さが n 以上になった最初の値
def first_long(a, t, n)
  (a..).step(t) { |w| break w if w.length >= n }
end

# 長さが n を越えるまでに渡した値の個数
def count_upto_len(a, t, n)
  c = 0
  (a..).step(t) do |w|
    break if w.length > n
    c += 1
  end
  c
end

p first_long("a", "bc", 6)
p first_long("xyz", "q", 2)
p first_long("", "ab", 5)
p count_upto_len("a", "b", 4)
p count_upto_len("ab", "cd", 1)
p count_upto_len("", "xyz", 9)
