# 段階122: 終わりのない String の Range の整数の幅の step を break で抜ける仕様の例
# （lean/SpinelSem/Specs/StringStepEndlessSpec.lean。docs/decisions/2026-12-07-string-step-endless.md）。
# CRuby 4.0.4 の range_step の String の枝は rb_str_upto_endless_each の要素を k 個ごとにブロックに渡し、止まらずに進む

# k 個ごとに取った m 番目（0 から数える）の値
def nth_step(a, k, m)
  c = 0
  (a..).step(k) do |s|
    break s if c == m
    c += 1
  end
end

# k 個ごとに取った最初の m 個をつないだ文字列
def join_first(a, k, m)
  s = ""
  c = 0
  (a..).step(k) do |t|
    break if c == m
    s += t
    c += 1
  end
  s
end

p nth_step("7", 3, 4)
p nth_step("007", 5, 2)
p nth_step("a", 2, 3)
p nth_step("az", 1, 1)
p nth_step("x", 1, 0)
p join_first("8", 1, 4)
p join_first("y", 3, 3)
p join_first("1", 10, 0)
