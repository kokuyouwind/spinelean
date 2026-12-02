# 段階46: 組み込みのコレクションの Enumerable のメソッドのブロックで、値つきの break（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enum-break-value-refused.md
# Spinel は inject(init)・find_index・any? のブロックの値つきの break をコンパイルで断る
p [1, 2].inject(0) { |s, x| break 5 }
p({ 1 => 2 }.inject(0) { |s, pr| break 6 })
p [1, 2].find_index { |x| break 9 }
p (1..2).any? { |x| break 8 }
