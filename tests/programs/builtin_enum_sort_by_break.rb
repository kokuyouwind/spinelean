# 段階46: いつも break するブロックの sort_by（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enum-break-value-refused.md
# Spinel はブロックがいつも break する sort_by を NoMethodError（Array に sort_by がない）にする
x = [3, 1, 2]
p x.sort_by { |k| break 9 }
p x.min_by { |k| break 7 }
