# spinel-bug: reports/2026-12-13-str-upto-break-value.md
# Spinel は String#upto のブロックの break の値を捨てて受け手を返す
p("a".upto("c") { |v| break 5 })
p("08".upto("11") { |v| break v + "!" })
