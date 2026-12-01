# spinel-bug: reports/2026-12-01-int-round-digits-overflow.md
# 段階14: 19 桁以上の Integer#ceil(-n)。CRuby は 10^19、Spinel は 0（意味論の Spinel モードは対象外）
puts 1234.ceil(-19)
