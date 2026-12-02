# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# chunk のブロックが nil・:_separator を返した要素は捨て、:_alone なら1つだけの区切りにするはずが、Spinel はふつうのキーとして扱う
p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? nil : true }.to_a
p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? :_separator : x > 2 }.to_a
p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? :_alone : true }.to_a
