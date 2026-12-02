# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# chunk のブロックが _ で始まるほかの Symbol を返すと、CRuby は RuntimeError（symbols beginning with an underscore are reserved）
p [1, 2].chunk { |x| :_foo }.to_a
