# クラスを値にして呼ぶ Struct と Data の new に、位置の引数とキーワードを渡す形
# spinel-bug: reports/2026-12-29-struct-value-new-keywords.md
Pair = Struct.new(:a, :b)
Spot = Data.define(:a, :b)

[Pair, Spot].each do |k|
  p k.new(5, b: 6).b
rescue ArgumentError => e
  puts e.message
end
