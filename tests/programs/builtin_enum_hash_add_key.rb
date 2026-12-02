# 段階46: Hash の each（と Enumerable のメソッド）で新しいキーを足す（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-hash-each-add-key-kept.md
# CRuby は RuntimeError を出してキーを足さない。Spinel も RuntimeError を出すが、キーが足されたまま残る
h = { 1 => 2 }
begin
  h.each { |k, v| h[5] = 1 }
rescue RuntimeError => e
  puts e.message
end
p h
g = { 1 => 2, 3 => 4 }
begin
  g.each_with_index { |pr, i| g[pr[0] + 10] = i }
rescue RuntimeError => e
  puts e.message
end
p g
