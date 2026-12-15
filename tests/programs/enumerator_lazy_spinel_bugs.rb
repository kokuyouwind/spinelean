# Enumerator::Lazy で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-15-lazy-chain.md
# - CRuby（lazy_take・lazy_drop）は負の n の take・drop を段を作るときに ArgumentError にする。Spinel は take(-1) を空、drop(-1) を全部にする
# - `find_all(&:sym)` の段を Spinel は nil にする（`select(&:sym)`・`filter(&:sym)` は CRuby と同じ）
# - map のブロックの `next v` を Spinel はその要素を落とす形にする（CRuby は v を次の段へ渡す）
xs = [5, 3, 8, 1, 9, 2]
p(xs.lazy.find_all(&:odd?).to_a)
p(xs.lazy.map { |v| next 0 if v > 5; v }.to_a)
begin
  p(xs.lazy.take(-1).to_a)
rescue ArgumentError => e
  puts e.message
end
begin
  p(xs.lazy.map { |v| v * 2 }.drop(-1).to_a)
rescue ArgumentError => e
  puts e.message
end
