# Enumerator::Lazy の段の並びを find・detect で回す形（docs/decisions/2026-12-15-enumerator-lazy.md）
# spinel-refuses: 固定した版の Spinel は Enumerator::Lazy の find・detect を受けつけない
xs = [5, 3, 8, 1, 9, 2]
p(xs.lazy.select(&:even?).find { |v| v > 2 })
p(xs.lazy.map { |v| puts "m#{v}"; v * 3 }.detect { |v| v > 10 })
p(xs.lazy.find_index { |v| v > 7 })
