# Enumerator のクラス（docs/decisions/2026-12-24-binary-keys-symbols.md）
p [1].cycle.class, [1].min_by.class, "a\nb".each_line.class, ("a".."e").step(2).class, [1,2].chunk { |x| x }.class
p [1,2].slice_when { |a, b| a > b }.class, [1,2].chunk_while { |a, b| a > b }.class, {a: 1}.each.class, 3.times.class, 1.step(5, 2).class
p 1.0.step(2.0, 0.5).class, (1..9).step(2).class, [1].each_with_index.with_index.class, [4].each_slice(2).class, 1.upto(3).class
p((1..3) % 2).class rescue 0
p [1].each.is_a?(Enumerator), "ab".gsub("a").class
