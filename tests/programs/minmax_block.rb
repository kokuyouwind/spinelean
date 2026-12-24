# ブロックつきの minmax（docs/decisions/2026-12-24-binary-keys-symbols.md）
p({b: 1, a: 2}.minmax { |a, b| a[1] <=> b[1] })
p %w[aa b ccc].minmax { |a, b| b.size <=> a.size }
begin; [1, 2].minmax { nil }; rescue => e; p e.class, e.message; end
begin; [1, "a"].minmax { |a, b| a <=> b }; rescue => e; p e.class, e.message; end
p [3, 1, 2].minmax { |a, b| (a <=> b) * 1.5 }
class E1; include Enumerable; def each; yield 3; yield 1; yield 2; end; end
p E1.new.minmax { |a, b| b <=> a }
p [].minmax { |a, b| a <=> b }, [1].minmax { |a, b| a <=> b }, (1..5).minmax { |a, b| b <=> a }
