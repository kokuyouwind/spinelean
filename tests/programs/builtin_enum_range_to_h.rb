# 段階46: ブロックなしの Range#to_h（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-range-to-h-blockless.md
# CRuby は Enumerable#to_h が要素の Integer で TypeError。Spinel は Range に to_h がない（NoMethodError）
begin
  p (1..3).to_h
rescue TypeError => e
  puts e.message
end
p (1..3).to_h { |x| [x, x * 2] }
