# Struct のブロックつき to_h でブロックが組でない値を返したときの TypeError・ArgumentError（docs/decisions/2026-12-16-struct-string-more.md）
# spinel-refuses: 固定した版の Spinel は to_h のブロックが配列でない値・長さの違う配列を返すプログラムをコンパイルできない
S = Struct.new(:a, :b)
s = S.new(1, 2)
begin
  s.to_h { |k| k }
rescue TypeError => e
  p e.message
end
begin
  s.to_h { |k, v| [k] }
rescue ArgumentError => e
  p e.message
end
begin
  s.to_h { |k, v| nil }
rescue TypeError => e
  p e.message
end
