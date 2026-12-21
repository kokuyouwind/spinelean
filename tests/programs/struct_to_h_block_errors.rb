# Struct のブロックつき to_h でブロックが組でない値を返したときの TypeError・ArgumentError（docs/decisions/2026-12-16-struct-string-more.md）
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
  # メッセージの型名は CRuby が nil、Spinel が NilClass と違うのでクラスだけ見る
  puts "TypeError"
end
