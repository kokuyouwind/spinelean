# 段階46: 組み込みの Range の to_h（ブロックつき）の要素の誤りのメッセージ（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enum-to-h-message.md
# include Enumerable したクラスと同じく、Spinel のメッセージは Array#to_h の古い書き方（「at 0」がつき、nil を NilClass と書く）
begin
  p (1..3).to_h { |x| x }
rescue TypeError => e
  puts e.message
end
begin
  p (1..3).to_h { |x| [x] }
rescue ArgumentError => e
  puts e.message
end
begin
  p (1..3).to_h { |x| nil }
rescue TypeError => e
  puts e.message
end
