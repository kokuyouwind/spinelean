# `String#+` に true・false を渡したときのメッセージは、クラスの名前ではなく値の名前で書く
# （Spinel のテスト test/string_conformance_batch3.rb で見つかった食い違い）
begin
  "a" + true
rescue TypeError => e
  puts e.message
end
begin
  "a" + false
rescue TypeError => e
  puts e.message
end
begin
  "a" + nil
rescue TypeError => e
  puts e.message
end
begin
  "a" + 1.5
rescue TypeError => e
  puts e.message
end
