# 例外を渡さない `raise(limit: 1000)` は TypeError になる。そこに来る引数と来ない引数の、両方の仕様の例
# （docs/decisions/2026-12-29-block-shapes.md）
def postage(grams) = grams > 1000 ? raise(limit: 1000) : grams * 3 + 50

puts postage(20)
begin
  postage(1001)
rescue TypeError => e
  puts e.message
end
