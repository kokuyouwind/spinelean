# spinel-bug: reports/2026-12-28-nil-block-lambda.md
# ブロックを渡さなければ `&b` は nil で、lambda? を持たない
def asked(&b) = b.lambda?
begin
  p asked(&nil)
rescue NoMethodError => e
  puts e.message
end
p asked { |x = 6| 1 }
p asked(&->(x) { x })
