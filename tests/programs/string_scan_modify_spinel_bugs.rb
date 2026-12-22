# spinel-bug: reports/2026-12-22-gsub-block-modify-receiver.md
# scan(文字列) の引数のないブロックで受け手の長さを変えると RuntimeError（docs/decisions/2026-12-22-string-block-more.md）
v = +"hello"
begin
  v.scan("l") { v << "?" }
rescue RuntimeError => e
  p e.message
end
p v
