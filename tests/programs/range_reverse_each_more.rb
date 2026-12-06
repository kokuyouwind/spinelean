# spinel-refuses: range-reverse-each-nil-end（Spinel は終わりのない Range・終わりが Float の Range の reverse_each をコンパイル時に断る）
# 段階114: 終わりのない Range と、終わりが Float の Range の reverse_each（CRuby の range_reverse_each。docs/decisions/2026-12-06-select-exc.md）
# 終わりのない Range は TypeError。終わりが Float の Range は Enumerable の reverse_each（each で集めた配列を後ろから渡す）で、
# 始まりのない Range なら each が TypeError

begin
  (1..).reverse_each { |x| p x }
rescue TypeError => e
  p e.message
end

begin
  (..5.0).reverse_each { |x| p x }
rescue TypeError => e
  p e.message
end

(1..3.5).reverse_each { |x| p x }
