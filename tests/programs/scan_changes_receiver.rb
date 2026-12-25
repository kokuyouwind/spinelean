# scan のブロックが受け手を書き換える形と、String・Integer のメソッドの残り（docs/decisions/2026-12-25-argument-errors.md）
s = +"banana"
seen = []
s.scan(/a./) do |m|
  seen << m
  s.upcase!
end
p seen, s

t = +"banana"
begin
  t.scan(/a/) { t << "!" }
rescue RuntimeError => e
  puts "#{e.class}: #{e.message}"
end
p t

p "Istanbul".downcase(:ascii), "STRASSE".downcase(:fold), "i".upcase(:turkic)
p "a-b^c".tr("\\-\\^", "_"), "a\\b".delete("\\\\")
p "a.b".sub(".", "[\\0]"), "a.b".gsub(".", "\\\\")
p 7.div(2.0), -7.div(2.5), 7.remainder(2.5), -7.remainder(Rational(3, 2)), 7.ceildiv(Rational(3, 2))
begin
  7.div(0.0)
rescue ZeroDivisionError => e
  puts e.message
end
