# spinel-bug: reports/2026-12-06-string-range.md
# 段階118: String の Range の端の違い。CRuby 4.0.4 の range_min は端を含まなくても端どうしを比べるだけ（"9" > "11" なので nil）、
# range_count は端のない Range なら Infinity、range_init は String と Integer の組を ArgumentError、range_reverse_each は
# 終わりのない Range を TypeError にする。Spinel は要素を回して最小を探し（"10"）、count は RangeError・TypeError で止まり、
# ("a"..1) は TypeError、("a"..).reverse_each は RangeError になる
p ("9"..."11").min
p ("a"..).count
p (.."a").count
begin
  r = ("a"..1)
  p r
rescue ArgumentError => e
  p e.message
end
begin
  ("a"..).reverse_each { |c| p c }
rescue TypeError => e
  p e.message
end
