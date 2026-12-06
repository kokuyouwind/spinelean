# spinel-bug: reports/2026-12-06-string-range-step.md
# 段階119: String の Range の step のうち Spinel だけ違うもの。CRuby 4.0.4 の range_step は、幅が String なら `+` で進み
# （"a", "aa", "aaa"）、始まりのない Range のブロックつきの step を ArgumentError にする。Spinel は String の幅を Integer に
# 変えようとして TypeError、始まりのない Range は TypeError になる
s = []
("a".."aaa").step("a") { |x| s << x }
p s
p ("a"..."aaa").step("a").to_a, ("ab".."abbcbc").step("bc").to_a
p ("a".."a").step("b").to_a, ("a"..."a").step("b").to_a, ("b".."a").step("b").to_a, ("a".."b").step("").to_a
p ("x"..).step("y").first(3)
t = []
("a".."c").step("a") { |x| t << x; break if x.length > 4 }
p t
begin
  (.."e").step(2) { |c| p c }
rescue ArgumentError
  p :argument_error
end
begin
  (..5).step(2) { |c| p c }
rescue ArgumentError
  p :argument_error
end
