# String と Symbol の問い合わせと新しい String を返すメソッドの全部の呼び出し（harness/targets.txt には入れない）。
# docs/decisions/2026-12-11-string-queries.md
s = "  Hello World\r\n"
p s.strip, s.lstrip, s.rstrip, s.chomp, s.chop, s.strip.swapcase, "hELLO".capitalize, "aabbbc".squeeze
p "\0 a \0".strip, "a\n\n".chomp(""), "a\r\n".chomp("\n"), "hello".chomp("lo"), "a\r\n".chop, "".chop
p "ab".ljust(5, "xy"), "ab".rjust(4), "ab".center(7, "12"), "ab".center(1)
p "hello".index("l"), "hello".rindex("l"), "hello".index("l", -2), "hello".rindex("l", -4), "hello".index("z"), "hello".index("", 5)
p "hello".start_with?("he"), "hello".end_with?("x", "lo"), "hello".start_with?, "hello".delete_prefix("he"), "hello".delete_suffix("lo")
p "abc".casecmp("ABD"), "abc".casecmp?("ABC"), "abc".casecmp(1), "b".between?("a", "c"), "z".clamp("a", "c")
p "hello"["ll"], "hello"["z"], "hello".slice(1), "hello".slice("el"), "abc".getbyte(1), "abc".getbyte(-4), "abc".bytesize
p "abc".eql?("abc"), "abc".eql?(1), "abc" === "abc", "hello".to_str, "hello".intern, "hello".chr, "".chr, "abc".ascii_only?
p :hello.upcase, :Hello.downcase, :hELLo.capitalize, :hELLo.swapcase, :az.succ, :az.next, :abc.empty?
p :hello.start_with?("he"), :hello.end_with?("x", "lo"), :hello[1], :hello["ll"], :hello.slice(0), :hello.name, :hello.id2name
p :abc === :abc, :abc === "abc", :abc.casecmp(:ABC), :abc.casecmp("abc"), :abc.casecmp?(:ABC), :b.between?(:a, :c), :z.clamp(:a, :c)
begin
  "a".ljust(3, "")
rescue ArgumentError => e
  puts e.message
end
begin
  "a".clamp("c", "a")
rescue ArgumentError => e
  puts e.message
end
t = "  x  ".strip
t << "y"
p t
u = "ab".center(4, "-")
u << "!"
p u
