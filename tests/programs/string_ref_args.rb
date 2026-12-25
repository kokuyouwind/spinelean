# 書き換えできない String のメソッドに、書き換えできる String を渡す形（docs/decisions/2026-12-24-rational-operands.md）
s = +"a"
s << "b"
p "xaby".include?(s), "abc".start_with?(s), "xab".index(s), "cab".end_with?(s)
p "xaby".sub(s, "z"), "xaby".gsub(s, s + "!"), "xaby".tr(s, "z"), "xaby".delete(s)
p "1ab2ab3".split(s), "1ab2".partition(s), "abab".scan(s), "aab".count(s), "aabb".squeeze(s)
p "ab" <=> s, "ab".eql?(s), "AB".casecmp?(s), "abc".delete_prefix(s), "xab".chomp(s)
puts "x".center(6, s), "x".ljust(4, s)
t = (+"b").freeze
p "abc".partition(t)
s << "c"
p "abcd".include?(s)
begin
  "x".ljust(4, +"")
rescue ArgumentError => e
  puts e.message
end
