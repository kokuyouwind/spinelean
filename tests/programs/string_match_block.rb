# ブロックつきの String#match（CRuby 4.0.4 の rb_str_match_m）と MatchData#bytebegin・byteend、Regexp#encoding
# （docs/decisions/2026-12-16-struct-string-more.md）
p("hello".match(/l+/) { |m| m.pre_match })
p("hello".match(/z/) { |m| 1 })
n = 0
p("abc".match(/b/) { |m| n += 1; m.post_match })
p n
s = +"xyz"
p(s.match(/y/) { |m| s << "!"; m[0] })
p s
p(/(\d)/.match("a1").bytebegin(1))
p(/(\d)/.match("a1").byteend(0))
p(/l/.encoding)
p(/l/i.encoding)
