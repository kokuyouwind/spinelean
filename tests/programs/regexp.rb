# 正規表現（Regexp・MatchData・=~・$~ と、正規表現をとる String のメソッド。docs/decisions/2026-12-13-regexp.md）

# =~ と $~・$1・$&・$`・$'
def parse_pair(line)
  if line =~ /\A(\w+)=(\d+)\z/
    p [$~.begin(0), $1, $2, $&]
  else
    p [$~, $1]
  end
end
parse_pair("width=80")
parse_pair("width=")

def around(s)
  s =~ /[aeiou]+/
  p [$`, $&, $']
end
around("abstemious")

# match と MatchData
m = /(\d+)-(\d+)?/.match("tel 03-")
p m
p [m[0], m[1], m[2], m[-1], m[-3], m.pre_match, m.post_match]
p [m.begin(1), m.end(1), m.offset(0), m.size, m.captures, m.to_a]
p m.values_at(0, 2, -2)
p "x12y".match(/\d/, 2)
p "abc".match(/c/, 5)
p "abc".match?(/b/)
p :sym.match?(/y/)
p(/b/ === "abc")
p("abc" !~ /z/)

# Regexp のメソッド
r = /a.c/mi
p [r.source, r.to_s, r.inspect, r.options, r.casefold?]
p(/a\/b/)

# scan・split・sub・gsub・index・start_with?
p "a1b22c333".scan(/\d+/)
p "k1=v1;k2=v2".scan(/(\w+)=(\w+)/)
p "a, b,,c".split(/,\s*/)
p "a1b2".split(/(\d)/)
p "hello world".sub(/o/, "0")
p "hello world".gsub(/(l+)/, "<\\1>")
p "hello".index(/l/)
p "hello".index(/l/, 3)
p "hello".start_with?(/h.l/)

# 書き換えできる String
s = +"2024-12-13"
s.gsub!(/-/, "/")
p s
p s.sub!(/x/, "y")
p s.scan(/\d+/)

# 単項の -
t = +"abc"
u = -t
t << "d"
p [t, u]
