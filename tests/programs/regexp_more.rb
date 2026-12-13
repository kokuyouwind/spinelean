# 正規表現の続き: 名前つきの組・s[re]・rindex・partition・split の limit・gsub のブロックと Hash
# （docs/decisions/2026-12-13-regexp-more.md）

# 名前つきの組と MatchData
m = /(?<key>\w+)=(?<val>\d+)?/.match("a width=")
p m
p [m[:key], m["val"], m[1], m.names, m.captures, m.to_a]
p m.named_captures
p [m.begin(:key), m.end("key"), m.offset(:key), m.match(:key), m.match_length(:key)]
p m[0, 2]
p m[1, 5]
p m[4, 1]
p(/(?<a>x)(?<b>y)/.names)
p(/(?<a>x)(?<b>y)/.named_captures)
p(/(x)(y)/.named_captures)
p((m[:nope] rescue "IndexError"))

# 名前つきの組の =~ はローカル変数に入れる
if /(?<year>\d+)-(?<month>\d+)/ =~ "date: 2026-12"
  p [year, month]
end
p(/(?<word>z)/ =~ "abc")
p word

# 置き換えの \k<名前> と \+
p "john smith".sub(/(?<first>\w+) (?<last>\w+)/, '\k<last> \k<first>')
p "ab".sub(/(a)(x)?/, '[\+]')
p "a-b".gsub(/(?<x>\w)/, '<\1\k<x>>')

# s[re]・slice(re)・rindex(re)
s = "key=value; other=thing"
p [s[/\w+=/], s[/(\w+)=(\w+)/, 2], s[/(?<k>\w+)=/, "k"], s[/(?<k>\w+)=/, :k], s[/zz/], s.slice(/;\s*/)]
p [s.rindex(/=/), s.rindex(/=/, 8), s.rindex(/\w+/), s.rindex(/x/), s.rindex(/e/, -5)]
p :symbol[/b.l/]

# partition・rpartition
p "a-b--c".partition(/-+/)
p "a-b--c".rpartition(/-+/)
p "abc".partition(/x/)
p "abc".rpartition(/x/)

# split の limit
p "a,b,,c,,".split(/,/, 2)
p "a,b,,c,,".split(/,/, -1)
p "a1b2c".split(/(\d)/, 2)
p "abc".split(//, 2)
p "a b b".split("b", -1)
p "a,b,,".split(",", 3)

# gsub・sub のブロックと Hash
p "hello world".gsub(/o/) { |c| c.upcase }
p "a1b22".gsub(/\d+/) { |d| (d.to_i * 2).to_s }
p "abc".sub(/b/) { |x| x * 3 }
p "cat hat".gsub(/[ch]at/, "cat" => "dog", "hat" => "cap")
p "1-2".gsub(/\d/, { "1" => :one })
h = { "x" => "1" }
p "xyz".gsub(/[xz]/, h)
p "a-b".split(/-/) { |x| p x }
p "a1b2".scan(/\d/) { |x| p x }
p :sym.match?("y")
