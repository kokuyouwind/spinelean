# 正規表現の先読み・後読み・後方参照・x オプションと、`$~` を読むスコープの sub・gsub・scan
# （docs/decisions/2026-12-13-regexp-lookaround.md）

# 先読みと否定の先読み
p "price: 100yen 200usd".scan(/\d+(?=usd)/)
p "foobar foobaz".gsub(/foo(?!bar)/, "X")
p "abc"[/(?=(b))/, 1]
p "xb".match(/(?!(a))b/)
p "1234567".gsub(/(\d)(?=(\d{3})+\z)/, '\1,')

# 後読みと否定の後読み
p "$10 and 20".scan(/(?<=\$)\d+/)
p "cat bat rat".gsub(/(?<!c)at/, "ug")
p "xbcx ax dx".scan(/(?<=a|bc)x/)
p "ab ab"[/(?<=^a)b/]
p "aab".index(/(?<=a{2})b/)

# 後方参照
p "hello moon" =~ /(o)\1/
p "abab cdcd abcd".scan(/\b(\w\w)\1\b/)
p "AaBb".scan(/(\w)\1/i)
p "<b>x</b> <i>y</b>".scan(/<(?<t>\w)>\w<\/\k<t>>/)
p "aa"[/(a)|\1b/]

# x オプション
# （中身は印字できる ASCII だけなので、コメントは改行のない最後の `#` から）
re = /(\d+) - (\d+) # range/x
p re.match("10 - 20 10-20")
p(/a b c/x.inspect)
p(/a b/xi.to_s)
p(/a\ b/x.options)
p "x y" =~ /x[ ]y/x

# {n}? は「{n} を0回か1回」
p "a" =~ /a{2}?/
p "aaa"[/a{2}?/]
p "aaa"[/a{1,2}?/]

# `$~` を読むスコープの sub・gsub・scan
def last_match_demo(s)
  p s.sub(/(\w)(\d)/, '\2\1')
  p [$~, $1, $2]
  p s.gsub(/\d/, "#")
  p [$~, $~ && $~.begin(0)]
  p s.scan(/[a-z]/)
  p $&
  t = s.dup
  p t.gsub!(/b/, "B")
  p [t, $~ && $~.pre_match]
end
last_match_demo("a1b2c3")
last_match_demo("zz")
