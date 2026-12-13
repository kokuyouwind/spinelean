# 正規表現の中に書くオプション（`(?i)`・`(?m-i:…)` など）と、`$~` を読むスコープの index・rindex
# （docs/decisions/2026-12-14-regexp-inline-options.md）

# `(?i:…)` は中だけ大文字・小文字を同じに見る
p "Hello WORLD" =~ /hello (?i:world)/
p "hello WORLD" =~ /hello (?i:world)/
p "xAb xAB".scan(/x(?i:a)b/)

# `(?i)` は囲む組の終わりまで（後ろの `|` の枝も）にかかる
p "C" =~ /a(?i)b|c/
p "aC" =~ /a(?i)b|c/
p "aBc AbC".scan(/(a(?i)b)c/)

# 外す: リテラルの i を `(?-i)`・`(?-i:…)` で外す
p "AB" =~ /a(?-i)b/i
p "Ab" =~ /a(?-i:b)/i

# m: `.` が改行にも当たる
p "A\nB" =~ /A(?m).B/
p "A\nB" =~ /A(?m:.)B/
p "A\nB" =~ /A(?-m:.)B/m

# 後方参照は、参照するところのオプションで比べる
p "aA" =~ /(a)(?i)\1/
p "aA" =~ /(?i:(a))\1/

# x: 中だけ空白とコメントを読み飛ばす
p "abc" =~ /(?x: a b )c/
p "a b" =~ /a(?x) b/
p "a b" =~ /a(?x: \ b)/

# 後読みの中
p "xa Xa".scan(/(?<=(?i)x)a/)

# source・inspect・options は中に書いたものをそのまま（to_s は tests/programs/regexp_to_s_inline_spinel_bugs.rb）
re = /(?i)ab/
p [re.source, re.inspect, re.options, re.casefold?]
p "xAB".sub(re, "!")

# `$~` を読むスコープの index（rindex と、範囲の外の pos は tests/programs/regexp_index_last_match_spinel_bugs.rb）
def first_digit(s)
  i = s.index(/(\d)/)
  [i, $~ && $~[0], $1]
end

def digit_from(s, pos)
  i = s.index(/\d/, pos)
  [i, $~ && $~.post_match]
end

p first_digit("ab3c5")
p first_digit("abc")
p digit_from("a1b2", 2)
