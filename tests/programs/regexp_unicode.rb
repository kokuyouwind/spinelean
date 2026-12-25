# ASCII でない文字を含む正規表現と文字列（docs/decisions/2026-12-25-regexp-unicode.md）

# 住所の頭の都道府県（なければ nil）
def prefecture(address)
  address[/\A\p{Han}{2,3}[都道府県]/]
end

# カタカナの語を、同じ長さの伏せ字にする
def mask_katakana(text)
  text.gsub(/[ァ-ヴー]+/) { |word| "*" * word.size }
end

# 句読点（全角も）と空白で分ける
def phrases(text)
  text.split(/[、。，．\s]+/)
end

p prefecture("東京都千代田区")
p prefecture("神奈川県横浜市")
p prefecture("Tokyo")
p mask_katakana("コーヒーとケーキを注文")
p phrases("春は、あけぼの。 やうやう")

# 位置は文字の数、バイトの位置は UTF-8 のバイトの数
m = /(?<word>[[:alpha:]]+)(\d)?/.match("¿Qué?")
p m, m[:word], m.begin(0), m.byteoffset(0), m.pre_match
p "naïve café" =~ /é/, "naïve café".index(/\s/), "été".rindex(/é/), "été".partition(/t/)

# \w・\d は ASCII だけ、[[:alpha:]] と \b は Unicode
p "é1１".scan(/\w/), "é1１".scan(/[[:digit:]]/), "né le".scan(/\b[[:alpha:]]+\b/)

# ASCII の書き方は、ASCII でない文字を含む文字列に `i` を付けても使える
p "Café CAFÉ" =~ /caf/i, "Café".sub(/CAF/i, "Kaf")

# 書き方の続き: \u、クラスの演算、(?>…)、所有的な繰り返し、\k<1>、コメント
p "あいう"[/[\u3042-\u3044]+/], "hello world".scan(/[a-z&&[^aeiou]]+/), "aab" =~ /(?>a+)ab/, "aab"[/a++b/]
p "abab"[/(ab)\k<1>(?#same again)/], "a\r\nb\n".split(/\R/), "x{y}"[/{y}/]

# 正規表現の値
re = /日本(語)?/
p re, re.source, re == /日本(語)?/, re.match?("日本"), /a/ == /a/i
puts "#{/a|b/i} #{re}"
s = +"注文番号: 42番"
p s.slice!(/\d+/), s, s.slice!(/(注文)番号/, 1), s
