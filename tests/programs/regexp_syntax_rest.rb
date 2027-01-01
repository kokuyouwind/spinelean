# 正規表現の、前は読まなかった書き方と、動かすときに作る正しくない正規表現（docs/decisions/2027-01-01-regexp-syntax-rest.md）。
# 題材は Spinel の test/（コミット 3e1072e301、MIT）の regexp_script_property.rb・regexp_lookbehind_alternation.rb・
# regexp_unicode_casefold.rb・regexp_backref_ignorecase.rb・regex_gpos_subexp.rb・regexp_error_catchable.rb から

# 利用者が入れた検索語を正規表現にする。書き方が正しくなければ、その文を返す
def compile(text)
  Regexp.new(text)
rescue => e
  "#{e.class}: #{e.message}"
end

["a+b", "[invalid", "(a", "a)", "*a", "(?<1>x)", "[z-a]"].each { |text| p compile(text) }

# ASCII でない文字の大文字・小文字
p "ÉCOLE école".scan(/école/i), "ΑΒΓ" =~ /αβγ/i, "Ж".match?(/[а-я]/i)
p "aA" =~ /(a)\1/i, "ÄÄä".match(/(ä)\1/i)

# スクリプトと一般カテゴリ
text = "Aa1 _-€é́あ漢アжω"
p text.scan(/\p{Cyrillic}|\p{Greek}/), text.scan(/\p{Sc}|\p{Mn}|\p{Pc}/), text.scan(/[\p{Hiragana}\p{Katakana}]/)
p text.scan(/\P{L}/).size, text.scan(/[^\p{L}\p{N}]/).size

# 長さの違う枝を持つ後読み
p "price: $10, €20, 30".scan(/(?<=\$|€)\d+/), "foobar bar".gsub(/(?<!foo)bar/, "x")

# \G は探し始めた位置
p "aabaa".scan(/\Ga/), "ab12".match(/\G\d/, 2)[0], "ab12".match(/\G\d/, 1)

# 番号で呼ぶ後方参照と、名前つきの組
p "abcabc" =~ /(?<w>\w+)\k<w>/, "xyxy"[/(.)(.)\k<-2>\k<-1>/]

# 条件つきの組・組の呼び出し・\K・回数に上限のある空の繰り返し
p ["(ab)", "ab", "(ab"].map { |s| s[/\A(\()?ab(?(1)\))\z/] }
p "12-34-5".match(/(?<n>\d+)-\g<n>/).to_a, "key=value".sub(/key=\K\w+/, "***")
p "aab".match(/(a?){2}b/).to_a, "\u{1F468}é"[/\X/]
