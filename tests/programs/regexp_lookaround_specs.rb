# 先読みと後方参照で書いたメソッドと、その仕様（docs/decisions/2026-12-13-regexp-lookaround.md）

# 3桁ごとに `,` を入れる（後ろに3桁の並びが続く数字の後ろ）
def commify(digits)
  digits.gsub(/(\d)(?=(?:\d{3})+\z)/, '\1,')
end

# 同じ単語が続くところ（後方参照）
def doubled_word(s)
  s[/\b(\w+) \1\b/, 1]
end

p commify("1234567")
p commify("12")
p doubled_word("it is is fine")
p doubled_word("no repeat")
