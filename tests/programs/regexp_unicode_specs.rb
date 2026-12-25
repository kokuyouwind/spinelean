# ASCII でない文字を含む正規表現で書いたメソッドと、その全体の出力の定理（docs/decisions/2026-12-25-regexp-unicode.md）

# 住所の頭の都道府県（なければ nil）
def prefecture(address)
  address[/\A\p{Han}{2,3}[都道府県]/]
end

# カタカナの語を伏せ字にする
def mask_katakana(text)
  text.gsub(/[ァ-ヴー]+/, "*")
end

p prefecture("京都府京都市")
p prefecture("Tokyo")
p mask_katakana("コーヒーとケーキ")
