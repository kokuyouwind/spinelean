# 文字の集合・置き換え・数の読み取りの String のメソッド（count・delete・tr・gsub・hex・lines）。
# docs/decisions/2026-12-12-string-edits.md

# 母音の数
def vowels(s)
  s.count("aeiou")
end

# 母音を除いた文字列
def consonants(s)
  s.delete("aeiou")
end

# ROT13（英字を13文字ずらす。2回でもとに戻る）
def rot13(s)
  s.tr("A-Za-z", "N-ZA-Mn-za-m")
end

# 区切りの "-" を "_" に
def snake(s)
  s.gsub("-", "_")
end

p vowels("hello world")
p consonants("hello world")
p rot13("Hello, World")
p rot13(rot13("Hello, World"))
p snake("a-b-c")
p "ff".hex
p "0x1f".hex
p "0b101".oct
p "a\nb\n".lines
