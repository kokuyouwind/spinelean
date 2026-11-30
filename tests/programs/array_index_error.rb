# 段階4: 先頭より前への代入は IndexError（CRuby と Spinel で同じ）
a = [1, 2]
puts a.size
a[-5] = 3
puts a.size
