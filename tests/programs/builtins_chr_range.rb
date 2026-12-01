# 段階34: 0〜255 の外の chr は RangeError（CRuby と Spinel で同じ）
puts 65.chr
puts 256.chr
