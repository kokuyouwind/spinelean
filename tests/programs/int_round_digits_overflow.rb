# 結果が int64 を超える Integer#ceil(-n)。CRuby も Spinel も Bignum を返す
puts 9223372036854775807.ceil(-1)
