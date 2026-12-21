# lean-out-of-model: spinel
# 結果が int64 を超える Integer#ceil(-n)。CRuby は Bignum、Spinel は例外にならず違う値を返す（意味論の Spinel モードは対象外）
puts 9223372036854775807.ceil(-1)
