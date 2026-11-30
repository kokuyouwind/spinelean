# lean-out-of-model: spinel
# Spinel は int64 を超える整数リテラルを Bignum にする（docs/int-overflow.md）ので CRuby と一致する。
# Lean の Spinel モードは Bignum を持たないので、このプログラムを意味論の対象外として扱う。
def id(n)
  n
end

puts id(9223372036854775807)
puts id(9223372036854775808)
