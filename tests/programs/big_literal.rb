# Spinel は int64 を超える整数リテラルを Bignum にする（docs/int-overflow.md）ので CRuby と一致する。
# Lean の Spinel モードも、int64 の外のリテラルを Bignum の値として扱う（docs/decisions/2026-12-18-bignum.md）。
def id(n)
  n
end

puts id(9223372036854775807)
puts id(9223372036854775808)
