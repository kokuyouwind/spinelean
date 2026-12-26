# `begin … end while` の本体で増える変数も、Spinel は Bignum の型にする
x = 3
i = 0
begin
  x = x * 2
  i += 1
end while i < 64
p x
