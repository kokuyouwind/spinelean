# lean-out-of-model: spinel
# Spinel の既定のモードは、while の中で `y = y * 2` のように増えるローカル変数を Bignum に昇格する
# （README の Integer overflow の節）。意味論は Bignum を持たないので、Spinel モードでは
# while を含むプログラムのオーバーフローを意味論の対象外にする（docs/decisions/2026-11-30-while.md）。
y = 1
i = 0
while i < 70
  y = y * 2
  i = i + 1
end
puts y
