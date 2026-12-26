# Spinel の既定のモードは、while の中で `y = y * 2` のように増えるローカル変数を Bignum に昇格する
# （README の Integer overflow の節。docs/decisions/2026-12-25-int-overflow.md）
y = 1
i = 0
while i < 70
  y = y * 2
  i = i + 1
end
puts y
