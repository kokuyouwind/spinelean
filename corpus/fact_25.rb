# known-diff: spinel-int64-overflow
# 25! は int64 に収まらない。
def fact(n)
  if n == 0
    1
  else
    n * fact(n - 1)
  end
end

puts fact(25)
