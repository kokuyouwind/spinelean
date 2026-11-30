# known-diff: spinel-int64-overflow
# fib_acc(92) の途中で b = fib(93) が int64 を超える。
# CRuby は多倍長なので通り、Spinel は RangeError (exit 1) になる。
def fib_acc(n, a, b)
  if n == 0
    a
  else
    fib_acc(n - 1, b, a + b)
  end
end

puts fib_acc(92, 0, 1)
