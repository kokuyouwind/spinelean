# while の値を使う（x = while ... end）と、until の中の next
# （docs/decisions/2026-12-11-while-value.md）。

# while の値: break の値か、条件が偽になって抜けたら nil。d <= n なら d、ほかは nil
def first_multiple_v(n, d)
  i = 0
  r = while i < n
    i += 1
    next if i % d != 0
    break i
  end
  r
end

# until の中で next を使う。1 から n までの奇数の和
def odd_sum_until(n)
  i = 0
  s = 0
  until i >= n
    i += 1
    next if i % 2 == 0
    s += i
  end
  s
end

p first_multiple_v(10, 3), first_multiple_v(2, 3), first_multiple_v(5, 5)
p odd_sum_until(0), odd_sum_until(1), odd_sum_until(6), odd_sum_until(7)
