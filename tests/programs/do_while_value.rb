# begin ... end while の値を使う形（x = (begin ... end while c)）と、
# x = begin ... end while c（修飾子の while が代入の文にかかるので、ふつうの while）
# （docs/decisions/2026-12-11-do-while-value.md）。

# 本体を先に1回実行し、d の倍数で break i。d <= max(n, 1) なら d、ほかは nil
def first_hit(n, d)
  i = 0
  x = (begin
    i += 1
    break i if i % d == 0
  end while i < n)
  x
end

# 修飾子の while が代入にかかるので、条件を先に見る。n <= 0 なら本体を実行せず -1、ほかは n * n
def last_square(n)
  i = 0
  x = -1
  x = begin
    i += 1
    i * i
  end while i < n
  x
end

p first_hit(10, 3), first_hit(2, 3), first_hit(0, 1), first_hit(0, 5)
p last_square(0), last_square(1), last_square(4)
