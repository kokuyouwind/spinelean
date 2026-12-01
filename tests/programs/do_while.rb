# 段階15の目標プログラム（docs/decisions/2026-12-01-do-while-round15.md）: begin ... end while / until
# 本体を先に1回実行してから条件を見る。仕様の証明は lean/SpinelSem/DoWhileExamples.lean

# 10 進の桁数（0 も 1 桁。本体を先に1回実行するので n = 0 でも 1 になる）
def num_digits(n)
  c = 0
  begin
    c += 1
    n /= 10
  end while n > 0
  c
end

# 2 進で 1 の桁の数（begin ... end until）
def popcount(n)
  s = 0
  begin
    s += n % 2
    n /= 2
  end until n == 0
  s
end

# 条件が最初から偽でも本体は1回だけ実行される
def at_least_once(n)
  k = 0
  begin
    k += 1
  end while k < n
  k
end

puts num_digits(0)
puts num_digits(7)
puts num_digits(10)
puts num_digits(12345)
puts popcount(0)
puts popcount(1)
puts popcount(255)
puts popcount(1024)
puts at_least_once(0)
puts at_least_once(-3)
puts at_least_once(5)
