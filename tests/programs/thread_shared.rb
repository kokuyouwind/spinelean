# いくつものスレッドが書き込む入れ物（docs/decisions/2026-12-25-sync-classes.md）
# 番号ごとに分けて計算し、同じ Mutex の中で数える
LIMIT = 12

def prime?(n)
  return false if n < 2

  i = 2
  while i * i <= n
    return false if n % i == 0
    i += 1
  end
  true
end

squares = Array.new(LIMIT)
workers = 3.times.map do |w|
  Thread.new do
    i = w
    while i < LIMIT
      squares[i] = i * i
      i += 3
    end
    w
  end
end
p workers.map(&:value)
p squares, squares.sum

lock = Mutex.new
counts = { prime: 0, other: 0 }
found = []
ts = [2..10, 11..20, 21..30].map do |range|
  Thread.new do
    range.each do |n|
      if prime?(n)
        lock.synchronize { counts[:prime] += 1 }
        lock.synchronize { found << n }
      else
        lock.synchronize { counts[:other] += 1 }
      end
    end
  end
end
ts.each(&:join)
p counts
p found.sort, found.size

# ブロックの引数は、くり返しの回ごとに別の変数
p 4.times.map { |n| Thread.new { n *= n; n += 1; n } }.map(&:value)
