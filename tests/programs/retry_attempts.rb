# 段階41: rescue の retry と else（docs/decisions/2026-12-02-struct-retry.md）。
# 失敗する呼び出しを上限の回数までやり直す、よくある形。
# flaky(k, n) は k 回目の試みが n 回目より前なら ArgumentError で失敗する。
def flaky(k, n)
  raise ArgumentError, "not yet" if k < n
  k
end

# 何回目の試みで成功したか（上限 limit 回までに成功しなければ -1）
def attempts(n, limit)
  tries = 0
  begin
    tries += 1
    flaky(tries, n)
  rescue ArgumentError
    retry if tries < limit
    -1
  else
    tries
  end
end

puts attempts(1, 3)
puts attempts(3, 3)
puts attempts(4, 3)
puts attempts(0, 1)
puts attempts(5, 10)
