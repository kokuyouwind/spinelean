# spinel-bug: reports/2026-12-12-int-aref-overflow.md
# 結果が int64 に収まらない Integer#[] の2引数・Range を、Spinel は RangeError にせずに桁を落とす
def id(x)
  x
end

p id(1)[-70, 80]
p id(-56)[0, 64]
p id(-1)[0..63]
