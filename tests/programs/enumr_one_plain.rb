# spinel-refuses: 固定した版の Spinel は Enumerator のブロックなしの one?（パターンの引数を含む）を断る
# Enumerator のブロックなしの one? と one?(pat)（docs/decisions/2026-12-14-builtin-enum-rest.md）。値を2つ渡す Enumerator では、
# ブロックがないときとパターンの引数のときは値をまとめた配列で決める
w = [7, 8, 9].each_with_index
p w.one?([9, 2])
p w.one?([9, 3])
p w.one?
p [1, 2, 3].each.one?(2)
p [1, 2, 2].each.one?(2)
p [1, 2, 3].each.one?(2..3)
p [nil, false].each.one?
p [nil, 1].each.one?
p({ a: 1, b: 2 }.each.one?([:b, 2]))
