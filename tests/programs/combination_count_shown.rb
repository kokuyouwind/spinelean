# spinel-bug: reports/2026-12-29-combination-enumerator-argument.md
# combination・repeated_combination に Integer でない数を渡すと、数えるときは整数にし、Enumerator の表示には元の値を出す（Spinel は整数にした値を出す）
e = [1, 2, 3].combination(2.5)
p e, e.size, e.to_a
e = [1, 2].repeated_combination(2.0)
p e, e.size, e.to_a
