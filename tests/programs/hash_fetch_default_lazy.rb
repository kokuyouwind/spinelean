# spinel-bug: reports/2026-12-01-hash-fetch-default-lazy.md
# 段階18 のランダム差分テストで見つけた: キーがあるとき、Spinel は fetch の既定値の式で起きる例外を出さない。
# CRuby と Lean の両モードは 2 を出さずに ZeroDivisionError で終わる
h = {1 => 2}
x = 0
puts h.fetch(1, 1 / x)
