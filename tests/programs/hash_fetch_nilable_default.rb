# spinel-bug: reports/2026-12-01-hash-fetch-nilable-default.md
# 段階17: 値が nil になりうる Integer の Hash に、nil になりうる Integer を既定値にした fetch を書くと、
# Spinel の生成した C がコンパイルできない（既定値を箱に入れた後で、もう一度 sp_box_int に渡すため）。
# CRuby と Lean の両モードは 7、5、7 を出して正常終了する。
x = (1 > 0 ? 7 : nil)
h = {1 => x}
puts(h.fetch(1, 5))
puts(h.fetch(3, 5))
puts(h.fetch(3, x))
