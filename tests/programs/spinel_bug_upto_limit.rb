# spinel-bug: reports/2026-12-02-upto-limit-reread.md
# Integer#upto・downto の終わりは呼び出しのときに一度だけ決まる（CRuby も Lean の両モードもそう）。
# Spinel はブロックの中で終わりの変数を書き換えると、回数が変わる（ループの条件で変数を毎回読み直しているように見える）。
n = 3
1.upto(n) do |i|
  n = 1
  puts i
end
m = 1
3.downto(m) do |i|
  m = 3
  puts i
end
puts n + m
