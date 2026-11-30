# spinel-bug: reports/2026-11-30-times-receiver-reevaluated.md
# Integer#times の回数は呼び出しのときに一度だけ決まる（CRuby も Lean の両モードもそう）。
# Spinel はブロックの中で受け手の変数を書き換えると、回数が変わる（ループの条件で受け手を毎回読み直しているように見える）。
n = 3
n.times do |i|
  n = 1
  puts i
end
puts n
