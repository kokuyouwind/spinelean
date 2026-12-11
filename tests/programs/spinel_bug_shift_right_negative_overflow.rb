# spinel-bug: reports/2026-12-11-shift-right-negative-overflow.md
# 負の幅で右へずらす（左へずらす）と結果が int64 に収まらなくても、Spinel は RangeError にせず折り返す
# （CRuby は 23058430092136939520 と 18446744073709551616 を表示する。`a << k` はあふれを見る）
def id(x)
  x
end
begin
  p id(5) >> -62
rescue RangeError => e
  puts "RangeError"
end
begin
  p id(1) >> -64
rescue RangeError => e
  puts "RangeError"
end
