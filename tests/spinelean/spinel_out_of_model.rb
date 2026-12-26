# bin/spinelean check の確認用（make check の spinelean-smoke）。
# 負の Float の分数乗は Spinel モードで意味論の対象外。CRuby モードの定理だけ作れる
def third(x)
  x / 3.0
end

puts third(1.0).round(2)
puts third(-1.0)**0.5
puts "done"
