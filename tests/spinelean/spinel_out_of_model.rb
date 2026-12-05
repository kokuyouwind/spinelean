# bin/spinelean check の確認用（make check の spinelean-smoke）。
# Float#round(15 桁以上) は Spinel モードで意味論の対象外。CRuby モードの定理だけ作れる
def third(x)
  x / 3.0
end

puts third(1.0).round(2)
puts third(1.0).round(16)
puts "done"
