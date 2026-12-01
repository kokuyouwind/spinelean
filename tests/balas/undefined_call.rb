# ファイルで定義していないメソッドをレシーバなしで呼ぶプログラム（段階33）。
# 意味論は NoMethodError にするが、CRuby では format が動き、引数のない total は NameError になるので、読まない
def twice(x)
  x * 2
end

puts format("%05d", twice(21))
puts total
