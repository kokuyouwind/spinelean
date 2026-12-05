# ファイルで定義していないメソッドをレシーバなしで呼ぶプログラム（段階33）。
# 意味論は NoMethodError にするが、CRuby では rand が動き、引数のない total は NameError になるので、読まない
def twice(x)
  x * 2
end

puts rand(twice(21))
puts total
