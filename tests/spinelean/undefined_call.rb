# ファイルで定義していないメソッドをレシーバなしで呼ぶプログラム。
# 意味論は NoMethodError にするが、CRuby では system が動き、引数のない total は NameError になるので、読まない
def twice(x)
  x * 2
end

puts system(twice(21))
puts total
