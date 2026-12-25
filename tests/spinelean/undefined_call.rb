# ファイルで定義していないメソッドをレシーバなしで呼ぶプログラム。
# 意味論は NoMethodError にするが、CRuby では system が動くので、読まない。引数に `*` のある total も、例外の書き換えの外なので読まない
def twice(x)
  x * 2
end

puts system(twice(21))
puts total(*[1, 2])
