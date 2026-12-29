# `upcase` を自作したクラスがあるファイルの `:turkic`。String のときは組み込みの、そうでなければ自作のメソッドが受け取る
class Label
  def upcase(*options) = [:label, *options]
end
[Label.new, "éi"].each { |v| p v.upcase(:turkic) }
p "iI".upcase(:turkic)
