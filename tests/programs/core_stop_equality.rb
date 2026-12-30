# 組み込みの `==` を定義し直して、super で Comparable#== を呼ぶ
class String
  def ==(o) = o == :any || super
end
p "a" == "a", "a" == "b", "a" == :any
