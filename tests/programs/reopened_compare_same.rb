# 同じ配列どうしの `<=>` は、要素の `<=>` を呼ばない（docs/decisions/2026-12-24-implicit-conversions-2.md）

class Integer
  def <=>(o) = 7
end
xs = [1]
p(xs <=> xs)
