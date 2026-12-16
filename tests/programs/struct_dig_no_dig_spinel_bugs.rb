# Struct の dig が dig を持たない値に進んだときの TypeError と、利用者が定義した dig の呼び出し
# （意味論は CRuby の rb_obj_dig に合わせる。docs/decisions/2026-12-16-struct-string-more.md）
# spinel-bug: reports/2026-12-16-struct-dig-no-dig.md
S = Struct.new(:a, :b)
[1, 2.5, "str", :sym, true, false, 1..2].each do |v|
  begin
    p S.new(v, 0).dig(:a, 0)
  rescue TypeError => e
    p e.message
  end
end
class Box
  def initialize(v)
    @v = v
  end

  def dig(k)
    [@v, k]
  end
end
class Plain
end
p S.new(Box.new(7), 0).dig(:a, :q)
p S.new(S.new(Box.new(8), 0), 0).dig(:a, :a, :z)
begin
  p S.new(Plain.new, 0).dig(:a, 1)
rescue TypeError => e
  p e.message
end
p S.new([1, [2, 3]], 0).dig(:a, 1, 0)
p S.new({ k: { j: 4 } }, 0).dig(:a, :k, :j)
