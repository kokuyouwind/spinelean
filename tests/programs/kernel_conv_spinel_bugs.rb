# Integer() が読めない文字列の ArgumentError のメッセージ（意味論は CRuby に合わせる。docs/decisions/2026-12-14-kernel-conversions.md）
# spinel-bug: reports/2026-12-14-integer-conv-message.md
begin
  Integer("1\t2")
rescue ArgumentError => e
  p e.message
end
begin
  Integer("+", 1)
rescue ArgumentError => e
  p e.message
end
# docs/decisions/2026-12-14-kernel-conversions-more.md: Float の16進の小数点と、exception: false の基数
p Float("0x1.")
begin
  p Integer("", 99, exception: false)
rescue ArgumentError => e
  p e.message
end
# to_a が nil を返すと CRuby は [o]、配列でない値を返すと TypeError
class ToANil
  def to_a
    nil
  end
end
p Array(ToANil.new).size
class ToAInt
  def to_a
    1
  end
end
begin
  p Array(ToAInt.new)
rescue TypeError => e
  p e.message
end
