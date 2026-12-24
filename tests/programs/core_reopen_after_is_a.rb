# 組み込みのクラスを開き直す文より前にある is_a?・when・in（docs/decisions/2026-12-24-binary-keys-symbols.md）
def int?(x) = x.is_a?(Integer)

def kind(x)
  case x
  when String then :string
  when Integer then :integer
  else :other
  end
end

p "a".is_a?(String), int?(1), int?("1")
p kind("a"), kind(2), kind(nil)
case { n: 3 }
in { n: Integer => n } then p n
end

class String
  def dbl = self * 2
end

class Integer
  def dbl = self * 2
end

p "a".dbl, 4.dbl, kind("a"), int?(3)
