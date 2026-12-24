# Struct を継承したクラスの new で作る Struct。値は、書き換えで足したふつうのクラスのインスタンス変数にある
class Record < Struct
  def tagged(name) = "#{name}: #{to_a}"
end

Span = Record.new(:low, :high) do
  def width = high - low

  def stretch(n)
    self.high = high + n
    self
  end
end

s = Span.new(3, 10)
p s.width
p s.stretch(5).high, s.width
puts s.tagged("span")
p s, s == Span.new(3, 15), s[0], s.to_h
low, high = *s
p low + high
