# 文字列と Enumerator のめずらしい引数（docs/decisions/2026-12-26-object-order.md）
p "a\r\n".chomp(nil), "héllo".byteindex("l"), "héllo".byterindex("l"), "héllo".byteslice(0..2)
p "abc".between?("abb", "abd"), "Straße".partition("ß"), "x,y,z".rpartition(",")
p "a\u00a0".strip, " \0 a \0".strip

# 使わないブロックは無視する
p "abc".upcase { 1 }, "abc".index("c") { 2 }, [5, 6].find_index(6) { false }

# with_index(nil) は 0 から数える
%w[x y].each.with_index(nil) { |v, i| p [v, i] }
p %w[x y].each_with_index, %w[x y].map.with_index(1), [3, 1].each_slice(2)

# Float の sum は Array#sum と同じ、誤差を補う足し方
class Bits
  include Enumerable
  def each
    yield 0.1
    yield 0.2
    yield 0.3
  end
end
p Bits.new.sum, [0.1, 0.2, 0.3].sum, 0.1 + 0.2 + 0.3

begin
  raise ArgumentError, nil
rescue => e
  p e.message
end

# Float の初期値を渡した Enumerable#sum は、はじめから補正つきで足す
class Readings
  include Enumerable
  def each
    yield 1.0e16
    yield 1.0
    yield(-1.0e16)
  end
end
p Readings.new.sum(0.0), Readings.new.sum(1), Readings.new.sum(2.5) { |x| x * 2 }
p [1.0e16, 1.0, -1.0e16].each.sum(0.0), [1.0].each.sum(Float::INFINITY)
