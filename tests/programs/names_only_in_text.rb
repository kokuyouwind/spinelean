# 複数の値を渡す each と、文字列の "Set"。Set は使っていないので読める
class Pairs
  include Enumerable

  def each
    yield 1, 2
    yield 3, 4
    self
  end
end

puts "Set"
p Pairs.new.to_a

# 文字列の "+@" があっても、文字列のリテラルは書き換えられる
p "+@"
s = +"a"
s << "b"
p s
