# String#reverse を定義し直したファイルでも、メソッドがないときの例外の文に、呼んだ名前がそのまま出る
class Shelf
  def inspect = "shelf"
end

class String
  def reverse = "again"
end

def keys_of(x) = x.keys

begin
  keys_of(Shelf.new)
rescue NoMethodError => e
  puts e.message
end

begin
  Shelf.new.reverse
rescue NoMethodError => e
  puts e.message
end

p "ab".reverse
p keys_of({ 1 => 2 })
